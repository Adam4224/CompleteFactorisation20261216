module

public import BitTapeCompareSquare

@[expose] public section

/-! The final reconstruction square gate evaluates two modular squares.
Only a successful equality enters canonical Euclidean comparison. -/
namespace BitTape.Compare.Guard
open BitTape.Mod
open BitTape.Pick.Scalar (num)
open BitPublicFinalClock (compareRun)
open BitPublicModularClock (unitTicks)
open Square (Extra square squarePrice square_exec)

def flag : Square.Wide := .inr .guard

def equalLink : Link Equal.Stack Square.Wide where
  toSlot
    | .x => some (.inr .left)
    | .y => some (.inr .right)
    | .flag => some flag
  fromSlot
    | .inr .left => some .x
    | .inr .right => some .y
    | .inr .guard => some .flag
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def compareLink : Link Compare.Port Square.Wide where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (i|i) j h <;> cases h; rfl

def equal : Block Square.Wide := equalLink.call Equal.rule (.scan true) .done Equal.stopped
def callCompare : Block Square.Wide := compareLink.subcall Compare.block
def dispatch : Block Square.Wide := Branch.block callCompare flag

private theorem value_eq {N w : ℕ} [NeZero N] (fit : N<2^w) (x y : ZMod N) :
    low x.val w=low y.val w ↔ x=y := by
  constructor
  · intro h
    have hx : BitXHeap.value (low x.val w)=x.val :=
      (congrArg BitXHeap.value (Update.low_eq x.val w)).trans (BitXHeap.value_encode ((ZMod.val_lt x).trans fit))
    have hy : BitXHeap.value (low y.val w)=y.val :=
      (congrArg BitXHeap.value (Update.low_eq y.val w)).trans (BitXHeap.value_encode ((ZMod.val_lt y).trans fit))
    have h' := congrArg BitXHeap.value h
    rw [hx,hy] at h'
    exact ZMod.val_injective N h'
  · intro h; rw [h]

private theorem equal_exec {N w : ℕ} [NeZero N] (fit : N<2^w) (x y : ZMod N)
    (m : Store Compare.Port Cell) :
    equal.Exec (Square.bank m {left:=num w x.val,right:=num w y.val})
      (Square.bank m {guard:=[.bit (decide (x=y))]}) (w+1) := by
  have h := Equal.runs (low x.val w) (low y.val w) (by simp [low]) true
  have eq : decide (low x.val w=low y.val w) = decide (x=y) := by
    by_cases hxy : x=y
    · simp [hxy]
    · have never := mt (value_eq fit x y).mp hxy
      simp [never,hxy]
  rw [eq] at h
  simp only [Bool.true_and,low,digits_length] at h
  apply equalLink.invoke Equal.stopped h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h


def publishStatus : Block Square.Wide where
  Aux := Empty
  PC := Bool
  rule
    | false,v =>
      (true,fun
        | .inl (.inl .status) => if (v (.inl (.inl .status))).isNone then .push (.bit false) else .stay
        | _ => .stay)
    | true,_ => (true, fun _ => .stay)
  start := false
  done := true
  stopped _ := rfl

private theorem seal_empty (r z n : List Cell) :
    publishStatus.Exec (Square.bank (Compare.bank r z n [] []) {}) (Square.bank (Compare.bank r z n [] [.bit false]) {}) 1 := by
  apply Runs.one rfl
  rintro ((i|i)|e)
  · cases i <;> rfl
  · cases i <;> rfl
  · cases e

private theorem seal_full (r z n f : List Cell) (b : Bool) :
    publishStatus.Exec (Square.bank (Compare.bank r z n f [.bit b]) {}) (Square.bank (Compare.bank r z n f [.bit b]) {}) 1 := by
  apply Runs.one rfl
  rintro ((i|i)|e)
  · cases i <;> rfl
  · cases i <;> rfl
  · cases e

def inner := (square false).seq ((square true).seq (equal.seq (dispatch.seq publishStatus)))

def block : Block Compare.Port := Mount.hide inner

def answer (A : ℕ) {N : ℕ} [NeZero N] (r z : ZMod N) : Option ℕ :=
  if r^2=z^2 then (compareRun A r z).1.map Subtype.val else none

def price (w : ℕ) {N : ℕ} (r z : ZMod N) : ℕ :=
  2*squarePrice w+w+8+(if r^2=z^2 then Compare.price w (r-z).val N else 0)

theorem exec {N w : ℕ} [NeZero N] (A : ℕ) (fit : N<2^w) (r z : ZMod N) :
    block.Exec (Compare.input w r z) (Compare.output w r z (answer A r z)) (price w r z) := by
  let M := Compare.input w r z
  let left : Extra := {left:=num w (r^2).val}
  let right : Extra := {left:=num w (r^2).val,right:=num w (z^2).val}
  have a := square_exec fit r false M {} rfl rfl rfl rfl
  have b := square_exec fit z true M left rfl rfl rfl rfl
  change (square false).Exec (Square.bank M {}) (Square.bank M left) _ at a
  change (square true).Exec (Square.bank M left) (Square.bank M right) _ at b
  have c := equal_exec fit (r^2) (z^2) M
  have noFlag (e : Bool) (i : Square.Wide) (h : i ≠ flag) : Square.bank M {guard:=[.bit e]} i = Square.bank M {} i := by
    rcases i with i|i
    · rfl
    · cases i <;> first | rfl | exact (h rfl).elim
  apply Mount.hide_exec (P:=inner)
  rw [←Square.fill,←Square.fill]
  by_cases eq : r^2=z^2
  · let s := (compareRun A r z).1.map Subtype.val
    have d : callCompare.Exec (Square.bank M {}) (Square.bank (Compare.output w r z s) {}) (Compare.price w (r-z).val N) := by
      apply compareLink.subrun (Compare.exec A fit r z)
      · intro i; cases i <;> rfl
      · intro i; cases i <;> rfl
      · rintro (i|i) h
        · cases h
        · cases i <;> rfl
    have passed : dispatch.Exec (Square.bank M {guard:=[.bit true]}) (Square.bank (Compare.output w r z s) {})
        (Compare.price w (r-z).val N+2) := Branch.run callCompare flag rfl (noFlag true) d
    have endStep := seal_full (num w r.val) (num w z.val) (num w N) ((s.map (num w)).getD []) s.isSome
    rw [decide_eq_true eq] at c
    simp only [answer,price,eq,ite_true]
    refine (a.seq (b.seq (c.seq (passed.seq endStep)))).mono ?_
    omega
  · have reject : dispatch.Exec (Square.bank M {guard:=[.bit false]}) (Square.bank M {}) 1 :=
      Branch.skip callCompare flag rfl (noFlag false)
    have endStep := seal_empty (num w r.val) (num w z.val) (num w N)
    rw [decide_eq_false eq] at c
    simp only [answer,price,eq,ite_false]
    refine (a.seq (b.seq (c.seq (reject.seq endStep)))).mono ?_
    omega

theorem clock_bound {N : ℕ} [NeZero N] (A : ℕ) (r z : ZMod N) :
    2*price N.size r z ≤ 4*(3*unitTicks A N + if r^2=z^2 then (compareRun A r z).2 else 0) := by
  have rest := Compare.clock_bound A r z
  have fixed : 2*(2*squarePrice N.size+N.size+8) ≤ 4*(3*unitTicks A N) := by
    rw [squarePrice,Mul.price_eq,unitTicks]
    ring_nf
    omega
  unfold price
  split <;> omega

theorem paid {N : ℕ} [NeZero N] (A : ℕ) (r z : ZMod N) :
    block.Paid (Compare.input N.size r z) (Compare.output N.size r z (answer A r z))
      (4*(3*unitTicks A N + if r^2=z^2 then (compareRun A r z).2 else 0)) := by
  intro p stream
  exact (((exec A (Nat.lt_size_self N) r z).toMachine block.stopped p stream).mono (clock_bound A r z)).halts
    (by simp [compile,enter])

end BitTape.Compare.Guard
#print axioms BitTape.Compare.Guard.paid
