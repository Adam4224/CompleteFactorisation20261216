module

public import BitTapeFieldPower

@[expose] public section

/-! Reuse a single multiplier with one extra tape for the original input.
Each bridge discards two expendable inputs of equal length. It restores
the saved operand while duplicating the current output for a square or
pairing it with the saved operand for a product. -/
namespace BitTape.FieldInverse
open BitTape.Field (word literal square powerStep)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseRecoveryCodec (Code)
open SparseSequentialBits (prod)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 8192
abbrev L := List Cell
abbrev Core := Option FieldMul.Stack
abbrev Stack := Option Core
variable {k : ℕ}

def localStore (f x a b y u v : L) : Store Core Cell
  | none => x
  | some .aux0 => u
  | some .aux1 => v
  | some i => FieldMul.setup f a b y i

def store (f x a b y : L) := localStore f x a b y [] []
def setup (f x y : L) : Store Stack Cell := Repeat.pair [] (store f x [] [] y)

def mulWires : Ports FieldMul.Stack Core where
  slot := some
  owner := id
  own _ := rfl
  unique _ _ h := h.symm

theorem put_mul (f x a b y : L) :
    mulWires.put (store f x [] [] []) (FieldMul.setup f a b y) = store f x a b y := by
  funext j
  rcases j with _|j
  · rfl
  · cases j <;> rfl

def multiply := mulWires.wire FieldMul.rule

theorem mul_stopped : Stopped multiply FieldMul.done := mulWires.stopped FieldMul.stopped

theorem mul_run (s : Seed k) (x : L) (a b : Code k) :
    let f := seedWord s
    Runs multiply FieldMul.start (store (literal f) x (word a) (word b) []) FieldMul.done
      (store (literal f) x (word a) (word b) (word (prod f a b))) (FieldMul.price k) := by
  have h := (FieldMul.run s a b).wire mulWires (store (literal (seedWord s)) x [] [] [])
  rw [put_mul,put_mul] at h
  exact h

inductive Mode where
  | product | duplicate | finish
  deriving DecidableEq

inductive Move where
  | wipe | grab | place | done
  deriving DecidableEq

instance : Fintype Move := ⟨{.wipe,.grab,.place,.done},by intro a; cases a <;> simp⟩

def idle : Core → Cmd Cell := fun _=>.stay

def wiped : Core → Cmd Cell
  | some .left | some .right => .pop
  | _ => .stay

def grab (c d : Cell) : Core → Cmd Cell
  | none | some .dst => .pop
  | some .aux0 => .push c
  | some .aux1 => .push d
  | _ => .stay

def place (m : Mode) (c d : Cell) : Core → Cmd Cell
  | some .aux0 | some .aux1 => .pop
  | none => .push c
  | some .left => .push d
  | some .right => .push (if m = .product then c else d)
  | _ => .stay

def bridge (m : Mode) : Rule Core Cell Move
  | .wipe,h =>
    match h (some .left) with
    | some _ => (.wipe,wiped)
    | none => (if m = .finish then .done else .grab,idle)
  | .grab,h =>
    match h none, h (some .dst) with
    | some c,some d => (.grab,grab c d)
    | _,_ => (.place,idle)
  | .place,h =>
    match h (some .aux0), h (some .aux1) with
    | some c,some d => (.place,place m c d)
    | _,_ => (.done,idle)
  | .done,_ => (.done,idle)

theorem bridge_stopped (m : Mode) : Stopped (bridge m) .done := fun _=>rfl

theorem wipe (m : Mode) (f x a b y : L) (len : a.length=b.length) :
    Runs (bridge m) .wipe (store f x a b y)
      (if m = .finish then .done else .grab) (store f x [] [] y) (a.length+1) := by
  induction a generalizing b with
  | nil =>
    have eq : b=[] := by simpa using len.symm
    subst b
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons c a ih =>
    cases b with
    | nil => simp at len
    | cons d b =>
      have t : Runs (bridge m) .wipe (store f x (c::a) (d::b) y)
          .wipe (store f x a b y) 1 := by
        apply Runs.one rfl
        rintro (_|i); · rfl
        cases i <;> rfl
      exact (t.trans (ih b (Nat.succ.inj len))).mono (by simp; omega)

theorem grab_run (m : Mode) (f x y u v : L) (len : x.length=y.length) :
    Runs (bridge m) .grab (localStore f x [] [] y u v)
      .place (localStore f [] [] [] [] (x.reverse++u) (y.reverse++v)) (x.length+1) := by
  induction x generalizing y u v with
  | nil =>
    have eq : y=[] := by simpa using len.symm
    subst y
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons c x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      have t : Runs (bridge m) .grab (localStore f (c::x) [] [] (d::y) u v)
          .grab (localStore f x [] [] y (c::u) (d::v)) 1 := by
        apply Runs.one rfl
        rintro (_|i); · rfl
        cases i <;> rfl
      simpa [Nat.add_comm 1] using t.trans (ih y (c::u) (d::v) (Nat.succ.inj len))

theorem place_run (m : Mode) (f x a b u v : L) (len : u.length=v.length) :
    Runs (bridge m) .place (localStore f x a b [] u v)
      .done (store f (u.reverse++x) (v.reverse++a)
        ((if m=.product then u.reverse else v.reverse)++b) []) (u.length+1) := by
  induction u generalizing x a b v with
  | nil =>
    have eq : v=[] := by simpa using len.symm
    subst v
    cases m <;> exact .one rfl (by intro i;cases i <;> rfl)
  | cons c u ih =>
    cases v with
    | nil => simp at len
    | cons d v =>
      have t : Runs (bridge m) .place (localStore f x a b [] (c::u) (d::v))
          .place (localStore f (c::x) (d::a) ((if m=.product then c else d)::b) [] u v) 1 := by
        apply Runs.one rfl
        rintro (_|i); · rfl
        cases i <;> rfl
      have h := t.trans (ih (c::x) (d::a) ((if m=.product then c else d)::b) v (Nat.succ.inj len))
      cases m <;> simpa [Nat.add_comm 1] using h

theorem bridge_run (m : Mode) (f : L) (x a b y : Code k) (active : m ≠ .finish) :
    Runs (bridge m) .wipe (store f (word x) (word a) (word b) (word y))
      .done (store f (word x) (word y) (if m=.product then word x else word y) []) (3*k+6) := by
  have t := wipe m f (word x) (word a) (word b) (word y) (by simp)
  rw [ite_eq_right active] at t
  have g := grab_run m f (word x) (word y) [] [] (by simp)
  have p := place_run m f [] [] [] (word x).reverse (word y).reverse (by simp)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Field.word_length] at t g p
  exact ((t.trans g).trans p).mono (by omega)

end BitTape.FieldInverse
#print axioms BitTape.FieldInverse.bridge_run
