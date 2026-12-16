module

public import BitTapeCompareStages
public import BitPublicFinalClock

@[expose] public section

/-! The public comparison returns the smaller of the Euclidean divisor
and the exact quotient only after the proper-factor check succeeds. -/
namespace BitTape.Compare
open BitTape.Mod
open BitTape.Pick.Scalar (num)
open BitPublicFinalClock (compareRun compare_value)
open BitPublicModularClock (unitTicks)
open NativePrimeInstructionClock (gcdMeter)
open KalaiCompositeHalving (proper)

inductive Final where
  | test | erase | done
  deriving DecidableEq

local instance : Fintype Final where
  elems := {.test,.erase,.done}
  complete i := by cases i <;> simp

def publishRule : Rule Wide Cell Final
  | .test,v => (if v status = some (.bit true) then .done else .erase, fun _ => .stay)
  | .erase,v =>
    if (v factor).isSome then (.erase,fun i => if i=factor then .pop else .stay)
    else (.done,fun _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

def publish : Block Wide where
  Aux := Empty
  PC := Final
  rule := fun q v =>
    let z := publishRule q (fun i => v (.inl i))
    (z.1,fun | .inl i => z.2 i | .inr _ => .stay)
  start := .test
  done := .done
  stopped _ := Prod.ext rfl (funext fun i => by cases i <;> rfl)

private theorem publish_spec (q : Final) (m : Store Wide Cell) :
    (publish.rule q (peek (Block.fill Empty m))).1 = (publishRule q (peek m)).1 := rfl

private theorem erase (x y n f : List Cell) :
    Runs publish.rule .erase (Block.fill Empty (store x y n f [.bit false] [] [] [] [])) .done
      (Block.fill Empty (store x y n [] [.bit false] [] [] [] [])) (f.length+1) := by
  induction f with
  | nil =>
    exact Runs.one rfl (fun i => by rcases i with i|e <;> first | (rcases i with i|i <;> cases i <;> rfl) | cases e)
  | cons c f ih =>
    have h : Runs publish.rule .erase (Block.fill Empty (store x y n (c :: f) [.bit false] [] [] [] []))
        .erase (Block.fill Empty (store x y n f [.bit false] [] [] [] [])) 1 :=
      Runs.one rfl (fun i => by rcases i with i|e <;> first | (rcases i with i|i <;> cases i <;> rfl) | cases e)
    exact (h.trans ih).mono (by simp; omega)

private theorem publish_exec (x y n f : List Cell) (ok : Bool) :
    publish.Exec (store x y n f [.bit ok] [] [] [] [])
      (store x y n (if ok then f else []) [.bit ok] [] [] [] []) (f.length+2) := by
  have next : Runs publish.rule .test (Block.fill Empty (store x y n f [.bit ok] [] [] [] []))
      (if ok then .done else .erase) (Block.fill Empty (store x y n f [.bit ok] [] [] [] [])) 1 := by
    apply Runs.one
    · rw [publish_spec]
      cases ok <;> rfl
    · rintro (i|e)
      · rfl
      · cases e
  cases ok with
  | false => exact (next.trans (erase x y n f)).mono (by omega)
  | true => exact next.mono (by omega)

def inner :=
  differ.seq (copyN.seq (euclid.seq (verify.seq (divide.seq (selectMin.seq (clear.seq publish))))))

def block : Block Port := Mount.hide inner

def input (w : ℕ) {N : ℕ} (r z : ZMod N) := bank (num w r.val) (num w z.val) (num w N) [] []
def output (w : ℕ) {N : ℕ} (r z : ZMod N) (o : Option ℕ) :=
  bank (num w r.val) (num w z.val) (num w N) ((o.map (num w)).getD []) [.bit o.isSome]

def price (w a N : ℕ) : ℕ := Gcd.price w a N+Verify.price w+Rem.price w w+11*w+25

private theorem verify_iff {w N d : ℕ} (fit : N<2^w) (hd : d<2^w) :
    validBits w N d=true ↔ proper N d := by
  unfold validBits proper
  have x : BitXHeap.value (low N w)=N := by rw [Update.low_eq,BitXHeap.value_encode fit]
  have y : BitXHeap.value (low d w)=d := by rw [Update.low_eq,BitXHeap.value_encode hd]
  rw [BitXHeap.verify_iff _ _ (by simp [low]),x,y]

private theorem canonical {N w d : ℕ} [NeZero N] (fit : N<2^w) (hd : d<2^w) :
    (PublicCanonicalFactor.check (N:=N) d).map Subtype.val =
      if validBits w N d then some (min d (N/d)) else none := by
  by_cases ok : proper N d
  · have h := (verify_iff fit hd).mpr ok
    simp [PublicCanonicalFactor.check,dite_eq_left ok,h]
  · have h := mt (verify_iff fit hd).mp ok
    simp [PublicCanonicalFactor.check,dite_eq_right ok,h]

theorem exec {N w : ℕ} [NeZero N] (A : ℕ) (fit : N<2^w) (r z : ZMod N) :
    block.Exec (input w r z) (output w r z ((compareRun A r z).1.map Subtype.val))
      (price w (r-z).val N) := by
  let x := num w r.val
  let y := num w z.val
  let n := num w N
  let a := (r-z).val
  let g := a.gcd N
  have dvd : g ∣ N := Nat.gcd_dvd_right _ _
  have pos : 0<g := Nat.pos_of_ne_zero (by
    intro eq
    obtain ⟨j,ej⟩ := dvd
    rw [eq,zero_mul] at ej
    exact NeZero.ne N ej)
  have hg := (Nat.le_of_dvd (NeZero.pos N) dvd).trans_lt fit
  have hq := (Nat.div_le_self N g).trans_lt fit
  let ok := validBits w N g
  let out := num w (min g (N/g))
  have a₀ := diff_exec fit r z
  have a₁ := copy_exec x y (num w a) n
  have a₂ := gcd_exec ((ZMod.val_lt (r-z)).trans fit) fit x y
  have a₃ := verify_exec w N g x y
  have a₄ := divide_exec pos fit hg x y [.bit ok]
  have a₅ := min_exec hg hq x y n [.bit ok] (num w (N%g))
  have a₆ := clear_exec x y n out [.bit ok] (num w g) (num w (N%g)) (num w (N/g))
  have a₇ := publish_exec x y n out ok
  have result := a₀.seq (a₁.seq (a₂.seq (a₃.seq (a₄.seq (a₅.seq (a₆.seq a₇))))))
  have ret : ((compareRun A r z).1.map Subtype.val) = if ok then some (min g (N/g)) else none := by
    rw [compare_value]
    exact canonical fit hg
  rw [ret]
  have args : output w r z (if ok then some (min g (N/g)) else none) =
      bank x y n (if ok then out else []) [.bit ok] := by cases ok <;> rfl
  rw [args]
  apply Mount.hide_exec (P:=inner)
  rw [input,←fill,←fill]
  refine result.mono ?_
  simp only [price,n,out,Update.num_length,Sub.price,Min.price]
  omega

theorem price_le (w a n : ℕ) :
    2*price w a n ≤ 128*((gcdMeter a n).2+1)*(w+1)^2 := by
  unfold price Gcd.price Gcd.loopPrice Gcd.roundPrice Gcd.Mark.price Verify.price Rem.price
  ring_nf
  omega

theorem clock_bound {N : ℕ} [NeZero N] (A : ℕ) (r z : ZMod N) :
    2*price N.size (r-z).val N ≤ 4*(compareRun A r z).2 := by
  apply (price_le _ _ _).trans
  unfold compareRun unitTicks
  ring_nf
  omega

theorem paid {N : ℕ} [NeZero N] (A : ℕ) (r z : ZMod N) :
    block.Paid (input N.size r z) (output N.size r z ((compareRun A r z).1.map Subtype.val))
      (4*(compareRun A r z).2) := by
  intro p stream
  exact (((exec A (Nat.lt_size_self N) r z).toMachine block.stopped p stream).mono (clock_bound A r z)).halts
    (by simp [compile,enter])

end BitTape.Compare
#print axioms BitTape.Compare.paid
