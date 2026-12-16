module

public import BitTapeOrderMultiply
public import BitPublicLiftClock

@[expose] public section

/-! Metered rectangular list maps. The abstract coefficient receipt
uses a positive denominator and leaves both operands unchanged. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


def Spec (P : Block Port) (C : ℕ) (f : ℤ → ℤ → L) : Prop :=
  ∀ (A : ℕ) (q a : ℤ), 0<q → P.Exec (bank (term a) (term q) [])
    (bank (term a) (term q) (f q a)) (C*divideTicks A a q)

def swap : Link Port Port where
  toSlot
    | .x => some .y
    | .y => some .x
    | .out => some .out
  fromSlot
    | .x => some .y
    | .y => some .x
    | .out => some .out
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def reverse (P : Block Port) := swap.subcall P

theorem reversed {P : Block Port} {a b c : L} {n : ℕ}
    (h : P.Exec (bank a b []) (bank a b c) n) :
    (reverse P).Exec (bank b a []) (bank b a c) n :=
  swap.subrun h (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i e; cases i <;> cases e)

theorem divide_le (A : ℕ) (a q : ℤ) : 16*(width a+width q+1) ≤ divideTicks A a q :=
  Nat.mul_le_mul (by omega) (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

def mapCoeff (P : Block Port) : Block Port :=
  Stream.scaleLink.subcall (((Stream.pair (reverse P) true).loop .b).seq Stream.scaleEnd)

open BitTape.Order.Stream (Tail st)

theorem map_tail {P : Block Port} {C : ℕ} {f : ℤ → ℤ → ℤ}
    (spec : Spec P C (fun q a => term (f q a))) (A : ℕ) (q : ℤ) (hq : 0<q)
    (p : Word) (s u : L) :
    Tail (Stream.pair (reverse P) true) Stream.scaleEnd .b (st [] (word p) (term q) [] [] s u [])
      (st (u.reverse++word (mapRun A q (f q) p).1) (s.reverse++word p) (term q) [] [] [] [] [])
      ((3*C+1)*(mapRun A q (f q) p).2+s.length+u.length+5) := by
  induction p generalizing s u with
  | nil =>
    simp only [mapRun,Stream.word_nil,List.append_nil]
    exact Tail.exit rfl (Stream.scaleEnd_exec _ _ _) (by omega)
  | cons a p ih =>
    have op := reversed (spec A q a hq)
    have w := Stream.coeff_length op
    have d := divide_le A a q
    have body := Stream.pair_exec op true [] (word p) s u []
    have tail := ih ((record a).reverse++s) ((record (f q a)).reverse++u)
    simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at tail
    simp only [mapRun,Stream.word_cons]
    apply Tail.iter (by intro e; cases e) body tail
    simp only [List.length_append,List.length_reverse,Stream.record_length]
    have e (t r : ℕ) : (3*C+1)*(t+r) = 3*(C*t)+t+(3*C+1)*r := by ring
    rw [e]
    omega

theorem map_exec {P : Block Port} {C : ℕ} {f : ℤ → ℤ → ℤ}
    (spec : Spec P C (fun q a => term (f q a))) (A : ℕ) (q : ℤ) (hq : 0<q)
    (p : Word) : (mapCoeff P).Exec (bank (term q) (word p) [])
      (bank (term q) (word p) (word (mapRun A q (f q) p).1))
      ((3*C+1)*(mapRun A q (f q) p).2+5) := by
  have h := (map_tail spec A q hq p [] []).exec
  apply Block.Exec.mono (Stream.scaleLink.subrun h (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e))
  simp

def Center (P : Block Port) (C : ℕ) := Spec P C (fun q a => term (HenselCertificate.center q a))
def Quotient (P : Block Port) (C : ℕ) := Spec P C (fun q a => term (a/q))
def Divides (P : Block Port) (C : ℕ) := Spec P C (fun q a => [.bit (decide (q ∣ a))])

theorem center_exec {P : Block Port} {C : ℕ} (h : Center P C)
    (A : ℕ) (q : ℤ) (hq : 0<q) (p : Word) : (mapCoeff P).Exec (bank (term q) (word p) [])
      (bank (term q) (word p) (word (centerRun A q p).1)) ((3*C+1)*(centerRun A q p).2+5) :=
  map_exec (f:=HenselCertificate.center) h A q hq p

theorem quotient_exec {P : Block Port} {C : ℕ} (h : Quotient P C)
    (A : ℕ) (q : ℤ) (hq : 0<q) (p : Word) : (mapCoeff P).Exec (bank (term q) (word p) [])
      (bank (term q) (word p) (word (quotientRun A q p).1)) ((3*C+1)*(quotientRun A q p).2+5) :=
  map_exec (f:=fun q a=>a/q) h A q hq p

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.center_exec
#print axioms BitTape.Order.Lift.quotient_exec
