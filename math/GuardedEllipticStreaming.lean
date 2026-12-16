module

public import GuardedEllipticProbability
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. Streaming the printed prime-power stages with the
same failure and factoring exits as the list specification. -/

namespace GuardedEllipticStreaming
open GenusTwoCompositeDraw GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStages GuardedEllipticTrial GuardedEllipticProbability

variable {n : ℕ}

def runPrime (A : ZMod n) (r : ℕ) : ℕ → RawPoint (ZMod n) → Result (RawPoint (ZMod n))
  | 0, P => .ok P
  | k+1, P =>
    match multiply A P r with
    | .ok Q => runPrime A r k Q
    | .factor d => .factor d
    | .invalid => .invalid

theorem runPrimeSpec (A : ZMod n) (r k : ℕ) (P : RawPoint (ZMod n)) :
    runPrime A r k P = stages A (List.replicate k r) P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [runPrime, List.replicate_succ, stages]
    cases multiply A P r <;> simp [Result.bind, ih]

/-- Keep the current integer and point, with a countdown for the
remaining candidates. A caller supplies its deterministic primality
decision, which may be the polynomial-time test used in the manuscript. -/
def scan (A : ZMod n) (primeTest : ℕ → Bool) (y : ℕ) :
    ℕ → ℕ → RawPoint (ZMod n) → Result (RawPoint (ZMod n))
  | 0, _, P => .ok P
  | count+1, r, P =>
    if primeTest r then
      match runPrime A r (Nat.log r (upper y)) P with
      | .ok Q => scan A primeTest y count (r+1) Q
      | .factor d => .factor d
      | .invalid => .invalid
    else scan A primeTest y count (r+1) P

theorem scanSpec (A : ZMod n) (primeTest : ℕ → Bool) (y count r : ℕ) (P : RawPoint (ZMod n)) :
    scan A primeTest y count r P =
      stages A (((List.range' r count).filter primeTest).flatMap
        (fun s => List.replicate (Nat.log s (upper y)) s)) P := by
  induction count generalizing r P with
  | zero => rfl
  | succ count ih =>
    rw [scan, show List.range' r (count+1)=r::List.range' (r+1) count from rfl]
    cases e : primeTest r with
    | false => simpa only [e, Bool.false_eq_true, ite_false, List.filter_cons] using ih r.succ P
    | true =>
      simp only [e, eq_self_iff_true, ite_true, List.filter_cons, List.flatMap_cons]
      rw [stagesAppend, ←runPrimeSpec]
      cases runPrime A r (Nat.log r (upper y)) P <;> simp [Result.bind, ih]

def trialStream (primeTest : ℕ → Bool) (y w : ℕ) (t : Draw (ZMod n)) :
    Result (RawPoint (ZMod n)) :=
  match test t.curve.Δ with
  | .zero => .invalid
  | .factor d => .factor d
  | .unit => scan t.A primeTest y (w+1) 0 t.raw

/-- All streaming program outcomes agree with the checked stage
specification whenever the supplied prime test agrees with primality. -/
theorem streamSpec (primeTest : ℕ → Bool) (correct : ∀ r, primeTest r = decide r.Prime)
    (y w : ℕ) (t : Draw (ZMod n)) : trialStream primeTest y w t=trial y w t := by
  unfold trialStream trial
  cases test t.curve.Δ with
  | zero => rfl
  | factor d => rfl
  | unit =>
    rw [scanSpec, printedStages, cutoffPrimes, List.range_eq_range']
    rw [show primeTest=(fun r => decide r.Prime) from funext correct]

/-- Worst number of guarded additions of one binary scalar operation.
An early factor or invalid exit only shortens the program. -/
def additionBudget (k : ℕ) : ℕ :=
  if k=0 then 0 else additionBudget k.div2+1+k.bodd.toNat
termination_by k
decreasing_by exact Nat.binaryRec_decreasing ‹k≠0›

theorem additionBudgetBound (k : ℕ) : additionBudget k≤2*k.size := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [additionBudget]
    by_cases zero : k=0
    · simp [zero]
    rw [if_neg zero]
    have half := ih k.div2 (Nat.binaryRec_decreasing zero)
    have bit : Nat.bit k.bodd k.div2=k := Nat.bit_bodd_div2 k
    have sizes : k.size=k.div2.size+1 := by
      have checked := Nat.size_bit (b := k.bodd) (n := k.div2) (bit.symm ▸ zero)
      rwa [bit] at checked
    have last : k.bodd.toNat≤1 := by cases k.bodd <;> decide
    omega

/-- Each prime is charged for every repeated addition chain. The bound
is linear in the Hasse cap's bit length, including at prime two. -/
theorem perPrimeAdditionBudget (y r : ℕ) (prime : r.Prime) :
    Nat.log r (upper y)*additionBudget r ≤ 4*(upper y).size := by
  let e := Nat.log r (upper y)
  let b := r.size-1
  have one : 1<r.size := Nat.lt_size.mpr prime.two_le
  have powR : (2:ℕ)^b≤r := Nat.lt_size.mp (by dsimp [b]; omega)
  have cap : r^e≤upper y := (printedExponent y r e prime).mpr le_rfl
  have exponents : b*e < (upper y).size := Nat.lt_size.mpr (calc
    (2:ℕ)^(b*e) = (2^b)^e := pow_mul _ _ _
    _ ≤ r^e := Nat.pow_le_pow_left powR _
    _ ≤ upper y := cap)
  have width : r.size≤2*b := by dsimp [b]; omega
  change e*additionBudget r≤4*(upper y).size
  calc
    _ ≤ e*(2*r.size) := Nat.mul_le_mul_left e (additionBudgetBound r)
    _ ≤ e*(2*(2*b)) := Nat.mul_le_mul_left e (Nat.mul_le_mul_left 2 width)
    _ = 4*(b*e) := by ring
    _ ≤ 4*(upper y).size := Nat.mul_le_mul_left 4 exponents.le

/-- The same native raw-tape bound holds for the streaming routine. -/
theorem streamSuccessCount {p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    [Fact p.Prime] [Fact q.Prime] (divides : p*q∣n) (cop : p.Coprime q)
    (primeTest : ℕ → Bool) (correct : ∀ r, primeTest r = decide r.Prime) (y w G L : ℕ)
    (target : G≤Nat.card {t : Draw (ZMod p) // TargetGood y w t})
    (second : ∀ r : ℕ, r.Prime → L≤Nat.card {t : Draw (ZMod q) // SecondGood r t}) :
    G*L*(n/(p*q))^3 ≤ Nat.card {t : Draw (ZMod n) //
      ∃ d, proper n d ∧ trialStream primeTest y w t=.factor d} := by
  simpa only [streamSpec primeTest correct, Succeeds] using
    rawSuccessCount divides cop y w G L target second

end GuardedEllipticStreaming
