module

public import BitCantorDenseStep
public import GuardedCantorScalar

@[expose] public section

/-! Binary scalar evaluation on a concrete dense point. The odd add is
entered only after the double succeeds, and later stages are skipped on all
factor and invalid outcomes. -/
namespace BitCantorDenseScalar

open Polynomial GuardedCantorArithmetic BitCantorDenseCoefficients BitCantorDenseStep
open BitCantorDenseEuclid (map_bind)
open BitCantorDenseSetup (mapResult)
open scoped Polynomial

set_option maxHeartbeats 1600000

variable {n : ℕ} [NeZero n] [Fact (1<n)]

def identity (n : ℕ) : Pair n := ⟨[1],[]⟩

theorem identity_eq (n : ℕ) : pairImage (identity n) = GuardedCantorScalar.identity (ZMod n) := by
  simp [identity,pairImage,poly,GuardedCantorScalar.identity]

def power (f : Dense (ZMod n)) (a : Pair n) (k : ℕ) : Result (Pair n) :=
  if k=0 then .ok (identity n)
  else (power f a k.div2).bind fun b =>
    (addPoint f b b).bind fun d =>
    if k.bodd then addPoint f d a else .ok d
termination_by k
decreasing_by exact Nat.binaryRec_decreasing ‹k≠0›

theorem power_eq (f : Dense (ZMod n)) (a : Pair n) (k : ℕ) :
    mapResult pairImage (power f a k) = GuardedCantorScalar.power (poly f) (pairImage a) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [power,GuardedCantorScalar.power]
    by_cases z : k=0
    · simp only [if_pos z,mapResult,identity_eq]
    · rw [if_neg z,if_neg z]
      apply map_bind pairImage pairImage (ih k.div2 (Nat.binaryRec_decreasing z))
      intro b
      apply map_bind pairImage pairImage (add_eq_reference f b b)
      intro d
      cases bit : k.bodd
      · simp only [bit,Bool.false_eq_true,if_false,mapResult]
      · simpa only [bit,if_true] using add_eq_reference f d a

def stages (f : Dense (ZMod n)) : List ℕ → Pair n → Result (Pair n)
  | [], a => .ok a
  | k::ks, a => (power f a k).bind (stages f ks)

theorem stages_eq (f : Dense (ZMod n)) (ks : List ℕ) (a : Pair n) :
    mapResult pairImage (stages f ks a) = GuardedCantorScalar.stages (poly f) ks (pairImage a) := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    rw [stages,GuardedCantorScalar.stages]
    exact map_bind pairImage pairImage (power_eq f a k) ih

end BitCantorDenseScalar

set_option linter.hashCommand false in
#print axioms BitCantorDenseScalar.stages_eq
