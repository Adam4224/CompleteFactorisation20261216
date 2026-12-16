module

public import LPPActualConductorSharp
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Astra 6.2. Evaluate the local Frobenius factors at 1/q. The product
inequality in LPP II 5.8 then follows on the actual conductor rings
from the local polynomial factorization and degree statement of 5.6. -/
noncomputable section
namespace LPPConductorSpectral
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPCMMajorOrder LPPActualConductorSharp LPPActualConductor LPPActualClassNumber
open LPPConductorIndices
open scoped BigOperators Polynomial
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000

def localFactor (q : ℕ) (w : Multiset ℂ) : ℂ := (w.map fun z=>1-z/(q:ℂ)).prod

theorem spectral_factor {q : ℕ} (prime : q.Prime) (w : Multiset ℂ)
    (h : ∀ z∈w,‖z‖=1) : (1-1/(q:ℝ))^(Multiset.card w)≤‖localFactor q w‖ := by
  have q1 : (1:ℝ)<q := by exact_mod_cast prime.one_lt
  have q0 : (0:ℝ)<q := by linarith only [q1]
  have fac0 : 0≤(1:ℝ)-1/q := by
    have t := (div_le_one q0).mpr q1.le
    linarith only [t]
  induction' w using Multiset.induction_on with z w ih
  · simp [localFactor]
  have one := h z (Multiset.mem_cons_self _ _)
  have ih' := ih (fun q hq=>h q (Multiset.mem_cons_of_mem hq))
  have b : (1:ℝ)-1/q ≤ ‖(1:ℂ)-z/(q:ℂ)‖ := by
    have e : ‖z/(q:ℂ)‖=1/(q:ℝ) := by
      rw [norm_div,one,←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q0.le]
    have o : (1:ℝ) ≤ ‖(1:ℂ)-z/(q:ℂ)‖ + ‖z/(q:ℂ)‖ := by
      have k := norm_add_le ((1:ℂ)-z/(q:ℂ)) (z/(q:ℂ))
      rwa [sub_add_cancel,norm_one] at k
    linarith only [e,o]
  rw [Multiset.card_cons,pow_succ',localFactor,Multiset.map_cons,Multiset.prod_cons,norm_mul]
  exact mul_le_mul b ih' (pow_nonneg fac0 _) (norm_nonneg _)

theorem spectral_prime {q : ℕ} (prime : q.Prime) (w : Multiset ℂ)
    (h : ∀ z∈w,‖z‖=1) (degree : Multiset.card w≤2) :
    (1-1/(q:ℝ))^2≤‖localFactor q w‖ := by
  have q0 : (0:ℝ)<q := by exact_mod_cast prime.pos
  have bound : (1:ℝ)-1/q≤1 := by have t:=one_div_pos.mpr q0; linarith only [t]
  have fac0 : 0≤(1:ℝ)-1/q := by
    have q1 : (1:ℝ)<q := by exact_mod_cast prime.one_lt
    have t := (div_le_one q0).mpr q1.le
    linarith only [t]
  exact (pow_le_pow_of_le_one fac0 bound degree).trans (spectral_factor prime w h)

structure LocalFactors {p : ℕ} {a b : ℤ} (R : Regular p a b) where
  roots : ℕ→Multiset ℂ
  norm_one : ∀ q∈(fullIndex R).primeFactors,∀ z∈roots q,‖z‖=1
  degree : ∀ q∈(fullIndex R).primeFactors,Multiset.card (roots q)≤2
  identity : (actualFraction R:ℂ)=∏ q∈(fullIndex R).primeFactors,localFactor q (roots q)

theorem localFactors_bound {p : ℕ} {a b : ℤ} (R : Regular p a b) (F : LocalFactors R) :
    (primeProduct (fullIndex R))^2≤actualFraction R := by
  have nn : 0≤actualFraction R := by
    letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
    letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
    unfold actualFraction
    exact div_nonneg (mul_nonneg (LPPFiniteRingRank.frac_nonneg _) (LPPFiniteRingRank.frac_nonneg _))
      (mul_nonneg (LPPFiniteRingRank.frac_nonneg _) (LPPFiniteRingRank.frac_nonneg _))
  have nr : ‖(actualFraction R:ℂ)‖=actualFraction R := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
  rw [←nr,F.identity,norm_prod,primeProduct,←Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _=>sq_nonneg _) (fun q hq=>
    spectral_prime (Nat.prime_of_mem_primeFactors hq) (F.roots q) (F.norm_one q hq) (F.degree q hq))

def FactorInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b), Nonempty (LocalFactors R)

theorem finiteRing (F : FactorInput) : FiniteRingInput := by
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  change _ → indexRatio R*(primeProduct (Nat.card (ConductorAlgebra R ⧸ fullSubmodule R)))^2 ≤
    exactUnitsRatio R
  intro _
  obtain ⟨S⟩ := F p a b R
  rw [fullIndex_eq R,units_normalize R]
  have ir : 0 ≤ indexRatio R := by unfold indexRatio; positivity
  exact mul_le_mul_of_nonneg_left (localFactors_bound R S) ir

end LPPConductorSpectral

set_option linter.hashCommand false in
#print axioms LPPConductorSpectral.localFactors_bound
set_option linter.hashCommand false in
#print axioms LPPConductorSpectral.finiteRing
