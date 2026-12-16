module

public import BitGenusCMGaugeError

@[expose] public section

/-! Density of rational period combinations and the obstruction from conjugation. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)


theorem rational_dense (L : Periods M) : Dense (L.rational : Set V) := by
  intro z
  change z ∈ L.rational.topologicalClosure
  rw [← L.realBasis.sum_repr z]
  apply L.rational.topologicalClosure.sum_mem
  intro i _
  rw [L.basis_apply]
  generalize (L.realBasis.repr z) i = r
  refine Rat.denseRange_cast.induction_on (p := fun t : ℝ => t • L.ι (L.basis i) ∈ L.rational.topologicalClosure) r ?_ ?_
  · exact isClosed_closure.preimage (continuous_id.smul continuous_const)
  intro q
  apply subset_closure (s := (L.rational : Set V))
  apply (L.rational_iff _).mpr
  refine ⟨q.den,q.den_pos,?_⟩
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    show (q.den:ℝ) * q = q.num by rw [Rat.cast_def]; field_simp,
    Int.cast_smul_eq_zsmul,map_zsmul,L.proj_period,smul_zero]

theorem conj_obstruction : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) 0 := by
  intro h
  let f := fderiv ℂ (conj : ℂ → ℂ) 0
  have e : f.restrictScalars ℝ = Complex.conjCLE.toContinuousLinearMap :=
    (h.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have p (z : ℂ) : f z = conj z := DFunLike.congr_fun e z
  have q := f.map_smul Complex.I 1
  rw [smul_eq_mul,mul_one,p,p,map_one,smul_eq_mul,mul_one,Complex.conj_I] at q
  exact Complex.I_ne_zero (by linear_combination -q / 2)

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.conj_obstruction
