module

public import ProbeRelativeNorm

@[expose] public section

/-! Astra 6.2. For the integral primitive generator the order
discriminant is the signed norm of the derivative of its monic
minimal polynomial, the ordinary polynomial discriminant formula. -/

noncomputable section
namespace ProbePolynomialDiscriminant
open NumberField Polynomial PublicFieldSquares IsDedekindDomain Module
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]
local notation "d" => Module.finrank ℚ K

private def powerBasis (b : 𝓞 K) (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤) :
    PowerBasis ℚ K :=
  (Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (algebraMap (𝓞 K) K b))).map
    ((Subalgebra.equivOfEq _ _ gen).trans Subalgebra.topEquiv)

private theorem rationalize (b : 𝓞 K) (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤) :
    (ProbeGlobalDiscriminant.orderDiscriminant b : ℚ) = Algebra.discr ℚ (powerBasis b gen).basis := by
  classical
  let pb := powerBasis b gen
  let c := pb.basis.reindex (finCongr pb.finrank.symm)
  have pbgen : pb.gen = algebraMap (𝓞 K) K b := by simp [pb, powerBasis]
  have c_pow (i : Fin d) : c i = algebraMap (𝓞 K) K (b^i.val) := by
    rw [Basis.reindex_apply, pb.basis_eq_pow, pbgen, map_pow]
    rfl
  have r : (ProbeGlobalDiscriminant.orderDiscriminant b : ℚ) = Algebra.discr ℚ c := by
    simp only [ProbeGlobalDiscriminant.orderDiscriminant, Algebra.discr_def]
    change algebraMap ℤ ℚ _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      c_pow, ← map_mul (algebraMap (𝓞 K) K)]
    exact Algebra.coe_trace_int _
  rw [r]
  simpa only [c, Basis.coe_reindex] using Algebra.discr_reindex ℚ pb.basis (finCongr pb.finrank.symm)

theorem order_discr_nonzero (b : 𝓞 K) (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤) :
    ProbeGlobalDiscriminant.orderDiscriminant b ≠ 0 := by
  rw [← (Int.cast_injective (α := ℚ)).ne_iff, Int.cast_zero, rationalize b gen]
  exact Algebra.discr_not_zero_of_basis ℚ (powerBasis b gen).basis

theorem order_discr_eq_signed_derivative_norm (b : 𝓞 K)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤) (g : ℤ[X])
    (hg : minpoly ℤ b = g) :
    ProbeGlobalDiscriminant.orderDiscriminant b =
      (-1)^(d*(d-1)/2) * Algebra.norm ℤ (aeval b (derivative g)) := by
  apply (Int.cast_injective (α := ℚ))
  rw [rationalize b gen, Algebra.discr_powerBasis_eq_norm, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Algebra.coe_norm_int]
  rw [show (powerBasis b gen).gen = algebraMap (𝓞 K) K b by
    simp [powerBasis]]
  rw [minpoly.isIntegrallyClosed_eq_field_fractions ℚ K b.isIntegral, hg, derivative_map,
    aeval_map_algebraMap, aeval_algebraMap_apply]

section Quadratic
variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsScalarTower ℚ K L]
  [FiniteDimensional K L] [IsScalarTower (𝓞 K) (𝓞 L) L]
  [IsIntegralClosure (𝓞 L) (𝓞 K) L] [NoZeroSMulDivisors (𝓞 K) (𝓞 L)]

theorem supported_quadratic_discriminant_bound (b : 𝓞 K)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤) (g : ℤ[X]) (hg : minpoly ℤ b = g)
    {D : ℕ} (hD : D ≠ 0) (degree : Module.finrank K L = 2)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K)) (τgen : Algebra.adjoin K {τ} = ⊤)
    (nontrivial : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (supported : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup (𝓞 K) _ _ K _ _ _
      (ProbeMinkowskiAllowance.support (K := K) D) 2) :
    (NumberField.discr L).natAbs ≤
      ((-1)^(d*(d-1)/2) * Algebra.norm ℤ (aeval b (derivative g)) : ℤ).natAbs^2 * (4*D)^d := by
  have cover : ∀ v ∈ ProbeMinkowskiAllowance.support (K := K) D, (D : 𝓞 K) ∈ v.asIdeal :=
    fun _ h => h
  have nonzero : (D : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have divides := ProbeDiscriminantIdeal.differentNorm_dvd_bound degree u τ τsq τgen nontrivial
    (ProbeMinkowskiAllowance.support (K := K) D) supported (D : 𝓞 K) nonzero cover
  rw [← order_discr_eq_signed_derivative_norm b gen g hg]
  exact ProbeRelativeNorm.absolute_discriminant_bound b (order_discr_nonzero b gen) degree hD divides

end Quadratic
end ProbePolynomialDiscriminant

#print axioms ProbePolynomialDiscriminant.order_discr_nonzero
#print axioms ProbePolynomialDiscriminant.order_discr_eq_signed_derivative_norm
#print axioms ProbePolynomialDiscriminant.supported_quadratic_discriminant_bound
