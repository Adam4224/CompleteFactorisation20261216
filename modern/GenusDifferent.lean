module
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.DedekindDomain.LinearDisjoint
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-! Astra 6.2. Base change of the different for linearly disjoint fraction
fields with finite projective, rather than free, integral coefficients.
The final ideal calculation follows Mathlib's free-module version. -/

noncomputable section
namespace GenusDifferent

open FractionalIdeal nonZeroDivisors IntermediateField Algebra Module Submodule
open scoped BigOperators

private theorem reconstruction_transpose {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (b : LinearMap.BilinForm k V)
    (nd : b.Nondegenerate) {n : ℕ} (e d : Fin n → V)
    (reconstruct : ∀ y : V, (∑ i, b (d i) y • e i) = y) (x : V) :
    (∑ i, b x (e i) • d i) = x := by
  apply (b.toDual nd).injective
  apply LinearMap.ext
  intro y
  simp only [LinearMap.BilinForm.toDual_def]
  conv_rhs => rw [← reconstruct y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

variable (A B : Type*) {K L : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Field L] [Algebra B L] [Algebra A L] [Algebra K L] [FiniteDimensional K L]
  [IsScalarTower A K L]
variable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [IsDomain R₁] [Algebra A R₁] [Algebra A R₂]
  [Algebra R₁ B] [Algebra R₂ B] [Algebra R₁ L] [Algebra R₂ L]
  [IsScalarTower A R₁ L] [IsScalarTower R₁ B L] [IsScalarTower R₂ B L] [Module.Finite A R₂]
variable {F₁ F₂ : IntermediateField K L} [Algebra R₁ F₁] [Algebra R₂ F₂] [IsTorsionFree R₁ F₁]
  [baseRight : IsScalarTower A R₂ F₂] [IsScalarTower R₁ F₁ L] [IsScalarTower R₂ F₂ L]
  [Algebra.IsSeparable K F₂] [Algebra.IsSeparable F₁ L]

theorem traceDual_le_span_map_traceDual [Module.Projective A R₂]
    [IsLocalization (Algebra.algebraMapSubmonoid R₂ A⁰) F₂] (h₁ : F₁.LinearDisjoint F₂)
    (h₂ : F₁ ⊔ F₂ = ⊤) :
    (traceDual R₁ F₁ (1 : Submodule B L)).restrictScalars R₁ ≤
      span R₁ (algebraMap F₂ L '' (traceDual A K (1 : Submodule R₂ F₂))) := by
  classical
  obtain ⟨n, f, g, -, -, section_eq⟩ := Module.Finite.exists_comp_eq_id_of_projective A R₂
  let inc := (IsScalarTower.toAlgHom A R₂ F₂).toLinearMap
  let incBase := Algebra.linearMap A K
  let x (i : Fin n) : R₂ := f (Pi.single i 1)
  let phi (i : Fin n) : R₂ →ₗ[A] A := (LinearMap.proj i).comp g
  have split (t : R₂) : (∑ i, phi i t • x i) = t := by
    change (∑ i, g t i • f (Pi.single i 1)) = t
    simp_rw [← map_smul]
    rw [← map_sum]
    have vector : (∑ i, g t i • Pi.single i (1 : A)) = g t := by
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
        LinearMap.sum_single_apply (fun _ : Fin n => A) (g t)
    rw [vector]
    exact DFunLike.congr_fun section_eq t
  let extended (i : Fin n) : F₂ →ₗ[K] K :=
    IsLocalizedModule.mapExtendScalars A⁰ inc incBase K (phi i)
  have on_integral (i : Fin n) (t : R₂) :
      extended i (inc t) = incBase (phi i t) := by
    simp [extended]
  let dual₂ := (traceForm K F₂).toDual (traceForm_nondegenerate K F₂)
  let y (i : Fin n) : F₂ := dual₂.symm (extended i)
  have dual_eval (i : Fin n) (t : F₂) : traceForm K F₂ (y i) t = extended i t := by
    exact DFunLike.congr_fun (dual₂.apply_symm_apply (extended i)) t
  have y_integral (i : Fin n) : y i ∈ traceDual A K (1 : Submodule R₂ F₂) := by
    apply mem_traceDual.mpr
    intro t ht
    rw [mem_one] at ht
    obtain ⟨r, rfl⟩ := ht
    change traceForm K F₂ (y i) (inc r) ∈ (algebraMap A K).range
    rw [dual_eval, on_integral]
    exact ⟨phi i r, rfl⟩
  let rec₂ : F₂ →ₗ[K] F₂ := ∑ i, (extended i).smulRight (inc (x i))
  have rec₂_id : rec₂ = LinearMap.id := by
    apply LinearMap.restrictScalars_injective A
    apply IsLocalizedModule.linearMap_ext A⁰ inc inc
    apply LinearMap.ext
    intro t
    change (∑ i, (extended i).smulRight (inc (x i))) (inc t) = inc t
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, on_integral]
    calc
      _ = inc (∑ i, phi i t • x i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        change algebraMap A K (phi i t) • inc (x i) = _
        rw [IsScalarTower.algebraMap_smul, map_smul]
      _ = inc t := congrArg inc (split t)
  have rec₂_apply (t : F₂) : (∑ i, extended i t • inc (x i)) = t := by
    simpa only [rec₂, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply] using
      DFunLike.congr_fun rec₂_id t
  let xL (i : Fin n) := algebraMap F₂ L (inc (x i))
  let yL (i : Fin n) := algebraMap F₂ L (y i)
  have transferred (i : Fin n) (t : F₂) :
      traceForm F₁ L (yL i) (algebraMap F₂ L t) = algebraMap K F₁ (extended i t) := by
    rw [← dual_eval, traceForm_apply, traceForm_apply]
    dsimp only [yL]
    rw [← map_mul, h₁.trace_algebraMap h₂]
  let recL : L →ₗ[F₁] L := ∑ i, (traceForm F₁ L (yL i)).smulRight (xL i)
  have recL_id : recL = LinearMap.id := by
    have h₂' : F₁.toSubalgebra ⊔ F₂.toSubalgebra = ⊤ := by
      simpa [sup_toSubalgebra_of_isAlgebraic_right] using congr(IntermediateField.toSubalgebra $h₂)
    let basis := Module.Free.chooseBasis K F₂
    apply (h₁.basisOfBasisRight h₂' basis).ext
    intro i
    rw [IntermediateField.LinearDisjoint.basisOfBasisRight_apply]
    change (∑ j, (traceForm F₁ L (yL j)).smulRight (xL j)) (algebraMap F₂ L (basis i)) = _
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, transferred, LinearMap.id_apply]
    have mapped := congrArg (algebraMap F₂ L) (rec₂_apply (basis i))
    calc
      _ = ∑ j, algebraMap K L (extended j (basis i)) * algebraMap F₂ L (inc (x j)) := by
        simp only [xL, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K F₁ L]
      _ = _ := by
        simpa only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K F₂ L] using mapped
  have recL_apply (t : L) : (∑ i, traceForm F₁ L (yL i) t • xL i) = t := by
    simpa only [recL, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply] using
      DFunLike.congr_fun recL_id t
  intro z hz
  have reconstruction := reconstruction_transpose (traceForm F₁ L)
    (traceForm_nondegenerate F₁ L) xL yL recL_apply z
  rw [← reconstruction]
  apply Submodule.sum_mem
  intro i _
  have intx : xL i ∈ (1 : Submodule B L) := by
    change algebraMap F₂ L (algebraMap R₂ F₂ (x i)) ∈ (1 : Submodule B L)
    rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R₂ B L, mem_one]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := mem_traceDual.mp hz (xL i) intx
  rw [← ha, IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ a (subset_span ⟨y i, y_integral i, rfl⟩)

attribute [local instance] FractionRing.liftAlgebra

variable [IsDomain A] [IsDedekindDomain B] [IsDedekindDomain R₁] [IsDedekindDomain R₂]
    [IsFractionRing B L] [IsFractionRing R₁ F₁] [IsFractionRing R₂ F₂] [IsIntegrallyClosed A]
    [IsIntegralClosure B R₁ L] [IsTorsionFree R₁ B] [IsTorsionFree R₂ B]

set_option linter.overlappingInstances false

theorem differentIdeal_dvd_map_differentIdeal [Algebra.IsIntegral R₂ B]
    [Module.Projective A R₂] [IsLocalization (Algebra.algebraMapSubmonoid R₂ A⁰) F₂]
    (h₁ : F₁.LinearDisjoint F₂) (h₂ : F₁ ⊔ F₂ = ⊤) :
    differentIdeal R₁ B ∣ Ideal.map (algebraMap R₂ B) (differentIdeal A R₂) := by
  have : Algebra.IsSeparable (FractionRing A) (FractionRing R₂) := by
    refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv A K).symm.toRingEquiv
          (FractionRing.algEquiv R₂ F₂).symm.toRingEquiv ?_
    ext _
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv A K).symm
      (FractionRing.algEquiv R₂ ↥F₂).symm _
  rw [Ideal.dvd_iff_le, ← coeIdeal_le_coeIdeal L, coeIdeal_differentIdeal R₁ F₁ L B,
    ← extendedHom_coeIdeal_eq_map L B (K := F₂), le_inv_comm _ (by simp), ← map_inv₀,
    coeIdeal_differentIdeal A K, inv_inv, ← coeToSubmodule_le_coeToSubmodule,
    coeToSubmodule_dual_one, coeToSubmodule_extendedHom_eq_span, ← coeToSet_coeToSubmodule,
    coeToSubmodule_dual_one]
  · have := Submodule.span_mono (R := B) <| traceDual_le_span_map_traceDual A B R₁ R₂ h₁ h₂
    rwa [← span_coe_eq_restrictScalars, span_span_of_tower, span_span_of_tower, span_eq] at this
  · exact (_root_.map_ne_zero _).mpr <| coeIdeal_eq_zero.not.mpr differentIdeal_ne_bot

/-- Over a Dedekind base, finite torsion-free coefficients are projective. -/
theorem differentIdeal_dvd_map_differentIdeal_of_dedekind [IsDedekindDomain A]
    [IsTorsionFree A R₂] [Algebra.IsIntegral R₂ B]
    [IsLocalization (Algebra.algebraMapSubmonoid R₂ A⁰) F₂]
    (h₁ : F₁.LinearDisjoint F₂) (h₂ : F₁ ⊔ F₂ = ⊤) :
    differentIdeal R₁ B ∣ Ideal.map (algebraMap R₂ B) (differentIdeal A R₂) := by
  let _ : Module.FinitePresentation A R₂ := Module.finitePresentation_of_finite A R₂
  let _ : Module.Projective A R₂ := Module.Flat.projective_of_finitePresentation (R := A) (M := R₂)
  exact differentIdeal_dvd_map_differentIdeal A B R₁ R₂ h₁ h₂

end GenusDifferent

#print axioms GenusDifferent.differentIdeal_dvd_map_differentIdeal
#print axioms GenusDifferent.differentIdeal_dvd_map_differentIdeal_of_dedekind
