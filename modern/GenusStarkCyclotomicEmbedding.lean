module
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import OneNormKW.NumberTheory.NumberField.Cyclotomic.KroneckerWeber
@[expose] public section

/-! Astra 6.2. Use the cyclic two-power branch of Roblot's cyclotomic
embedding argument, then present the image as an intermediate field. -/
namespace GenusStarkCyclotomicEmbedding
open NumberField IntermediateField
open scoped Cyclotomic

theorem embeds (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [IsCyclic (K ≃ₐ[ℚ] K)] (four : Module.finrank ℚ K = 4) :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ) := by
  let Qζ : ℕ → IntermediateField ℚ ℂ :=
    fun n ↦ if hn : n = 0 then ⊥ else ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯
  letI : ∀ n : ℕ, IsCyclotomicExtension {n} ℚ (Qζ n) := fun n => by
    unfold Qζ
    obtain rfl | hn := eq_or_ne n 0
    · rw [dite_eq_left rfl]
      exact IsCyclotomicExtension.isCyclotomicExtension_zero_iff.mpr
        (botEquiv ℚ ℂ).symm.surjective
    · have : NeZero n := ⟨hn⟩
      rw [dite_eq_right hn]
      exact (Complex.isPrimitiveRoot_exp n hn).intermediateField_adjoin_isCyclotomicExtension ℚ
  letI : ∀ n : ℕ, NumberField (Qζ n) := fun n => IsCyclotomicExtension.numberField {n} ℚ _
  letI : ∀ n : ℕ, IsAbelianGalois ℚ (Qζ n) := fun n =>
    IsCyclotomicExtension.isAbelianGalois {n} ℚ _
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  let f : K →ₐ[ℚ] ℂ := φ.toRatAlgHom
  let K₀ := f.fieldRange
  let e : K ≃ₐ[ℚ] K₀ := f.equivFieldRange
  letI : NumberField K₀ := NumberField.of_ringEquiv K K₀ e.toRingEquiv
  letI : IsGalois ℚ K₀ := IsGalois.of_algEquiv e
  letI : IsCyclic (K₀ ≃ₐ[ℚ] K₀) := e.autCongr.isCyclic.mp inferInstance
  have hK₀ : Module.finrank ℚ K₀ = 2 ^ 2 :=
    e.toLinearEquiv.finrank_eq.symm.trans four
  obtain ⟨n, hn, incl⟩ := kw_cyclic_two_pow_le_cyclotomic Qζ hK₀
  letI : NeZero n := ⟨hn⟩
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast hn⟩
  letI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact ⟨n, hn, ⟨(IsCyclotomicExtension.algEquiv {n} ℚ (Qζ n) (CyclotomicField n ℚ)).toAlgHom.comp
    ((inclusion incl).comp e.toAlgHom)⟩⟩

theorem subfield (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [IsCyclic (K ≃ₐ[ℚ] K)] (four : Module.finrank ℚ K = 4) :
    ∃ (n : ℕ) (_ : NeZero n) (F : IntermediateField ℚ (CyclotomicField n ℚ)),
      Nonempty (K ≃ₐ[ℚ] F) := by
  obtain ⟨n, hn, ⟨f⟩⟩ := embeds K four
  exact ⟨n, ⟨hn⟩, f.fieldRange, ⟨f.equivFieldRange⟩⟩

end GenusStarkCyclotomicEmbedding
#print axioms GenusStarkCyclotomicEmbedding.subfield
