module

public import GenusExactCyclotomicFilters
public import GenusStarkTowerZero
public import OneNormKW.NumberTheory.NumberField.Cyclotomic.KroneckerWeber
public import Mathlib.Tactic

@[expose] public section

/-! A quadratic field has exactly two characters in the cyclotomic
factorization. Identify the nontrivial primitive factor and record its parity
when the field is totally real. -/
noncomputable section
namespace BitGenusQuadraticCharacter
open NumberField IntermediateField IsCyclotomicExtension.Rat GenusExactCyclotomicFilters
open scoped Cyclotomic ComplexConjugate Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 255

def RealEmbeddings (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (f : K →ₐ[ℚ] ℂ) (x : K), (f x).im = 0

def Factor (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m), χ ≠ 1 ∧ χ.IsPrimitive ∧
    χ⁻¹ = χ ∧ (RealEmbeddings K → χ.Even) ∧
    ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s

section Cyclotomic
variable (q : ℕ) [NeZero q] (L : Type) [Field L] [NumberField L]
    [IsCyclotomicExtension {q} ℚ L]

theorem two_characters (F : IntermediateField ℚ L) (degree : Module.finrank ℚ F = 2) :
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ χ⁻¹ = χ ∧ characters q L F = {1, χ} := by
  let : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {q} ℚ L
  let H := intermediateFieldEquivSubgroupChar q L ℂ F
  have mem (χ : DirichletCharacter ℂ q) : χ ∈ characters q L F ↔ χ ∈ H := by
    simp [characters, H, mem_intermediateFieldEquivSubgroupChar_iff]
  have card : (characters q L F).card = 2 := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) mem)).trans
      ((card_intermediateFieldEquivSubgroupChar q L ℂ F).trans degree)
  have principal := (mem 1).mpr H.one_mem
  obtain ⟨χ, only⟩ := Finset.card_eq_one.mp (show ((characters q L F).erase 1).card = 1 by
    rw [Finset.card_erase_of_mem principal, card])
  obtain ⟨ne, inside⟩ := Finset.mem_erase.mp
    (show χ ∈ (characters q L F).erase 1 by simp [only])
  have inverse : χ⁻¹ ∈ characters q L F := (mem _).mpr (H.inv_mem ((mem _).mp inside))
  have inv : χ⁻¹ = χ := Finset.mem_singleton.mp
    (only ▸ (Finset.mem_erase.mpr ⟨inv_ne_one.mpr ne, inverse⟩ :
      χ⁻¹ ∈ (characters q L F).erase 1))
  exact ⟨χ, ne, inv, by rw [← Finset.insert_erase principal, only]⟩

private theorem neg_one_val : (-1 : ZMod q).val + 1 = q := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rw [ZMod.val_neg_one]

theorem conjugate (f : L →ₐ[ℚ] ℂ) (x : L) :
    f ((galEquivZMod q L).symm (-1) x) = conj (f x) := by
  let σ := (galEquivZMod q L).symm (-1)
  let ζ := IsCyclotomicExtension.zeta q ℚ L
  have hz : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q ℚ L
  have agree : f.comp σ.toAlgHom = (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp f := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change f (σ ζ) = conj (f ζ)
    rw [galEquivZMod_apply_of_pow_eq q L σ hz.pow_eq_one,
      show galEquivZMod q L σ = -1 from MulEquiv.apply_symm_apply _ _, map_pow]
    have hζ : IsPrimitiveRoot (f ζ) q := hz.map_of_injective f.injective
    rw [← Complex.inv_eq_conj (hζ.norm'_eq_one (NeZero.ne q))]
    apply eq_inv_of_mul_eq_one_right
    change f ζ * (f ζ) ^ (-1 : ZMod q).val = 1
    rw [← pow_succ', neg_one_val, hζ.pow_eq_one]
  exact DFunLike.congr_fun agree x

include q in
theorem factor_subfield {K : Type} [Field K] [NumberField K] (F : IntermediateField ℚ L)
    (e : K ≃ₐ[ℚ] F) (degree : Module.finrank ℚ K = 2) : Factor K := by
  obtain ⟨χ, ne, inv, pair⟩ := two_characters q L F (e.toLinearEquiv.finrank_eq.symm.trans degree)
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  refine ⟨χ.conductor, inferInstance, χ.primitiveCharacter, ?_, χ.primitiveCharacter_isPrimitive,
    ?_, ?_, ?_⟩
  · intro eq
    exact ne (by rw [← χ.changeLevel_primitiveCharacter, eq, map_one])
  · apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
    rw [map_inv, χ.changeLevel_primitiveCharacter, inv]
  · intro hK
    have hχ : χ ∈ characters q L F := by simp [pair]
    simp only [characters, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    let σ := (galEquivZMod q L).symm (-1)
    have fixes : σ ∈ F.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      let f : L →ₐ[ℚ] ℂ := (Classical.choice (inferInstance : Nonempty (L →+* ℂ))).toRatAlgHom
      have real := hK ((f.comp F.val).comp e.toAlgHom) (e.symm ⟨x,hx⟩)
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at real
      apply f.injective
      exact (conjugate q L f x).trans (Complex.conj_eq_iff_im.mpr real)
    have ev := hχ σ fixes
    rw [show galEquivZMod q L σ = -1 from MulEquiv.apply_symm_apply _ _] at ev
    have neg := χ.primitiveCharacter_apply_of_isCoprime (a := -1) ⟨-1, 0, by ring⟩
    unfold DirichletCharacter.Even
    simpa using neg.trans (by simpa using ev : χ ((-1 : ℤ) : ZMod q) = 1)
  · intro s hs
    rw [GenusStarkTowerZero.equiv_series e s, factorization q L F s hs, pair,
      Finset.prod_pair ne.symm]
    congr 1
    have trivial (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hd : d = 1) :
        ψ.LFunction s = riemannZeta s := by
      subst d
      rw [DirichletCharacter.LFunction_modOne_eq]
    let : NeZero (1 : DirichletCharacter ℂ q).conductor :=
      ⟨(1 : DirichletCharacter ℂ q).conductor_ne_zero⟩
    exact trivial _ _ DirichletCharacter.conductor_one
end Cyclotomic

/-- The degree-two case of the cyclotomic embedding, followed by the two-factor
Euler product. We can use the concrete subfield of the complex numbers directly. -/
theorem factor (K : Type) [Field K] [NumberField K] (two : Module.finrank ℚ K = 2) :
    Factor K := by
  let : Algebra.IsQuadraticExtension ℚ K := { toFree := inferInstance, finrank_eq_two' := two }
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (K ≃ₐ[ℚ] K) :=
    isCyclic_of_prime_card (p := 2) ((IsGalois.card_aut_eq_finrank ℚ K).trans two)
  let Qζ : ℕ → IntermediateField ℚ ℂ :=
    fun n ↦ if hn : n = 0 then ⊥ else ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯
  let : ∀ n : ℕ, IsCyclotomicExtension {n} ℚ (Qζ n) := fun n => by
    unfold Qζ
    obtain rfl | hn := eq_or_ne n 0
    · rw [dite_eq_left rfl]
      exact IsCyclotomicExtension.isCyclotomicExtension_zero_iff.mpr
        (botEquiv ℚ ℂ).symm.surjective
    · have : NeZero n := ⟨hn⟩
      rw [dite_eq_right hn]
      exact (Complex.isPrimitiveRoot_exp n hn).intermediateField_adjoin_isCyclotomicExtension ℚ
  let : ∀ n : ℕ, NumberField (Qζ n) := fun n => IsCyclotomicExtension.numberField {n} ℚ _
  let : ∀ n : ℕ, IsAbelianGalois ℚ (Qζ n) := fun n =>
    IsCyclotomicExtension.isAbelianGalois {n} ℚ _
  let f : K →ₐ[ℚ] ℂ := (Classical.choice (inferInstance : Nonempty (K →+* ℂ))).toRatAlgHom
  let e := f.equivFieldRange
  let : NumberField f.fieldRange := NumberField.of_ringEquiv K _ e.toRingEquiv
  let : IsGalois ℚ f.fieldRange := IsGalois.of_algEquiv e
  let : IsCyclic (f.fieldRange ≃ₐ[ℚ] f.fieldRange) := e.autCongr.isCyclic.mp inferInstance
  have rank : Module.finrank ℚ f.fieldRange = 2 ^ 1 :=
    e.toLinearEquiv.finrank_eq.symm.trans two
  obtain ⟨n, hn, incl⟩ := kw_cyclic_two_pow_le_cyclotomic Qζ rank
  let : NeZero n := ⟨hn⟩
  let g := (inclusion incl).comp e.toAlgHom
  exact factor_subfield n (Qζ n) g.fieldRange g.equivFieldRange two

end BitGenusQuadraticCharacter
set_option linter.hashCommand false in
#print axioms BitGenusQuadraticCharacter.factor
