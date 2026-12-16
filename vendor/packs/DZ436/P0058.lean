-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0053
public import DZ436.P0054
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.BaseChange
public import DZ436.P0052
public import DZ436.P0047
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.Support
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.GaloisNorm
public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.GaloisDescent
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Galois descent for idele classes

For a finite Galois extension `L/K`, the Galois action on relative ideles
preserves principal ideles and hence descends to the relative idele class
group. Noether's form of Hilbert 90 then shows that every fixed
class has a fixed representative. Together with fixed-idele descent, this identifies
the fixed subgroup with the embedded copy of `C_K`.
-/

open scoped NumberField
open NumberField

noncomputable section


variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

namespace RelativeIdeleGroup

omit [NumberField L] [FiniteDimensional K L] in
/-- The diagonal copy of `Lˣ` in the relative ideles is injective. -/
theorem principalIdele_injective :
    Function.Injective (principalIdele K L) := by
  exact Units.map_injective
    (Algebra.TensorProduct.includeRight_injective
      (B := L)
      (NumberField.AdeleRing.algebraMap_injective
        (R := 𝓞 K) (K := K)))

omit [NumberField L] [FiniteDimensional K L] in
/-- Galois conjugation preserves the principal-relative-idele
congruence, so it acts on the quotient class group. -/
instance principalQuotientAction :
    MulAction.QuotientAction (L ≃ₐ[K] L)
      (principalSubgroup K L) where
  inv_mul_mem σ {a a'} h := by
    rcases h with ⟨x, hx⟩
    refine
      ⟨Units.map σ.toRingEquiv.toMonoidHom x, ?_⟩
    rw [← smul_principalIdele K L σ x, hx]
    simp [smul_def]

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem smul_class_mk
    (σ : L ≃ₐ[K] L) (a : RelativeIdeleGroup K L) :
    σ •
        (QuotientGroup.mk'
          (principalSubgroup K L) a) =
      QuotientGroup.mk'
        (principalSubgroup K L) (σ • a) :=
  rfl

/-- The quotient Galois action on relative idele classes, viewed as an
action by group automorphisms. -/
@[reducible]
noncomputable def relativeIdeleClassMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) (ClassGroup K L) := by
  letI := relativeIdeleMulDistribMulAction K L
  exact Function.Surjective.mulDistribMulAction
    (QuotientGroup.mk' (principalSubgroup K L))
    (QuotientGroup.mk'_surjective (principalSubgroup K L))
    (fun _ _ ↦ rfl)

/-- The subgroup of relative idele classes fixed by every Galois
automorphism. -/
def galoisFixedClassSubgroup :
    Subgroup (ClassGroup K L) := by
  letI := relativeIdeleClassMulDistribMulAction K L
  exact FixedPoints.subgroup (L ≃ₐ[K] L) (ClassGroup K L)

omit [NumberField L] [FiniteDimensional K L] in
/-- Every class coming from `C_K` is Galois fixed. -/
theorem classInclusion_range_le_galoisFixed :
    (classInclusion K L).range ≤
      galoisFixedClassSubgroup K L := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk_surjective c
  intro σ
  change
    σ •
        QuotientGroup.mk'
          (principalSubgroup K L)
          (inclusion K L a) =
      QuotientGroup.mk'
        (principalSubgroup K L)
        (inclusion K L a)
  rw [smul_class_mk, smul_inclusion]

omit [NumberField L] in
/-- A Galois-fixed relative idele class has a Galois-fixed idele
representative. This is the Noether–Hilbert-90 step in idele-class descent. -/
theorem exists_fixed_representative_of_fixed_class
    [IsGalois K L]
    (a : RelativeIdeleGroup K L)
    (ha :
      ∀ σ : L ≃ₐ[K] L,
        σ •
            QuotientGroup.mk'
              (principalSubgroup K L) a =
          QuotientGroup.mk'
            (principalSubgroup K L) a) :
    ∃ a' : RelativeIdeleGroup K L,
      QuotientGroup.mk'
          (principalSubgroup K L) a' =
        QuotientGroup.mk'
          (principalSubgroup K L) a ∧
      ∀ σ : L ≃ₐ[K] L, σ • a' = a' := by
  classical
  let := relativeIdeleMulDistribMulAction K L
  have hex :
      ∀ σ : L ≃ₐ[K] L,
        ∃ x : Lˣ,
          principalIdele K L x =
            (σ • a) / a := by
    intro σ
    have hmem :
        (σ • a) / a ∈ principalSubgroup K L := by
      exact (QuotientGroup.eq_iff_div_mem).1 (ha σ)
    exact hmem
  let f : (L ≃ₐ[K] L) → Lˣ :=
    fun σ ↦ Classical.choose (hex σ)
  have hf_spec :
      ∀ σ : L ≃ₐ[K] L,
        principalIdele K L (f σ) =
          (σ • a) / a :=
    fun σ ↦ Classical.choose_spec (hex σ)
  have hf_cocycle :
      groupCohomology.IsMulCocycle₁ f := by
    intro σ τ
    apply principalIdele_injective K L
    have hsmul :
        principalIdele K L (σ • f τ) =
          σ • principalIdele K L (f τ) := by
      calc
        principalIdele K L (σ • f τ) =
            principalIdele K L
              (Units.map
                σ.toRingEquiv.toMonoidHom (f τ)) := by
          congr 1
        _ = σ • principalIdele K L (f τ) :=
          (smul_principalIdele K L σ (f τ)).symm
    rw [map_mul, hsmul,
      hf_spec (σ * τ), hf_spec τ, hf_spec σ,
      smul_div', ← mul_smul]
    exact (div_mul_div_cancel _ _ _).symm
  obtain ⟨β, hβ⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      f hf_cocycle
  let a' : RelativeIdeleGroup K L :=
    a / principalIdele K L β
  have hratio :
      ∀ σ : L ≃ₐ[K] L,
        (σ • principalIdele K L β) /
            principalIdele K L β =
          (σ • a) / a := by
    intro σ
    have hβ' :
        Units.map σ.toRingEquiv.toMonoidHom β / β =
          f σ := by
      calc
        Units.map σ.toRingEquiv.toMonoidHom β / β =
            σ • β / β := by
          congr 2
        _ = f σ := hβ σ
    rw [smul_principalIdele,
      ← map_div, hβ', hf_spec σ]
  have ha'fixed :
      ∀ σ : L ≃ₐ[K] L, σ • a' = a' := by
    intro σ
    change
      σ • (a / principalIdele K L β) =
        a / principalIdele K L β
    rw [smul_div']
    calc
      (σ • a) / (σ • principalIdele K L β) =
          ((σ • a) / a) *
            (a / (σ • principalIdele K L β)) := by
        exact (div_mul_div_cancel _ _ _).symm
      _ = ((σ • principalIdele K L β) /
            principalIdele K L β) *
          (a / (σ • principalIdele K L β)) := by
        rw [← hratio σ]
      _ = a / principalIdele K L β := by
        exact div_mul_div_cancel' _ _ _
  refine ⟨a', ?_, ha'fixed⟩
  apply (QuotientGroup.eq_iff_div_mem).2
  refine ⟨β⁻¹, ?_⟩
  change
    (principalIdele K L β)⁻¹ =
      (a / principalIdele K L β) / a
  simpa only [div_mul_eq_div_div] using
    (div_mul_cancel_right a
      (principalIdele K L β)).symm

omit [NumberField L] in
/-- Every Galois-fixed relative idele class comes from `C_K`. -/
theorem galoisFixed_le_classInclusion_range
    [IsGalois K L] :
    galoisFixedClassSubgroup K L ≤
      (classInclusion K L).range := by
  intro c hc
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk_surjective c
  have ha :
      ∀ σ : L ≃ₐ[K] L,
        σ •
            QuotientGroup.mk'
              (principalSubgroup K L) a =
          QuotientGroup.mk'
            (principalSubgroup K L) a :=
    hc
  obtain ⟨a', ha'class, ha'fixed⟩ :=
    exists_fixed_representative_of_fixed_class
      K L a ha
  have ha'mem :
      a' ∈ galoisFixedSubgroup K L :=
    ha'fixed
  rw [← inclusion_range_eq_galoisFixedSubgroup
    K L] at ha'mem
  obtain ⟨b, hb⟩ := ha'mem
  refine
    ⟨QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K) b, ?_⟩
  rw [classInclusion_mk, hb]
  exact ha'class

omit [NumberField L] in
/-- Galois descent for idele classes,
`C_L^{Gal(L/K)} = C_K`. -/
theorem classInclusion_range_eq_galoisFixedClassSubgroup
    [IsGalois K L] :
    (classInclusion K L).range =
      galoisFixedClassSubgroup K L :=
  le_antisymm
    (classInclusion_range_le_galoisFixed K L)
    (galoisFixed_le_classInclusion_range K L)

end RelativeIdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.SeparableClosureEmbedding
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Embeddings into a separable closure

This file provides the common realization of a separable extension inside the
chosen separable closure of its base field.
-/

noncomputable section

namespace AlgebraicNumberTheory

universe u v

/-- Conjugation by a field equivalence is continuous on automorphism
groups equipped with the Krull topology. -/
theorem continuous_algEquiv_autCongr
    {F E E' : Type*}
    [Field F] [Field E] [Field E']
    [Algebra F E] [Algebra F E']
    (e : E ≃ₐ[F] E') :
    Continuous (AlgEquiv.autCongr e) := by
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def]
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨M, hMfinite, hMs⟩ := hs
  let : FiniteDimensional F M := hMfinite
  let N : IntermediateField F E :=
    M.map e.symm.toAlgHom
  let : FiniteDimensional F N :=
    (M.equivMap e.symm.toAlgHom).toLinearEquiv.finiteDimensional
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨N, inferInstance, ?_⟩
  intro σ hσ
  apply hMs
  apply (IntermediateField.mem_fixingSubgroup_iff M
    (AlgEquiv.autCongr e σ)).2
  intro x hx
  have hxN : e.symm x ∈ N :=
    ⟨x, hx, rfl⟩
  have hfix :=
    (IntermediateField.mem_fixingSubgroup_iff N σ).1 hσ
      (e.symm x) hxN
  change e (σ (e.symm x)) = x
  rw [hfix, e.apply_symm_apply]

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
  [Algebra.IsSeparable K L]

/-- A chosen embedding of a separable extension into the separable closure of
its base field. -/
noncomputable def separableEmbeddingIntoSeparableClosure :
    L →ₐ[K] SeparableClosure K :=
  IsSepClosed.lift

variable (K : Type*) [Field K] [NumberField K]

/-- A chosen `ℚ`-embedding of a number field into mathlib's fixed
separable closure of `ℚ`. -/
noncomputable def numberFieldSeparableClosureEmbedding :
    K →ₐ[ℚ] SeparableClosure ℚ :=
  IsSepClosed.lift

/-- The actual copy of `K` cut out by the chosen embedding into
`SeparableClosure ℚ`. -/
def numberFieldInRationalSeparableClosure :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  (numberFieldSeparableClosureEmbedding K).fieldRange

noncomputable instance
    numberFieldInRationalSeparableClosure_finiteDimensional :
    FiniteDimensional ℚ
      (numberFieldInRationalSeparableClosure K) :=
  ((numberFieldSeparableClosureEmbedding K).equivFieldRange.toLinearEquiv).finiteDimensional

noncomputable instance
    numberFieldInRationalSeparableClosure_numberField :
    NumberField (numberFieldInRationalSeparableClosure K) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

end AlgebraicNumberTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.FiniteAbelianCompositum
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite abelian composita

This file gives a common realization, in a chosen separable closure, of the
compositum of two finite abelian Galois extensions.  It also records the
canonical factor embeddings and their elementary degree bounds.
-/

noncomputable section

namespace AlgebraicNumberTheory

open scoped IsMulCommutative

universe u v

/-- The chosen copy of a finite Galois extension in the separable closure. -/
def finiteGaloisFieldRange
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    IntermediateField K (SeparableClosure K) :=
  AlgHom.fieldRange
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

/-- The chosen embedding identifies the extension with its field range. -/
def finiteGaloisFieldRangeEquiv
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    L ≃ₐ[K] finiteGaloisFieldRange K L :=
  AlgEquiv.ofInjectiveField
    (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L)

/-- The chosen field-range model is finite-dimensional over the base. -/
instance finiteGaloisFieldRange_finiteDimensional
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    FiniteDimensional K (finiteGaloisFieldRange K L) :=
  (finiteGaloisFieldRangeEquiv K L).toLinearEquiv.finiteDimensional

/-- The chosen field-range model is Galois over the base. -/
instance finiteGaloisFieldRange_isGalois
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    IsGalois K (finiteGaloisFieldRange K L) :=
  IsGalois.of_algEquiv (finiteGaloisFieldRangeEquiv K L)

section AbelianCompositum

variable (K : Type u) [Field K]
variable {Omega : Type v} [Field Omega] [Algebra K Omega]

/-- The compositum, inside a common overfield, of two abelian Galois
intermediate fields is again abelian Galois over the base. -/
theorem isAbelianGalois_sup
    (A B : IntermediateField K Omega)
    [FiniteDimensional K A] [FiniteDimensional K B]
    [IsAbelianGalois K A] [IsAbelianGalois K B] :
    IsAbelianGalois K (A ⊔ B : IntermediateField K Omega) := by
  let M : IntermediateField K Omega := A ⊔ B
  let j : M →ₐ[K] Omega := M.val
  let A' : IntermediateField K M := A.comap j
  let B' : IntermediateField K M := B.comap j

  have hjrange : j.fieldRange = M :=
    IntermediateField.fieldRange_val M
  have hAmap : A'.map j = A := by
    apply IntermediateField.map_comap_eq_self
    rw [hjrange]
    exact le_sup_left
  have hBmap : B'.map j = B := by
    apply IntermediateField.map_comap_eq_self
    rw [hjrange]
    exact le_sup_right
  have hsup : A' ⊔ B' = ⊤ := by
    apply IntermediateField.map_injective j
    rw [IntermediateField.map_sup, hAmap, hBmap,
      ← AlgHom.fieldRange_eq_map, hjrange]

  let eA : A' →ₐ[K] A :=
    ((j.comp A'.val).codRestrict A.toSubalgebra fun x ↦ x.2)
  let eB : B' →ₐ[K] B :=
    ((j.comp B'.val).codRestrict B.toSubalgebra fun x ↦ x.2)
  let : IsAbelianGalois K A' := IsAbelianGalois.of_algHom eA
  let : IsAbelianGalois K B' := IsAbelianGalois.of_algHom eB
  let : IsGalois K M := inferInstance

  let rA : (M ≃ₐ[K] M) →* (A' ≃ₐ[K] A') :=
    AlgEquiv.restrictNormalHom A'
  let rB : (M ≃ₐ[K] M) →* (B' ≃ₐ[K] B') :=
    AlgEquiv.restrictNormalHom B'
  let r : (M ≃ₐ[K] M) →* (A' ≃ₐ[K] A') × (B' ≃ₐ[K] B') :=
    rA.prod rB
  have hr : Function.Injective r := by
    rw [injective_iff_map_eq_one]
    intro sigma hsigma
    have hAone : rA sigma = 1 := congrArg Prod.fst hsigma
    have hBone : rB sigma = 1 := congrArg Prod.snd hsigma
    have hmemA : sigma ∈ A'.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker]
      exact hAone
    have hmemB : sigma ∈ B'.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker]
      exact hBone
    have hmem : sigma ∈ (A' ⊔ B').fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨hmemA, hmemB⟩
    simpa [hsup] using hmem

  exact
    { is_comm.comm := fun sigma tau ↦ by
        apply hr
        rw [map_mul, map_mul]
        apply Prod.ext
        · change rA sigma * rA tau = rA tau * rA sigma
          exact mul_comm (rA sigma) (rA tau)
        · change rB sigma * rB tau = rB tau * rB sigma
          exact mul_comm (rB sigma) (rB tau) }

end AbelianCompositum

section ConcreteAbelianCompositum

variable (K L E : Type)
variable [Field K]
variable [Field L] [Field E] [Algebra K L] [Algebra K E]
variable [FiniteDimensional K L] [FiniteDimensional K E]
variable [IsAbelianGalois K L] [IsAbelianGalois K E]

/-- A concrete common realization of the compositum of two finite abelian
extensions in the chosen separable closure of the base. -/
def finiteAbelianCompositumField :
    IntermediateField K (SeparableClosure K) :=
  finiteGaloisFieldRange K L ⊔ finiteGaloisFieldRange K E

/-- The concrete compositum is finite-dimensional over the base. -/
instance finiteAbelianCompositumField_finiteDimensional :
    FiniteDimensional K (finiteAbelianCompositumField K L E) :=
  IntermediateField.finiteDimensional_sup
    (finiteGaloisFieldRange K L) (finiteGaloisFieldRange K E)

/-- The concrete compositum is abelian Galois over the base. -/
instance finiteAbelianCompositumField_isAbelianGalois :
    IsAbelianGalois K (finiteAbelianCompositumField K L E) := by
  let : IsAbelianGalois K (finiteGaloisFieldRange K L) :=
    IsAbelianGalois.of_algHom
      (finiteGaloisFieldRangeEquiv K L).symm.toAlgHom
  let : IsAbelianGalois K (finiteGaloisFieldRange K E) :=
    IsAbelianGalois.of_algHom
      (finiteGaloisFieldRangeEquiv K E).symm.toAlgHom
  exact isAbelianGalois_sup K
    (finiteGaloisFieldRange K L) (finiteGaloisFieldRange K E)

/-- The given left extension embeds into its concrete compositum. -/
def finiteAbelianCompositumEmbeddingLeft :
    L →ₐ[K] finiteAbelianCompositumField K L E :=
  (IntermediateField.inclusion le_sup_left).comp
    (finiteGaloisFieldRangeEquiv K L).toAlgHom

/-- The given right extension embeds into its concrete compositum. -/
def finiteAbelianCompositumEmbeddingRight :
    E →ₐ[K] finiteAbelianCompositumField K L E :=
  (IntermediateField.inclusion le_sup_right).comp
    (finiteGaloisFieldRangeEquiv K E).toAlgHom

/-- The images of the two canonical embeddings generate their concrete
compositum. -/
theorem finiteAbelianCompositum_embeddingRanges_sup_eq_top :
    (finiteAbelianCompositumEmbeddingLeft K L E).fieldRange ⊔
        (finiteAbelianCompositumEmbeddingRight K L E).fieldRange = ⊤ := by
  let A₀ : IntermediateField K (SeparableClosure K) :=
    finiteGaloisFieldRange K L
  let B₀ : IntermediateField K (SeparableClosure K) :=
    finiteGaloisFieldRange K E
  let M : IntermediateField K (SeparableClosure K) :=
    finiteAbelianCompositumField K L E
  let j : M →ₐ[K] SeparableClosure K := M.val
  have hjrange : j.fieldRange = M :=
    IntermediateField.fieldRange_val M
  have hjleft :
      j.comp (finiteAbelianCompositumEmbeddingLeft K L E) =
        A₀.val.comp (finiteGaloisFieldRangeEquiv K L).toAlgHom := by
    ext x
    rfl
  have hjright :
      j.comp (finiteAbelianCompositumEmbeddingRight K L E) =
        B₀.val.comp (finiteGaloisFieldRangeEquiv K E).toAlgHom := by
    ext x
    rfl
  have heqLeft :
      (finiteGaloisFieldRangeEquiv K L).toAlgHom.fieldRange =
        (⊤ : IntermediateField K A₀) :=
    AlgHom.fieldRange_eq_top.mpr
      (finiteGaloisFieldRangeEquiv K L).surjective
  have heqRight :
      (finiteGaloisFieldRangeEquiv K E).toAlgHom.fieldRange =
        (⊤ : IntermediateField K B₀) :=
    AlgHom.fieldRange_eq_top.mpr
      (finiteGaloisFieldRangeEquiv K E).surjective
  have hleft :
      (finiteAbelianCompositumEmbeddingLeft K L E).fieldRange.map j = A₀ := by
    calc
      (finiteAbelianCompositumEmbeddingLeft K L E).fieldRange.map j =
          (j.comp (finiteAbelianCompositumEmbeddingLeft K L E)).fieldRange :=
        AlgHom.map_fieldRange _ _
      _ = (A₀.val.comp
          (finiteGaloisFieldRangeEquiv K L).toAlgHom).fieldRange :=
        congrArg AlgHom.fieldRange hjleft
      _ = (finiteGaloisFieldRangeEquiv K L).toAlgHom.fieldRange.map A₀.val :=
        (AlgHom.map_fieldRange _ _).symm
      _ = (⊤ : IntermediateField K A₀).map A₀.val := by
        rw [heqLeft]
      _ = A₀.val.fieldRange :=
        (AlgHom.fieldRange_eq_map A₀.val).symm
      _ = A₀ := IntermediateField.fieldRange_val A₀
  have hright :
      (finiteAbelianCompositumEmbeddingRight K L E).fieldRange.map j = B₀ := by
    calc
      (finiteAbelianCompositumEmbeddingRight K L E).fieldRange.map j =
          (j.comp (finiteAbelianCompositumEmbeddingRight K L E)).fieldRange :=
        AlgHom.map_fieldRange _ _
      _ = (B₀.val.comp
          (finiteGaloisFieldRangeEquiv K E).toAlgHom).fieldRange :=
        congrArg AlgHom.fieldRange hjright
      _ = (finiteGaloisFieldRangeEquiv K E).toAlgHom.fieldRange.map B₀.val :=
        (AlgHom.map_fieldRange _ _).symm
      _ = (⊤ : IntermediateField K B₀).map B₀.val := by
        rw [heqRight]
      _ = B₀.val.fieldRange :=
        (AlgHom.fieldRange_eq_map B₀.val).symm
      _ = B₀ := IntermediateField.fieldRange_val B₀
  apply IntermediateField.map_injective j
  calc
    ((finiteAbelianCompositumEmbeddingLeft K L E).fieldRange ⊔
        (finiteAbelianCompositumEmbeddingRight K L E).fieldRange).map j =
        A₀ ⊔ B₀ := by
      rw [IntermediateField.map_sup, hleft, hright]
    _ = M := rfl
    _ = j.fieldRange := hjrange.symm
    _ = (⊤ : IntermediateField K M).map j :=
      AlgHom.fieldRange_eq_map j

/-- The degree of the left factor is bounded by the degree of the
compositum. -/
theorem finiteAbelianCompositum_finrank_left_le :
    Module.finrank K L ≤
      Module.finrank K (finiteAbelianCompositumField K L E) :=
  (finiteAbelianCompositumEmbeddingLeft K L E).toLinearMap
    |>.finrank_le_finrank_of_injective
      (finiteAbelianCompositumEmbeddingLeft K L E).injective

/-- The degree of the right factor is bounded by the degree of the
compositum. -/
theorem finiteAbelianCompositum_finrank_right_le :
    Module.finrank K E ≤
      Module.finrank K (finiteAbelianCompositumField K L E) :=
  (finiteAbelianCompositumEmbeddingRight K L E).toLinearMap
    |>.finrank_le_finrank_of_injective
      (finiteAbelianCompositumEmbeddingRight K L E).injective

end ConcreteAbelianCompositum

end AlgebraicNumberTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.CompositumEmbedding
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Embedding a finite Galois compositum into a common field

Two finite normal extensions embedded in a common field generate the same
compositum as their chosen realizations in the separable closure.  This
normality argument is the field-theoretic mechanism used to place the local
inertia-field compositum in one cyclotomic target.
-/

noncomputable section

namespace AlgebraicNumberTheory

open Polynomial

/-- Divisibility of cyclotomic orders gives an embedding of the smaller
concrete cyclotomic field into the larger one. -/
noncomputable def cyclotomicFieldEmbeddingOfDvd
    (K : Type*) [Field K] [CharZero K]
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) :
    CyclotomicField m K →ₐ[K] CyclotomicField n K := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : IsCyclotomicExtension {m} K (CyclotomicField m K) :=
    CyclotomicField.isCyclotomicExtension m K
  letI : IsSplittingField K (CyclotomicField m K)
      (Polynomial.cyclotomic m K) :=
    IsCyclotomicExtension.splitting_field_cyclotomic
      m K (CyclotomicField m K)
  let C := CyclotomicField n K
  letI hC : IsCyclotomicExtension {n} K C :=
    CyclotomicField.isCyclotomicExtension n K
  letI : IsCyclotomicExtension ({n} ∪ {m}) K C :=
    IsCyclotomicExtension.of_union_of_dvd K C
      ⟨n, Set.mem_singleton n, hn.ne', hmn⟩
  exact IsSplittingField.lift (CyclotomicField m K)
    (Polynomial.cyclotomic m K)
    (IsCyclotomicExtension.splits_cyclotomic K C
      (Set.mem_union_right {n} (Set.mem_singleton m)))

/-- Base extension and divisibility of cyclotomic orders together give an
embedding into the larger cyclotomic field over the enlarged base. -/
noncomputable def cyclotomicFieldEmbeddingOfBaseAndDvd
    (K K' : Type*) [Field K] [Field K'] [CharZero K] [CharZero K']
    [Algebra K K']
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) :
    CyclotomicField m K →ₐ[K] CyclotomicField n K' := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : IsCyclotomicExtension {m} K (CyclotomicField m K) :=
    CyclotomicField.isCyclotomicExtension m K
  letI : IsSplittingField K (CyclotomicField m K)
      (Polynomial.cyclotomic m K) :=
    IsCyclotomicExtension.splitting_field_cyclotomic
      m K (CyclotomicField m K)
  let C := CyclotomicField n K'
  letI : IsScalarTower K K' C := inferInstance
  letI hC : IsCyclotomicExtension {n} K' C :=
    CyclotomicField.isCyclotomicExtension n K'
  letI : IsCyclotomicExtension ({n} ∪ {m}) K' C :=
    IsCyclotomicExtension.of_union_of_dvd K' C
      ⟨n, Set.mem_singleton n, hn.ne', hmn⟩
  have hs' : ((Polynomial.cyclotomic m K').map
      (algebraMap K' C)).Splits :=
    IsCyclotomicExtension.splits_cyclotomic K' C
      (Set.mem_union_right {n} (Set.mem_singleton m))
  have hs : ((Polynomial.cyclotomic m K).map
      (algebraMap K C)).Splits := by
    simpa only [← Polynomial.map_cyclotomic m (algebraMap K K'),
      Polynomial.map_map, IsScalarTower.algebraMap_eq K K' C] using hs'
  exact IsSplittingField.lift (CyclotomicField m K)
    (Polynomial.cyclotomic m K) hs

variable (K L E T : Type)
variable [Field K] [Field L] [Field E] [Field T]
variable [Algebra K L] [Algebra K E] [Algebra K T]
variable [FiniteDimensional K L] [FiniteDimensional K E]
variable [IsAbelianGalois K L] [IsAbelianGalois K E]

/-- If two finite Galois extensions embed in one field, their concrete
compositum in the chosen separable closure embeds in that field as well. -/
noncomputable def finiteGaloisCompositumEmbeddingOfEmbeddings
    (i : L →ₐ[K] T) (j : E →ₐ[K] T) :
    finiteAbelianCompositumField K L E →ₐ[K] T := by
  let A : IntermediateField K T := i.fieldRange
  let B : IntermediateField K T := j.fieldRange
  let R : IntermediateField K T := A ⊔ B
  let eA : L ≃ₐ[K] A := AlgEquiv.ofInjectiveField i
  let eB : E ≃ₐ[K] B := AlgEquiv.ofInjectiveField j
  letI : FiniteDimensional K A := eA.toLinearEquiv.finiteDimensional
  letI : FiniteDimensional K B := eB.toLinearEquiv.finiteDimensional
  letI : IsGalois K A := IsGalois.of_algEquiv eA
  letI : IsGalois K B := IsGalois.of_algEquiv eB
  letI : FiniteDimensional K R :=
    IntermediateField.finiteDimensional_sup A B
  letI : IsGalois K R := inferInstance
  let r : R →ₐ[K] SeparableClosure K := IsSepClosed.lift

  let A₀ : IntermediateField K (SeparableClosure K) :=
    finiteGaloisFieldRange K L
  let B₀ : IntermediateField K (SeparableClosure K) :=
    finiteGaloisFieldRange K E
  let M₀ : IntermediateField K (SeparableClosure K) := A₀ ⊔ B₀
  let aR : A →ₐ[K] R := IntermediateField.inclusion le_sup_left
  let bR : B →ₐ[K] R := IntermediateField.inclusion le_sup_right
  let eA₀ : L ≃ₐ[K] A₀ := finiteGaloisFieldRangeEquiv K L
  let eB₀ : E ≃ₐ[K] B₀ := finiteGaloisFieldRangeEquiv K E
  let fA : A₀ →ₐ[K] SeparableClosure K :=
    r.comp (aR.comp (eA.toAlgHom.comp eA₀.symm.toAlgHom))
  let fB : B₀ →ₐ[K] SeparableClosure K :=
    r.comp (bR.comp (eB.toAlgHom.comp eB₀.symm.toAlgHom))

  have hA : A₀ ≤ r.fieldRange := by
    rw [← AlgHom.fieldRange_of_normal fA]
    rintro x ⟨y, rfl⟩
    exact ⟨aR (eA (eA₀.symm y)), rfl⟩
  have hB : B₀ ≤ r.fieldRange := by
    rw [← AlgHom.fieldRange_of_normal fB]
    rintro x ⟨y, rfl⟩
    exact ⟨bR (eB (eB₀.symm y)), rfl⟩
  have hM : M₀ ≤ r.fieldRange := sup_le hA hB

  let intoRange : M₀ →ₐ[K] r.fieldRange :=
    IntermediateField.inclusion hM
  let rangeEquiv : R ≃ₐ[K] r.fieldRange := AlgEquiv.ofInjectiveField r
  exact R.val.comp (rangeEquiv.symm.toAlgHom.comp intoRange)

/-- The common-target embedding can be chosen to agree with the prescribed
embedding of the left factor.  Normality first identifies the two copies of
the left field; the correcting automorphism then extends to the whole
Galois compositum. -/
theorem exists_finiteGaloisCompositumEmbeddingOfEmbeddings_left_eq
    (i : L →ₐ[K] T) (j : E →ₐ[K] T) :
    ∃ g : finiteAbelianCompositumField K L E →ₐ[K] T,
      ∀ x : L, g (finiteAbelianCompositumEmbeddingLeft K L E x) = i x := by
  let M := finiteAbelianCompositumField K L E
  let i₀ : L →ₐ[K] M := finiteAbelianCompositumEmbeddingLeft K L E
  let g₀ : M →ₐ[K] T :=
    finiteGaloisCompositumEmbeddingOfEmbeddings K L E T i j
  let f : L →ₐ[K] T := g₀.comp i₀
  let A : IntermediateField K T := f.fieldRange
  let B : IntermediateField K T := i.fieldRange
  let eF : L ≃ₐ[K] A := AlgEquiv.ofInjectiveField f
  let eI : L ≃ₐ[K] B := AlgEquiv.ofInjectiveField i
  let : FiniteDimensional K A := eF.toLinearEquiv.finiteDimensional
  let : IsGalois K A := IsGalois.of_algEquiv eF
  let gA : A →ₐ[K] T := i.comp eF.symm.toAlgHom
  have hgA_range : gA.fieldRange = B := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨eF.symm x, rfl⟩
    · rintro y ⟨x, rfl⟩
      refine ⟨eF x, ?_⟩
      exact congrArg i (eF.symm_apply_apply x)
  have hAB : A = B :=
    (AlgHom.fieldRange_of_normal gA).symm.trans hgA_range
  let eAB : A ≃ₐ[K] B := IntermediateField.equivOfEq hAB
  let χ : L ≃ₐ[K] L := eI.trans (eAB.symm.trans eF.symm)
  have hfχ (x : L) : f (χ x) = i x := by
    change f (eF.symm (eAB.symm (eI x))) = i x
    have h := congrArg Subtype.val
      (eF.apply_symm_apply (eAB.symm (eI x)))
    exact h

  let A₀ : IntermediateField K M := i₀.fieldRange
  let e₀ : L ≃ₐ[K] A₀ := AlgEquiv.ofInjectiveField i₀
  let : FiniteDimensional K A₀ := e₀.toLinearEquiv.finiteDimensional
  let : IsGalois K A₀ := IsGalois.of_algEquiv e₀
  let hA₀M : Algebra A₀ M := A₀.val.toRingHom.toAlgebra
  let : SMul A₀ M := hA₀M.toSMul
  let : Module A₀ M := hA₀M.toModule
  let : IsScalarTower K A₀ M :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change (((algebraMap K M x : M) : SeparableClosure K) :
          AlgebraicClosure K) =
        (((A₀.val (algebraMap K A₀ x) : M) : SeparableClosure K) :
          AlgebraicClosure K)
      exact congrArg (fun y : M ↦
        (((y : SeparableClosure K)) : AlgebraicClosure K))
          (A₀.val.commutes x).symm)
  let χA : A₀ ≃ₐ[K] A₀ := e₀.symm.trans (χ.trans e₀)
  let σ : M ≃ₐ[K] M := χA.liftNormal M
  have hσ (x : L) : σ (i₀ x) = i₀ (χ x) := by
    change σ (algebraMap A₀ M (e₀ x)) =
      algebraMap A₀ M (e₀ (χ x))
    rw [AlgEquiv.liftNormal_commutes]
    congr 1
    simp [χA]
  refine ⟨g₀.comp σ.toAlgHom, ?_⟩
  intro x
  change g₀ (σ (i₀ x)) = i x
  rw [hσ]
  exact hfχ x

end AlgebraicNumberTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalNorm
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Local components of the idele norm

The local algebra at a place of the base field is a finite product of the
completions above it. This file proves that the determinant norm on a finite
product is the product of the norms of its factors. The last theorem applies
this calculation to the canonical completion decomposition.
-/

open scoped BigOperators TensorProduct

noncomputable section


namespace RelativeIdeleGroup

open AlgebraicNumberTheory.Valuations
open ValuationTheory.Completion

universe u v

/-- At one place of the base field, under the
canonical isomorphism

`K_v ⊗[K] L ≃ ∏_{w ∣ v} L_w`,

the determinant norm of an arbitrary local component is the product of
the field norms of its components above `v`. -/
theorem localNorm_eq_prod
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (z : vK.Completion ⊗[K] L) :
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    _root_.Algebra.norm vK.Completion z =
      ∏ w : AbsoluteValueExtension vK L,
        _root_.Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK z w) := by
  classical
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Free vK.Completion w.1.Completion :=
    fun w ↦ Module.Free.of_divisionRing
      vK.Completion w.1.Completion
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w ↦ completionModuleFinite vK hvK w
  let e :=
    completionTensorDecomposition_left
      (K := K) (L := L) vK hvK
  calc
    _root_.Algebra.norm vK.Completion z =
        _root_.Algebra.norm vK.Completion (e z) :=
      (_root_.Algebra.norm_eq_of_algEquiv e z).symm
    _ = ∏ w : AbsoluteValueExtension vK L,
        _root_.Algebra.norm vK.Completion (e z w) :=
      algebra_norm_pi_apply
        (R := vK.Completion)
        (fun w : AbsoluteValueExtension vK L ↦
          w.1.Completion) (e z)

/-- The unit-valued version of `localNorm_eq_prod`, which is the formula
used for local components of ideles. -/
theorem localNorm_units_eq_prod
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (z : (vK.Completion ⊗[K] L)ˣ) :
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    ((Units.map (_root_.Algebra.norm vK.Completion) z :
        vK.Completionˣ) : vK.Completion) =
      ∏ w : AbsoluteValueExtension vK L,
        _root_.Algebra.norm vK.Completion
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK (z : _) w) := by
  exact localNorm_eq_prod vK hvK (z : vK.Completion ⊗[K] L)

end RelativeIdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.Coordinates
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Coordinate assembly for relative adeles

The chosen finite `K`-basis of `L` identifies
`𝔸_K ⊗[K] L` with a finite family of base adeles.  The support file
constructs and controls the forward coefficients; this file supplies the
inverse assembly map.  It is the global reconstruction half needed when
local tensor components have first been chosen place by place.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section


universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- A relative adele is linearly equivalent to its finite family of
base-adele coefficients in the chosen extension basis. -/
noncomputable def relativeAdeleCoefficientLinearEquiv :
    RelativeAdeleRing K L ≃ₗ[
      NumberField.AdeleRing (𝓞 K) K]
      (RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K) :=
  (relativeAdeleBasis (K := K) (L := L)).equivFun

omit [NumberField L] in
@[simp]
theorem relativeAdeleCoefficientLinearEquiv_apply
    (z : RelativeAdeleRing K L)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    relativeAdeleCoefficientLinearEquiv
        (K := K) (L := L) z i =
      relativeAdeleCoefficient
        (K := K) (L := L) z i :=
  rfl

/-- Assemble a finite family of base adeles into a relative adele. -/
noncomputable def relativeAdeleOfCoefficients
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K) :
    RelativeAdeleRing K L :=
  (relativeAdeleCoefficientLinearEquiv
    (K := K) (L := L)).symm a

omit [NumberField L] in
@[simp]
theorem relativeAdeleCoefficient_ofCoefficients
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    relativeAdeleCoefficient
        (K := K) (L := L)
        (relativeAdeleOfCoefficients
          (K := K) (L := L) a) i =
      a i := by
  change
    relativeAdeleCoefficientLinearEquiv
        (K := K) (L := L)
        ((relativeAdeleCoefficientLinearEquiv
          (K := K) (L := L)).symm a) i =
      a i
  rw [LinearEquiv.apply_symm_apply]

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfCoefficients_coefficients
    (z : RelativeAdeleRing K L) :
    relativeAdeleOfCoefficients
        (K := K) (L := L)
        (relativeAdeleCoefficient
          (K := K) (L := L) z) =
      z := by
  change
    (relativeAdeleCoefficientLinearEquiv
      (K := K) (L := L)).symm
        (relativeAdeleCoefficientLinearEquiv
          (K := K) (L := L) z) = z
  exact
    (relativeAdeleCoefficientLinearEquiv
      (K := K) (L := L)).symm_apply_apply z

omit [NumberField L] in
/-- Finite-place evaluation of an assembled relative adele is the
corresponding tensor sum of its coefficient components. -/
theorem relativeAdeleOfCoefficients_finiteComponent
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfCoefficients
          (K := K) (L := L) a) =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (a i).2 w ⊗ₜ[K]
          relativeExtensionBasis
            (K := K) (L := L) i := by
  rw [relativeAdeleFiniteComponent_eq_sum_tmul_coefficients]
  apply Finset.sum_congr rfl
  intro i _
  rw [relativeAdeleCoefficient_ofCoefficients]

omit [NumberField L] in
/-- Infinite-place evaluation of an assembled relative adele is the
corresponding tensor sum of its coefficient components. -/
theorem relativeAdeleOfCoefficients_infiniteComponent
    (a :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (w : InfinitePlace K) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfCoefficients
          (K := K) (L := L) a) =
      ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (a i).1 w ⊗ₜ[K]
          relativeExtensionBasis
            (K := K) (L := L) i := by
  rw [relativeAdeleInfiniteComponent_eq_sum_tmul_coefficients]
  apply Finset.sum_congr rfl
  intro i _
  rw [relativeAdeleCoefficient_ofCoefficients]

/-- Assemble mutually inverse coordinate families into an actual relative
idele.  The inverse equation is checked after global coordinate assembly,
so no invertibility is hidden in the definition. -/
noncomputable def relativeIdeleOfCoefficientFamilies
    (a b :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (hab :
      relativeAdeleOfCoefficients
          (K := K) (L := L) a *
        relativeAdeleOfCoefficients
          (K := K) (L := L) b = 1) :
    RelativeIdeleGroup K L :=
  Units.mkOfMulEqOne
    (relativeAdeleOfCoefficients
      (K := K) (L := L) a)
    (relativeAdeleOfCoefficients
      (K := K) (L := L) b)
    hab

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfCoefficientFamilies_coe
    (a b :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        NumberField.AdeleRing (𝓞 K) K)
    (hab :
      relativeAdeleOfCoefficients
          (K := K) (L := L) a *
        relativeAdeleOfCoefficients
          (K := K) (L := L) b = 1) :
    ((relativeIdeleOfCoefficientFamilies
        (K := K) (L := L) a b hab :
      RelativeIdeleGroup K L) :
        RelativeAdeleRing K L) =
      relativeAdeleOfCoefficients
        (K := K) (L := L) a :=
  Units.val_mkOfMulEqOne hab

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.LocalComponents
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Joint local components of relative adeles and ideles

The archimedean and finite tensor components jointly determine an element
of `𝔸_K ⊗[K] L`.  This file records the corresponding injective
homomorphism on relative ideles.  Surjectivity onto the restricted local
product is handled separately, once integral compatibility with the local
tensor decomposition has been established.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section


universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

omit [NumberField L] in
/-- A local tensor component has the expected chosen-basis
coordinates at a finite place. -/
@[simp]
theorem relativeAdeleFiniteComponent_basis_repr
    (z : RelativeAdeleRing K L)
    (w : HeightOneSpectrum (𝓞 K))
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    (Algebra.TensorProduct.basis
        (w.adicCompletion K)
        (relativeExtensionBasis
          (K := K) (L := L))).repr
        (relativeAdeleFiniteComponent
          (K := K) (L := L) w z) i =
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).2 w := by
  classical
  rw [relativeAdeleFiniteComponent_eq_sum_tmul_coefficients]
  simp [relativeExtensionBasis, Finsupp.single_apply]

omit [NumberField L] in
/-- A local tensor component has the expected chosen-basis
coordinates at an infinite place. -/
@[simp]
theorem relativeAdeleInfiniteComponent_basis_repr
    (z : RelativeAdeleRing K L)
    (w : InfinitePlace K)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    (Algebra.TensorProduct.basis
        w.Completion
        (relativeExtensionBasis
          (K := K) (L := L))).repr
        (relativeAdeleInfiniteComponent
          (K := K) (L := L) w z) i =
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).1 w := by
  classical
  rw [relativeAdeleInfiniteComponent_eq_sum_tmul_coefficients]
  simp [relativeExtensionBasis, Finsupp.single_apply]

omit [NumberField L] in
/-- Equality of every archimedean and finite tensor component implies
equality of relative adeles. -/
theorem relativeAdele_ext_of_components
    {x y : RelativeAdeleRing K L}
    (hinfinite :
      ∀ w : InfinitePlace K,
        relativeAdeleInfiniteComponent
            (K := K) (L := L) w x =
          relativeAdeleInfiniteComponent
            (K := K) (L := L) w y)
    (hfinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        relativeAdeleFiniteComponent
            (K := K) (L := L) w x =
          relativeAdeleFiniteComponent
            (K := K) (L := L) w y) :
    x = y := by
  apply
    (relativeAdeleCoefficientLinearEquiv
      (K := K) (L := L)).injective
  funext i
  apply Prod.ext
  · funext w
    have h :=
      congrArg
        (fun z =>
          (Algebra.TensorProduct.basis
            w.Completion
            (relativeExtensionBasis
              (K := K) (L := L))).repr z i)
        (hinfinite w)
    change (relativeAdeleCoefficient (K := K) (L := L) x i).1 w =
      (relativeAdeleCoefficient (K := K) (L := L) y i).1 w
    simpa using h
  · apply DFunLike.coe_injective
    funext w
    have h :=
      congrArg
        (fun z =>
          (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr z i)
        (hfinite w)
    change (relativeAdeleCoefficient (K := K) (L := L) x i).2 w =
      (relativeAdeleCoefficient (K := K) (L := L) y i).2 w
    simpa using h

/-- The unrestricted family of every archimedean and finite local
tensor unit group. -/
abbrev RelativeLocalTensorFamily :=
  (∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ) ×
    (∀ w : HeightOneSpectrum (𝓞 K),
      (w.adicCompletion K ⊗[K] L)ˣ)

/-- All local tensor components of a relative idele. -/
def relativeIdeleLocalComponents :
    RelativeIdeleGroup K L →*
      RelativeLocalTensorFamily (K := K) (L := L) where
  toFun z :=
    ⟨fun w =>
        RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w z,
      fun w =>
        RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z⟩
  map_one' := by
    apply Prod.ext
    · funext w
      exact map_one
        (RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w)
    · funext w
      exact map_one
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w)
  map_mul' x y := by
    apply Prod.ext
    · funext w
      exact map_mul
        (RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w) x y
    · funext w
      exact map_mul
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w) x y

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeIdeleLocalComponents_infinite
    (z : RelativeIdeleGroup K L)
    (w : InfinitePlace K) :
    (relativeIdeleLocalComponents
      (K := K) (L := L) z).1 w =
      RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w z :=
  rfl

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem relativeIdeleLocalComponents_finite
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K)) :
    (relativeIdeleLocalComponents
      (K := K) (L := L) z).2 w =
      RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z :=
  rfl

omit [NumberField L] in
/-- The complete local-component map is injective. -/
theorem relativeIdeleLocalComponents_injective :
    Function.Injective
      (relativeIdeleLocalComponents
        (K := K) (L := L)) := by
  intro x y hxy
  apply Units.ext
  apply relativeAdele_ext_of_components
  · intro w
    have h := congrArg (fun z => z.1 w) hxy
    exact congrArg Units.val h
  · intro w
    have h := congrArg (fun z => z.2 w) hxy
    exact congrArg Units.val h

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.RestrictedProduct
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The restricted local product of a relative adele algebra

Using the chosen finite `K`-basis of `L`, a family of local tensor
components comes from `𝔸_K ⊗[K] L` precisely when each basis coefficient
is integral at almost every finite place.  Applying the same condition to
a family of local units and to its pointwise inverse gives an exact
restricted-product model of the relative idele group.

This construction is independent of the later identification of the
chosen-basis lattice with the product of local integer rings.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section


universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- A family of local tensor elements whose chosen-basis coefficients
are integral at almost every finite place. -/
structure RelativeLocalAdeleData where
  /-- The family of archimedean local tensor components. -/
  infinite :
    ∀ w : InfinitePlace K,
      w.Completion ⊗[K] L
  /-- The family of finite local tensor components. -/
  finite :
    ∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L
  /-- Every chosen-basis coefficient of the finite family is integral
  at all but finitely many places. -/
  eventually_integral :
    ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (finite w) i ∈
          w.adicCompletionIntegers K

omit [NumberField L] in
@[ext]
theorem RelativeLocalAdeleData.ext
    {a b : RelativeLocalAdeleData (K := K) (L := L)}
    (hinfinite : a.infinite = b.infinite)
    (hfinite : a.finite = b.finite) :
    a = b := by
  cases a
  cases b
  simp_all

/-- The `i`-th base-adele coefficient assembled from local tensor
coordinates. -/
noncomputable def relativeLocalAdeleCoefficient
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    NumberField.AdeleRing (𝓞 K) K :=
  ⟨fun w =>
      (Algebra.TensorProduct.basis
          w.Completion
          (relativeExtensionBasis
            (K := K) (L := L))).repr
          (a.infinite w) i,
    ⟨fun w =>
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (a.finite w) i,
      a.eventually_integral i⟩⟩

omit [NumberField L] in
@[simp]
theorem relativeLocalAdeleCoefficient_infinite
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (i : RelativeAdeleBasisIndex (K := K) (L := L))
    (w : InfinitePlace K) :
    (relativeLocalAdeleCoefficient
      (K := K) (L := L) a i).1 w =
      (Algebra.TensorProduct.basis
          w.Completion
          (relativeExtensionBasis
            (K := K) (L := L))).repr
          (a.infinite w) i :=
  rfl

omit [NumberField L] in
@[simp]
theorem relativeLocalAdeleCoefficient_finite
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (i : RelativeAdeleBasisIndex (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    (relativeLocalAdeleCoefficient
      (K := K) (L := L) a i).2 w =
      (Algebra.TensorProduct.basis
          (w.adicCompletion K)
          (relativeExtensionBasis
            (K := K) (L := L))).repr
          (a.finite w) i :=
  rfl

/-- Assemble a restricted family of local tensor elements into a
relative adele. -/
noncomputable def relativeAdeleOfLocalData
    (a : RelativeLocalAdeleData (K := K) (L := L)) :
    RelativeAdeleRing K L :=
  relativeAdeleOfCoefficients
    (K := K) (L := L)
    (relativeLocalAdeleCoefficient
      (K := K) (L := L) a)

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfLocalData_infiniteComponent
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a) =
      a.infinite w := by
  apply
    (Algebra.TensorProduct.basis
      w.Completion
      (relativeExtensionBasis
        (K := K) (L := L))).repr.injective
  apply Finsupp.ext
  intro i
  rw [relativeAdeleInfiniteComponent_basis_repr]
  have h :=
    relativeAdeleCoefficient_ofCoefficients
      (K := K) (L := L)
      (relativeLocalAdeleCoefficient
        (K := K) (L := L) a) i
  exact congrArg
    (fun q : NumberField.AdeleRing (𝓞 K) K =>
      q.1 w) h

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfLocalData_finiteComponent
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a) =
      a.finite w := by
  apply
    (Algebra.TensorProduct.basis
      (w.adicCompletion K)
      (relativeExtensionBasis
        (K := K) (L := L))).repr.injective
  apply Finsupp.ext
  intro i
  rw [relativeAdeleFiniteComponent_basis_repr]
  have h :=
    relativeAdeleCoefficient_ofCoefficients
      (K := K) (L := L)
      (relativeLocalAdeleCoefficient
        (K := K) (L := L) a) i
  exact congrArg
    (fun q : NumberField.AdeleRing (𝓞 K) K =>
      q.2.1 w) h

/-- Extract every local tensor component of a relative adele, together
with the restrictedness supplied by its base-adele coefficients. -/
noncomputable def relativeAdeleToLocalData
    (z : RelativeAdeleRing K L) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite w :=
    relativeAdeleInfiniteComponent
      (K := K) (L := L) w z
  finite w :=
    relativeAdeleFiniteComponent
      (K := K) (L := L) w z
  eventually_integral i := by
    filter_upwards [
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).2.2] with w hw
    rw [relativeAdeleFiniteComponent_basis_repr]
    change
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).2.1 w ∈
          w.adicCompletionIntegers K at hw ⊢
    exact hw

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfLocalData_toLocalData
    (z : RelativeAdeleRing K L) :
    relativeAdeleOfLocalData
        (K := K) (L := L)
        (relativeAdeleToLocalData
          (K := K) (L := L) z) =
      z := by
  apply relativeAdele_ext_of_components
  · intro w
    rw [relativeAdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
    rfl
  · intro w
    rw [relativeAdeleOfLocalData_finiteComponent
      (K := K) (L := L)]
    rfl

omit [NumberField L] in
@[simp]
theorem relativeAdeleToLocalData_ofLocalData
    (a : RelativeLocalAdeleData (K := K) (L := L)) :
    relativeAdeleToLocalData
        (K := K) (L := L)
        (relativeAdeleOfLocalData
          (K := K) (L := L) a) =
      a := by
  apply RelativeLocalAdeleData.ext
  · funext w
    change
      relativeAdeleInfiniteComponent
          (K := K) (L := L) w
          (relativeAdeleOfLocalData
            (K := K) (L := L) a) =
        a.infinite w
    rw [relativeAdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
  · funext w
    change
      relativeAdeleFiniteComponent
          (K := K) (L := L) w
          (relativeAdeleOfLocalData
            (K := K) (L := L) a) =
        a.finite w
    rw [relativeAdeleOfLocalData_finiteComponent
      (K := K) (L := L)]

/-- Coordinatewise restricted local tensor families are exactly
relative adeles. -/
noncomputable def relativeAdeleEquivLocalData :
    RelativeAdeleRing K L ≃
      RelativeLocalAdeleData (K := K) (L := L) where
  toFun :=
    relativeAdeleToLocalData (K := K) (L := L)
  invFun :=
    relativeAdeleOfLocalData (K := K) (L := L)
  left_inv :=
    relativeAdeleOfLocalData_toLocalData
      (K := K) (L := L)
  right_inv :=
    relativeAdeleToLocalData_ofLocalData
      (K := K) (L := L)

/-- A restricted family of local tensor units.  Restrictedness is
required both for the family and for its pointwise inverse. -/
structure RelativeLocalIdeleData where
  /-- The family of archimedean local tensor units. -/
  infinite :
    ∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ
  /-- The family of finite local tensor units. -/
  finite :
    ∀ w : HeightOneSpectrum (𝓞 K),
      (w.adicCompletion K ⊗[K] L)ˣ
  /-- Every chosen-basis coefficient of the finite family is integral
  at all but finitely many places. -/
  eventually_integral :
    ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (finite w : w.adicCompletion K ⊗[K] L) i ∈
          w.adicCompletionIntegers K
  /-- Every chosen-basis coefficient of the pointwise inverse finite
  family is integral at all but finitely many places. -/
  eventually_inverse_integral :
    ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (↑((finite w)⁻¹) :
              w.adicCompletion K ⊗[K] L) i ∈
          w.adicCompletionIntegers K

omit [NumberField L] in
@[ext]
theorem RelativeLocalIdeleData.ext
    {a b : RelativeLocalIdeleData (K := K) (L := L)}
    (hinfinite : a.infinite = b.infinite)
    (hfinite : a.finite = b.finite) :
    a = b := by
  cases a
  cases b
  simp_all

/-- Forget local invertibility while retaining the value family. -/
noncomputable def RelativeLocalIdeleData.value
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite w := a.infinite w
  finite w := a.finite w
  eventually_integral := a.eventually_integral

/-- The pointwise inverse family as restricted local adele data. -/
noncomputable def RelativeLocalIdeleData.inverse
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite w :=
    (↑((a.infinite w)⁻¹) :
      w.Completion ⊗[K] L)
  finite w :=
    (↑((a.finite w)⁻¹) :
      w.adicCompletion K ⊗[K] L)
  eventually_integral := a.eventually_inverse_integral

/-- Extract the complete restricted local-unit family of a relative
idele. -/
noncomputable def relativeIdeleToLocalData
    (z : RelativeIdeleGroup K L) :
    RelativeLocalIdeleData (K := K) (L := L) where
  infinite w :=
    RelativeIdeleGroup.infiniteComponent
      (K := K) (L := L) w z
  finite w :=
    RelativeIdeleGroup.finiteComponent
      (K := K) (L := L) w z
  eventually_integral i := by
    filter_upwards [
      (relativeAdeleCoefficient
        (K := K) (L := L)
      (z : RelativeAdeleRing K L) i).2.2] with w hw
    rw [RelativeIdeleGroup.finiteComponent_coe,
      relativeAdeleFiniteComponent_basis_repr]
    change
      (relativeAdeleCoefficient
        (K := K) (L := L)
        (z : RelativeAdeleRing K L) i).2.1 w ∈
          w.adicCompletionIntegers K at hw ⊢
    exact hw
  eventually_inverse_integral i := by
    filter_upwards [
      (relativeAdeleCoefficient
        (K := K) (L := L)
      ((z⁻¹ : RelativeIdeleGroup K L) :
          RelativeAdeleRing K L) i).2.2] with w hw
    rw [← map_inv
      (RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w) z,
      RelativeIdeleGroup.finiteComponent_coe,
      relativeAdeleFiniteComponent_basis_repr]
    change
      (relativeAdeleCoefficient
        (K := K) (L := L)
        ((z⁻¹ : RelativeIdeleGroup K L) :
          RelativeAdeleRing K L) i).2.1 w ∈
          w.adicCompletionIntegers K at hw ⊢
    exact hw

/-- Assemble a restricted local-unit family into a relative idele. -/
noncomputable def relativeIdeleOfLocalData
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeIdeleGroup K L := by
  let x :=
    relativeAdeleOfLocalData
      (K := K) (L := L) a.value
  let y :=
    relativeAdeleOfLocalData
      (K := K) (L := L) a.inverse
  have hxy : x * y = 1 := by
    apply relativeAdele_ext_of_components
    · intro w
      rw [map_mul,
        relativeAdeleOfLocalData_infiniteComponent,
        relativeAdeleOfLocalData_infiniteComponent,
        map_one]
      change
        (((a.infinite w) * (a.infinite w)⁻¹ :
          (w.Completion ⊗[K] L)ˣ) :
            w.Completion ⊗[K] L) = 1
      simp
    · intro w
      rw [map_mul,
        relativeAdeleOfLocalData_finiteComponent,
        relativeAdeleOfLocalData_finiteComponent,
        map_one]
      change
        (((a.finite w) * (a.finite w)⁻¹ :
          (w.adicCompletion K ⊗[K] L)ˣ) :
            w.adicCompletion K ⊗[K] L) = 1
      simp
  exact Units.mkOfMulEqOne x y hxy

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfLocalData_infiniteComponent
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      a.infinite w := by
  apply Units.ext
  change
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a.value) =
      (a.infinite w :
        w.Completion ⊗[K] L)
  rw [relativeAdeleOfLocalData_infiniteComponent]
  change
    (↑(a.infinite w) :
      w.Completion ⊗[K] L) =
      (↑(a.infinite w) :
        w.Completion ⊗[K] L)
  rfl

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfLocalData_finiteComponent
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      a.finite w := by
  apply Units.ext
  change
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a.value) =
      (a.finite w :
        w.adicCompletion K ⊗[K] L)
  rw [relativeAdeleOfLocalData_finiteComponent]
  change
    (↑(a.finite w) :
      w.adicCompletion K ⊗[K] L) =
      (↑(a.finite w) :
        w.adicCompletion K ⊗[K] L)
  rfl

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfLocalData_toLocalData
    (z : RelativeIdeleGroup K L) :
    relativeIdeleOfLocalData
        (K := K) (L := L)
        (relativeIdeleToLocalData
          (K := K) (L := L) z) =
      z := by
  apply relativeIdeleLocalComponents_injective
  apply Prod.ext
  · funext w
    change
      RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L)
            (relativeIdeleToLocalData
              (K := K) (L := L) z)) =
        RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w z
    rw [relativeIdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
    rfl
  · funext w
    change
      RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L)
            (relativeIdeleToLocalData
              (K := K) (L := L) z)) =
        RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z
    rw [relativeIdeleOfLocalData_finiteComponent
      (K := K) (L := L)]
    rfl

omit [NumberField L] in
@[simp]
theorem relativeIdeleToLocalData_ofLocalData
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    relativeIdeleToLocalData
        (K := K) (L := L)
        (relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      a := by
  apply RelativeLocalIdeleData.ext
  · funext w
    change
      RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L) a) =
        a.infinite w
    rw [relativeIdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
  · funext w
    change
      RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L) a) =
        a.finite w
    rw [relativeIdeleOfLocalData_finiteComponent
      (K := K) (L := L)]

/-- The relative idele group is exactly the coordinate-restricted
product of all local tensor unit groups. -/
noncomputable def relativeIdeleEquivLocalData :
    RelativeIdeleGroup K L ≃
      RelativeLocalIdeleData (K := K) (L := L) where
  toFun :=
    relativeIdeleToLocalData (K := K) (L := L)
  invFun :=
    relativeIdeleOfLocalData (K := K) (L := L)
  left_inv :=
    relativeIdeleOfLocalData_toLocalData
      (K := K) (L := L)
  right_inv :=
    relativeIdeleToLocalData_ofLocalData
      (K := K) (L := L)

/-- The group structure on the restricted local product, transported
through its proved equivalence with the relative idele group. -/
noncomputable instance relativeLocalIdeleDataGroup :
    Group
      (RelativeLocalIdeleData
        (K := K) (L := L)) :=
  (relativeIdeleEquivLocalData
    (K := K) (L := L)).symm.group

/-- The restricted local-product equivalence as a multiplicative
equivalence. -/
noncomputable def relativeIdeleMulEquivLocalData :
    RelativeIdeleGroup K L ≃*
      RelativeLocalIdeleData (K := K) (L := L) :=
  ((relativeIdeleEquivLocalData
    (K := K) (L := L)).symm.mulEquiv).symm

omit [NumberField L] in
@[simp]
theorem relativeIdeleMulEquivLocalData_apply
    (z : RelativeIdeleGroup K L) :
    relativeIdeleMulEquivLocalData
        (K := K) (L := L) z =
      relativeIdeleToLocalData
        (K := K) (L := L) z :=
  rfl

omit [NumberField L] in
@[simp]
theorem RelativeLocalIdeleData.infinite_mul
    (a b : RelativeLocalIdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    (a * b).infinite w =
      a.infinite w * b.infinite w := by
  change
    (relativeIdeleToLocalData
      (K := K) (L := L)
      (relativeIdeleOfLocalData
          (K := K) (L := L) a *
        relativeIdeleOfLocalData
          (K := K) (L := L) b)).infinite w =
      a.infinite w * b.infinite w
  change
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
            (K := K) (L := L) a *
          relativeIdeleOfLocalData
            (K := K) (L := L) b) =
      a.infinite w * b.infinite w
  rw [map_mul,
    relativeIdeleOfLocalData_infiniteComponent,
    relativeIdeleOfLocalData_infiniteComponent]

omit [NumberField L] in
@[simp]
theorem RelativeLocalIdeleData.finite_mul
    (a b : RelativeLocalIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    (a * b).finite w =
      a.finite w * b.finite w := by
  change
    (relativeIdeleToLocalData
      (K := K) (L := L)
      (relativeIdeleOfLocalData
          (K := K) (L := L) a *
        relativeIdeleOfLocalData
          (K := K) (L := L) b)).finite w =
      a.finite w * b.finite w
  change
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
            (K := K) (L := L) a *
          relativeIdeleOfLocalData
            (K := K) (L := L) b) =
      a.finite w * b.finite w
  rw [map_mul,
    relativeIdeleOfLocalData_finiteComponent,
    relativeIdeleOfLocalData_finiteComponent]

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.RestrictedAction
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Galois action on the restricted local product

The Galois action on `𝔸_K ⊗[K] L` commutes with evaluation at every
place.  Consequently the exact restricted-product equivalence for
relative ideles is equivariant, and the transported action is the
coordinatewise tensor-conjugation action.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section


universe u v w

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The natural action on relative ideles, upgraded to an action by
group automorphisms for the restricted-product comparison. -/
@[reducible]
noncomputable def relativeIdeleRestrictedMulDistribMulAction :
    MulDistribMulAction
      (L ≃ₐ[K] L) (RelativeIdeleGroup K L) where
  __ := RelativeIdeleGroup.relativeIdeleMulAction K L
  smul_one σ :=
    map_one
      (RelativeIdeleGroup.conjugationIdele K L σ)
  smul_mul σ a b :=
    map_mul
      (RelativeIdeleGroup.conjugationIdele K L σ) a b

section ScalarTensor

variable
    {A : Type w} [CommRing A] [Algebra K A]

/-- Conjugation on the second factor of an arbitrary scalar extension
`A ⊗[K] L`. -/
noncomputable def scalarTensorConjugation
    (σ : L ≃ₐ[K] L) :
    A ⊗[K] L ≃ₐ[A] A ⊗[K] L := by
  let f : A ⊗[K] L →ₐ[A] A ⊗[K] L :=
    Algebra.TensorProduct.map
      (AlgHom.id A A) σ.toAlgHom
  let g : A ⊗[K] L →ₐ[A] A ⊗[K] L :=
    Algebra.TensorProduct.map
      (AlgHom.id A A) σ.symm.toAlgHom
  exact AlgEquiv.ofAlgHom f g
    (by ext x; simp [f, g])
    (by ext x; simp [f, g])

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
@[simp]
theorem scalarTensorConjugation_tmul
    (σ : L ≃ₐ[K] L) (a : A) (x : L) :
    scalarTensorConjugation
        (K := K) (L := L) (A := A) σ
        (a ⊗ₜ[K] x) =
      a ⊗ₜ[K] σ x :=
  rfl

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
theorem scalarTensorConjugation_one
    (z : A ⊗[K] L) :
    scalarTensorConjugation
        (K := K) (L := L) (A := A)
        (1 : L ≃ₐ[K] L) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp [hx, hy]

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
theorem scalarTensorConjugation_mul
    (σ τ : L ≃ₐ[K] L)
    (z : A ⊗[K] L) :
    scalarTensorConjugation
        (K := K) (L := L) (A := A) (σ * τ) z =
      scalarTensorConjugation
        (K := K) (L := L) (A := A) σ
        (scalarTensorConjugation
          (K := K) (L := L) (A := A) τ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp [hx, hy]

/-- The action by tensor conjugation on local tensor units. -/
@[reducible]
noncomputable def scalarTensorUnitsAction :
    MulDistribMulAction
      (L ≃ₐ[K] L) (A ⊗[K] L)ˣ where
  smul σ z :=
    Units.mapEquiv
      (scalarTensorConjugation
        (K := K) (L := L) (A := A) σ).toMulEquiv z
  one_smul z := by
    apply Units.ext
    exact scalarTensorConjugation_one
      (K := K) (L := L) (A := A)
      (z : A ⊗[K] L)
  mul_smul σ τ z := by
    apply Units.ext
    exact scalarTensorConjugation_mul
      (K := K) (L := L) (A := A)
      σ τ (z : A ⊗[K] L)
  smul_one σ := by
    apply Units.ext
    exact
      (scalarTensorConjugation
        (K := K) (L := L) (A := A) σ).map_one
  smul_mul σ x y := by
    apply Units.ext
    exact
      (scalarTensorConjugation
        (K := K) (L := L) (A := A) σ).map_mul
        (x : A ⊗[K] L) (y : A ⊗[K] L)

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
@[simp]
theorem scalarTensorUnitsAction_coe
    (σ : L ≃ₐ[K] L)
    (z : (A ⊗[K] L)ˣ) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := A)
    ((σ • z : (A ⊗[K] L)ˣ) :
        A ⊗[K] L) =
      scalarTensorConjugation
        (K := K) (L := L) (A := A) σ
        (z : A ⊗[K] L) :=
  rfl

end ScalarTensor

omit [NumberField L] [FiniteDimensional K L] in
/-- Infinite-place evaluation commutes with Galois conjugation. -/
theorem relativeAdeleInfiniteComponent_conjugation
    (w : InfinitePlace K)
    (σ : L ≃ₐ[K] L)
    (z : RelativeAdeleRing K L) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (RelativeIdeleGroup.conjugation K L σ z) =
      scalarTensorConjugation
        (K := K) (L := L)
        (A := w.Completion) σ
        (relativeAdeleInfiniteComponent
          (K := K) (L := L) w z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp [hx, hy]

omit [NumberField L] [FiniteDimensional K L] in
/-- Finite-place evaluation commutes with Galois conjugation. -/
theorem relativeAdeleFiniteComponent_conjugation
    (w : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z : RelativeAdeleRing K L) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (RelativeIdeleGroup.conjugation K L σ z) =
      scalarTensorConjugation
        (K := K) (L := L)
        (A := w.adicCompletion K) σ
        (relativeAdeleFiniteComponent
          (K := K) (L := L) w z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp [hx, hy]

omit [NumberField L] [FiniteDimensional K L] in
/-- The infinite local unit component map is equivariant. -/
theorem RelativeIdeleGroup.infiniteComponent_smul
    (w : InfinitePlace K)
    (σ : L ≃ₐ[K] L)
    (z : RelativeIdeleGroup K L) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := w.Completion)
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w (σ • z) =
      σ • RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w z := by
  let _ := scalarTensorUnitsAction
    (K := K) (L := L) (A := w.Completion)
  apply Units.ext
  exact relativeAdeleInfiniteComponent_conjugation
    (K := K) (L := L) w σ
      (z : RelativeAdeleRing K L)

omit [NumberField L] [FiniteDimensional K L] in
/-- The finite local unit component map is equivariant. -/
theorem RelativeIdeleGroup.finiteComponent_smul
    (w : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z : RelativeIdeleGroup K L) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L)
      (A := w.adicCompletion K)
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w (σ • z) =
      σ • RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z := by
  let _ := scalarTensorUnitsAction
    (K := K) (L := L)
    (A := w.adicCompletion K)
  apply Units.ext
  exact relativeAdeleFiniteComponent_conjugation
    (K := K) (L := L) w σ
      (z : RelativeAdeleRing K L)

/-- The Galois action on the restricted local product transported
through the exact relative-idele equivalence. -/
@[reducible]
noncomputable def relativeLocalIdeleDataMulDistribMulAction :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (RelativeLocalIdeleData
        (K := K) (L := L)) := by
  letI : MulDistribMulAction
      (L ≃ₐ[K] L) (RelativeIdeleGroup K L) :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let e :=
    relativeIdeleMulEquivLocalData
      (K := K) (L := L)
  exact
    { smul := fun σ a => e (σ • e.symm a)
      one_smul := by
        intro a
        change e (1 • e.symm a) = a
        rw [one_smul, e.apply_symm_apply]
      mul_smul := by
        intro σ τ a
        change
          e ((σ * τ) • e.symm a) =
            e (σ • e.symm (e (τ • e.symm a)))
        rw [e.symm_apply_apply, mul_smul]
      smul_one := by
        intro σ
        change e (σ • e.symm 1) = 1
        rw [e.symm.map_one, smul_one, e.map_one]
      smul_mul := by
        intro σ a b
        change
          e (σ • e.symm (a * b)) =
            e (σ • e.symm a) *
              e (σ • e.symm b)
        rw [e.symm.map_mul,
          MulDistribMulAction.smul_mul, e.map_mul] }

omit [NumberField L] in
/-- Equivariance of the exact restricted-product equivalence. -/
theorem relativeIdeleMulEquivLocalData_smul
    (σ : L ≃ₐ[K] L)
    (z : RelativeIdeleGroup K L) :
    letI :=
      relativeIdeleRestrictedMulDistribMulAction
        (K := K) (L := L)
    letI :=
      relativeLocalIdeleDataMulDistribMulAction
        (K := K) (L := L)
    relativeIdeleMulEquivLocalData
        (K := K) (L := L) (σ • z) =
      σ • relativeIdeleMulEquivLocalData
        (K := K) (L := L) z := by
  let _ :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let _ :=
    relativeLocalIdeleDataMulDistribMulAction
      (K := K) (L := L)
  change
    relativeIdeleMulEquivLocalData
        (K := K) (L := L) (σ • z) =
      relativeIdeleMulEquivLocalData
        (K := K) (L := L)
        (σ •
          (relativeIdeleMulEquivLocalData
            (K := K) (L := L)).symm
            (relativeIdeleMulEquivLocalData
              (K := K) (L := L) z))
  rw [(relativeIdeleMulEquivLocalData
    (K := K) (L := L)).symm_apply_apply]

omit [NumberField L] in
/-- The transported action is coordinatewise tensor conjugation at
infinite places. -/
theorem RelativeLocalIdeleData.infinite_smul
    (σ : L ≃ₐ[K] L)
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    letI :=
      relativeIdeleRestrictedMulDistribMulAction
        (K := K) (L := L)
    letI :=
      relativeLocalIdeleDataMulDistribMulAction
        (K := K) (L := L)
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := w.Completion)
    (σ • a).infinite w =
      σ • a.infinite w := by
  let _ :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let _ :=
    relativeLocalIdeleDataMulDistribMulAction
      (K := K) (L := L)
  let _ := scalarTensorUnitsAction
    (K := K) (L := L) (A := w.Completion)
  change
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (σ • relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      σ • a.infinite w
  rw [RelativeIdeleGroup.infiniteComponent_smul,
    relativeIdeleOfLocalData_infiniteComponent]

omit [NumberField L] in
/-- The transported action is coordinatewise tensor conjugation at
finite places. -/
theorem RelativeLocalIdeleData.finite_smul
    (σ : L ≃ₐ[K] L)
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    letI :=
      relativeIdeleRestrictedMulDistribMulAction
        (K := K) (L := L)
    letI :=
      relativeLocalIdeleDataMulDistribMulAction
        (K := K) (L := L)
    letI := scalarTensorUnitsAction
      (K := K) (L := L)
      (A := w.adicCompletion K)
    (σ • a).finite w =
      σ • a.finite w := by
  let _ :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let _ :=
    relativeLocalIdeleDataMulDistribMulAction
      (K := K) (L := L)
  let _ := scalarTensorUnitsAction
    (K := K) (L := L)
    (A := w.adicCompletion K)
  change
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (σ • relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      σ • a.finite w
  rw [RelativeIdeleGroup.finiteComponent_smul,
    relativeIdeleOfLocalData_finiteComponent]

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NormalClosure
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# A finite normal closure of a number-field extension

This file places the normal-closure construction used throughout the
global theory below the adelic and splitting developments that consume
it.  The closure is formed inside mathlib's fixed algebraic closure, and
the original field is embedded by the canonical chosen lift.
-/

noncomputable section

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The normal closure of `L / K`, constructed inside a fixed
algebraic closure of `K`. -/
abbrev finiteNormalClosure :=
  IntermediateField.normalClosure K L (AlgebraicClosure K)

noncomputable instance finiteNormalClosure_numberField :
    NumberField (finiteNormalClosure K L) :=
  NumberField.of_module_finite K (finiteNormalClosure K L)

noncomputable instance finiteNormalClosure_isGalois :
    IsGalois K (finiteNormalClosure K L) := by
  let f : L →ₐ[K] AlgebraicClosure K :=
    IsAlgClosed.lift
  let : Algebra L (AlgebraicClosure K) :=
    f.toRingHom.toAlgebra
  let : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq'
      f.comp_algebraMap.symm
  infer_instance

/-- A fixed embedding of `L` into its normal closure. -/
noncomputable def finiteNormalClosureEmbedding :
    L →ₐ[K] finiteNormalClosure K L :=
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  f.codRestrict
    (IntermediateField.normalClosure K L
      (AlgebraicClosure K)).toSubalgebra
    (fun x =>
      f.fieldRange_le_normalClosure
        (show f x ∈ f.fieldRange from ⟨x, rfl⟩))

/-- The distinguished copy of `L` in its finite normal closure. -/
noncomputable def finiteNormalClosureOriginalField :
    IntermediateField K (finiteNormalClosure K L) :=
  (finiteNormalClosureEmbedding K L).fieldRange

/-- The original extension is canonically equivalent to its
distinguished copy in the finite normal closure. -/
noncomputable def finiteNormalClosureOriginalFieldEquiv :
    L ≃ₐ[K] finiteNormalClosureOriginalField K L :=
  (finiteNormalClosureEmbedding K L).equivFieldRange

omit [NumberField K] [NumberField L] in
/-- Normal closure is invariant under replacing its source by an
isomorphic field. -/
theorem normalClosure_eq_top_of_source_algEquiv
    {M E : Type*}
    [Field M] [Algebra K M]
    [Field E] [Algebra K E]
    (e : L ≃ₐ[K] E)
    (hclosure :
      IntermediateField.normalClosure K L M = ⊤) :
    IntermediateField.normalClosure K E M = ⊤ := by
  apply top_unique
  rw [← hclosure]
  apply
    (normalClosure_le_iff
      (K := L)).2
  intro f
  let g : E →ₐ[K] M :=
    f.comp e.symm.toAlgHom
  have hRange :
      f.fieldRange = g.fieldRange := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by simp [g]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e.symm y, by simp [g]⟩
  rw [hRange]
  exact g.fieldRange_le_normalClosure

/-- The distinguished copy of `L` generates its finite normal closure
under its `K`-conjugates. -/
theorem finiteNormalClosureOriginalField_normalClosure_eq_top :
    IntermediateField.normalClosure K
        (finiteNormalClosureOriginalField K L)
        (finiteNormalClosure K L) =
      ⊤ := by
  let : Nonempty (L →ₐ[K] AlgebraicClosure K) :=
    ⟨IsAlgClosed.lift⟩
  have hAbstract :
      IntermediateField.normalClosure K L
          (finiteNormalClosure K L) =
        ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff.mp
      (show IsNormalClosure K L
          (finiteNormalClosure K L) from inferInstance)).2
  exact
    normalClosure_eq_top_of_source_algEquiv
      (K := K) (L := L)
      (finiteNormalClosureOriginalFieldEquiv K L)
      hAbstract

/-- The degree of the original extension is bounded by the degree of
its finite normal closure. -/
theorem finrank_le_finiteNormalClosure :
    Module.finrank K L ≤
      Module.finrank K (finiteNormalClosure K L) := by
  exact
    (finiteNormalClosureEmbedding K L).toLinearMap
      |>.finrank_le_finrank_of_injective
        (finiteNormalClosureEmbedding K L).injective

/-- A degree-one finite field extension is the base field as an
algebra. -/
noncomputable def algEquivBaseOfFinrankEqOne
    (hdegree : Module.finrank K L = 1) :
    L ≃ₐ[K] K :=
  (AlgEquiv.ofBijective
    (Algebra.ofId K L)
    ((Algebra.finrank_eq_one_iff_bijective_algebraMap).mp
      hdegree)).symm

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.EmbeddingNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norms through an ambient Galois extension

This file proves the embedded-subextension determinant-norm formula.
If `L/K` is embedded in a finite Galois extension `M/K`, extending the
determinant norm of an element of `A ⊗[K] L` to `A ⊗[K] M` gives the
product over all `K`-embeddings `L → M`.
-/

open scoped BigOperators TensorProduct
open NumberField

noncomputable section

namespace RelativeIdeleGroup

universe u v w z

section EmbeddingsIntoGaloisExtension

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M]

/-- Extend a `K`-embedding `L → M` to the algebraic closure of `M`. -/
def embeddingToAlgebraicClosure :
    (L →ₐ[K] M) →
      (L →ₐ[K] AlgebraicClosure M) :=
  fun f =>
    (IsScalarTower.toAlgHom K M
      (AlgebraicClosure M)).comp f

omit [Algebra L M] [IsScalarTower K L M] in
theorem embeddingToAlgebraicClosure_injective :
    Function.Injective
      (embeddingToAlgebraicClosure
        (K := K) (L := L) (M := M)) := by
  intro f g h
  ext x
  exact
    (algebraMap M (AlgebraicClosure M)).injective
      (DFunLike.congr_fun h x)

theorem embeddingToAlgebraicClosure_surjective
    [FiniteDimensional K M] [Normal K M] :
    Function.Surjective
      (embeddingToAlgebraicClosure
        (K := K) (L := L) (M := M)) := by
  intro f
  let C := AlgebraicClosure M
  let e : C →ₐ[K] C := f.liftNormal C
  let r : M →ₐ[K] M := e.restrictNormal M
  let j : L →ₐ[K] M :=
    IsScalarTower.toAlgHom K L M
  refine ⟨r.comp j, ?_⟩
  ext x
  change algebraMap M C
      (r (algebraMap L M x)) = f x
  rw [AlgHom.restrictNormal_commutes]
  change e (algebraMap L C x) = f x
  exact f.liftNormal_commutes C x

/-- Embeddings of a subextension into a finite normal overfield are the
same as embeddings into an algebraic closure. -/
noncomputable def embeddingToAlgebraicClosureEquiv
    [FiniteDimensional K M] [Normal K M] :
    (L →ₐ[K] M) ≃
      (L →ₐ[K] AlgebraicClosure M) :=
  Equiv.ofBijective embeddingToAlgebraicClosure
    ⟨embeddingToAlgebraicClosure_injective,
      embeddingToAlgebraicClosure_surjective⟩

/-- The subgroup of `Gal(M/K)` fixing the embedded copy of `L`. -/
def fixingSubextension :
    Subgroup (M ≃ₐ[K] M) :=
  (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup

/-- Restriction of an automorphism of `M/K` to the embedded copy of `L`. -/
def restrictToSubextension
    (σ : M ≃ₐ[K] M) : L →ₐ[K] M :=
  σ.toAlgHom.comp
    (IsScalarTower.toAlgHom K L M)

/-- Extend an embedding `L →ₐ[K] M` to an automorphism of the normal
extension `M/K`. -/
noncomputable def liftSubextensionEmbedding
    [Normal K M] (f : L →ₐ[K] M) :
    M ≃ₐ[K] M :=
  AlgEquiv.ofBijective (f.liftNormal M)
    (AlgHom.normal_bijective K M M _)

theorem restrict_liftSubextensionEmbedding
    [Normal K M] (f : L →ₐ[K] M) :
    restrictToSubextension
        (liftSubextensionEmbedding f) = f := by
  ext x
  exact f.liftNormal_commutes M x

/-- The canonical map from right cosets of the fixing subgroup to
embeddings of the subextension. -/
noncomputable def cosetToEmbedding
    [Normal K M] :
    (M ≃ₐ[K] M) ⧸
        fixingSubextension (K := K) (L := L) (M := M) →
      (L →ₐ[K] M) :=
  fun q ↦
    Quotient.liftOn' q restrictToSubextension (by
      intro σ τ hστ
      rw [QuotientGroup.leftRel_apply] at hστ
      ext x
      have hfix :=
        (IntermediateField.mem_fixingSubgroup_iff
          (IsScalarTower.toAlgHom K L M).fieldRange
          (σ⁻¹ * τ)).1 hστ
          (algebraMap L M x)
          (by exact ⟨x, rfl⟩)
      change σ (algebraMap L M x) =
        τ (algebraMap L M x)
      have ht : τ = σ * (σ⁻¹ * τ) := by
        group
      rw [ht, AlgEquiv.mul_apply, hfix])

/-- Right cosets `Gal(M/K)/Gal(M/L)` are canonically the `K`-embeddings
`L → M`. This is the index set in the coset form of the Galois product norm formula. -/
noncomputable def cosetEquivEmbedding
    [Normal K M] :
    (M ≃ₐ[K] M) ⧸
        fixingSubextension (K := K) (L := L) (M := M) ≃
      (L →ₐ[K] M) where
  toFun := cosetToEmbedding
  invFun f :=
    (liftSubextensionEmbedding f :
      (M ≃ₐ[K] M) ⧸
        fixingSubextension
          (K := K) (L := L) (M := M))
  right_inv f :=
    restrict_liftSubextensionEmbedding f
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro σ
    apply QuotientGroup.eq.mpr
    change
      (liftSubextensionEmbedding
          (restrictToSubextension σ))⁻¹ * σ ∈
        (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff
      (IsScalarTower.toAlgHom K L M).fieldRange]
    intro y hy
    rcases hy with ⟨x, rfl⟩
    change
      ((liftSubextensionEmbedding
          (restrictToSubextension σ))⁻¹ * σ)
          (algebraMap L M x) =
        algebraMap L M x
    rw [AlgEquiv.mul_apply]
    have hres :=
      DFunLike.congr_fun
        (restrict_liftSubextensionEmbedding
          (restrictToSubextension σ)) x
    change
      liftSubextensionEmbedding
          (restrictToSubextension σ)
          (algebraMap L M x) =
        σ (algebraMap L M x) at hres
    rw [← hres]
    exact
      (liftSubextensionEmbedding
        (restrictToSubextension σ)).symm_apply_apply
          (algebraMap L M x)

/-- The field norm of a subextension, computed in an ambient finite
Galois extension, is the product over all embeddings into that extension. -/
theorem norm_eq_prod_embeddings_in_galoisExtension
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] (x : L) :
    algebraMap K M (Algebra.norm K x) =
      ∏ f : L →ₐ[K] M, f x := by
  let : Algebra.IsSeparable K L :=
    Algebra.isSeparable_tower_bot_of_isSeparable K L M
  apply
    (algebraMap M
      (AlgebraicClosure M)).injective
  rw [map_prod]
  calc
    algebraMap M (AlgebraicClosure M)
        (algebraMap K M (Algebra.norm K x)) =
      algebraMap K (AlgebraicClosure M)
        (Algebra.norm K x) := by
          rw [IsScalarTower.algebraMap_apply
            K M (AlgebraicClosure M)]
    _ = ∏ f : L →ₐ[K] AlgebraicClosure M, f x :=
      Algebra.norm_eq_prod_embeddings K
        (AlgebraicClosure M) x
    _ = ∏ f : L →ₐ[K] M,
        algebraMap M (AlgebraicClosure M) (f x) := by
      exact ((embeddingToAlgebraicClosureEquiv
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ f x)).symm

end EmbeddingsIntoGaloisExtension

section UniversalPolynomial

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M]

local instance :
    Fintype
      ((M ≃ₐ[K] M) ⧸
        fixingSubextension
          (K := K) (L := L) (M := M)) :=
  Fintype.ofFinite _

/-- The linear polynomial representing a chosen `K`-embedding `L → M`. -/
def embeddingPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (f : L →ₐ[K] M) :
    MvPolynomial ι M :=
  ∑ i, MvPolynomial.X i *
    MvPolynomial.C (f (b i))

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] in
@[simp]
theorem eval_embeddingPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (f : L →ₐ[K] M)
    (x : L) :
    MvPolynomial.eval
        (fun i ↦ algebraMap K M (b.repr x i))
        (embeddingPolynomial b f) =
      f x := by
  rw [embeddingPolynomial, map_sum]
  simp only [map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  calc
    ∑ i, algebraMap K M (b.repr x i) *
        f (b i) =
      ∑ i, f ((b.repr x i) • b i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Algebra.smul_def]
    _ = f (∑ i, (b.repr x i) • b i) := by
      rw [map_sum]
    _ = f x := by rw [b.sum_repr]

/-- The universal product over all embeddings `L →ₐ[K] M`. -/
def embeddingProductPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) :
    MvPolynomial ι M :=
  ∏ f : L →ₐ[K] M, embeddingPolynomial b f

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K M] [IsGalois K M] in
@[simp]
theorem eval_embeddingProductPolynomial
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (x : L) :
    MvPolynomial.eval
        (fun i ↦ algebraMap K M (b.repr x i))
        (embeddingProductPolynomial
          (M := M) b) =
      ∏ f : L →ₐ[K] M, f x := by
  simp [embeddingProductPolynomial]

/-- The determinant-norm polynomial becomes the product of all embeddings
after extending coefficients to the ambient Galois field. -/
theorem map_normPolynomial_eq_embeddingProductPolynomial
    [Infinite K]
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) :
    MvPolynomial.map (algebraMap K M)
        (normPolynomial b) =
      embeddingProductPolynomial (M := M) b := by
  apply MvPolynomial.funext_set
    (fun _ : ι ↦ Set.range (algebraMap K M))
  · intro i
    exact Set.infinite_range_of_injective
      (algebraMap K M).injective
  · intro c hc
    choose d hd using fun i ↦
      hc i (Set.mem_univ i)
    let x : L :=
      b.repr.symm (Finsupp.equivFunOnFinite.symm d)
    have hcoords :
        c = fun i ↦
          algebraMap K M (b.repr x i) := by
      funext i
      calc
        c i = algebraMap K M (d i) :=
          (hd i).symm
        _ = algebraMap K M (b.repr x i) := by
          simp [x]
    rw [hcoords, eval_embeddingProductPolynomial]
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ (algebraMap K M)
        ((algebraMap K M) ∘
          fun i ↦ b.repr x i)
        (normPolynomial b) =
      _
    rw [← MvPolynomial.eval₂_comp]
    rw [eval_normPolynomial]
    exact
      norm_eq_prod_embeddings_in_galoisExtension x

/-- Scalar extension of an embedding `L → M` on tensor algebras. -/
def scalarEmbedding
    (A : Type*) [CommRing A] [Algebra K A]
    (f : L →ₐ[K] M) :
    A ⊗[K] L →ₐ[A] A ⊗[K] M :=
  Algebra.TensorProduct.map
    (AlgHom.id A A) f

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] in
@[simp]
theorem scalarEmbedding_tmul
    (A : Type*) [CommRing A] [Algebra K A]
    (f : L →ₐ[K] M) (a : A) (x : L) :
    scalarEmbedding A f (a ⊗ₜ[K] x) =
      a ⊗ₜ[K] f x :=
  rfl

omit [Algebra L M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M] in
/-- Evaluation of an embedding polynomial after arbitrary scalar extension
is the corresponding tensor-algebra embedding. -/
theorem eval₂_embeddingPolynomial_baseChange
    (A : Type*) [CommRing A] [Algebra K A]
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (f : L →ₐ[K] M)
    (x : A ⊗[K] L) :
    MvPolynomial.eval₂
        ((Algebra.TensorProduct.includeRight
          (R := K) (A := A) (B := M)).toRingHom)
        (fun i ↦
          (Algebra.TensorProduct.includeLeft
            (R := K) (S := K) (A := A) (B := M))
            ((Algebra.TensorProduct.basis A b).repr x i))
        (embeddingPolynomial b f) =
      scalarEmbedding A f x := by
  simp only [embeddingPolynomial,
    MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_C]
  calc
    ∑ i,
        (Algebra.TensorProduct.includeLeft
          (R := K) (S := K) (A := A) (B := M))
          ((Algebra.TensorProduct.basis A b).repr x i) *
        (Algebra.TensorProduct.includeRight
          (R := K) (A := A) (B := M))
          (f (b i)) =
      ∑ i, scalarEmbedding A f
        (((Algebra.TensorProduct.basis A b).repr x i) •
          Algebra.TensorProduct.basis A b i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Algebra.TensorProduct.basis_apply,
          Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.smul_def]
    _ = scalarEmbedding A f
        (∑ i,
          ((Algebra.TensorProduct.basis A b).repr x i) •
            Algebra.TensorProduct.basis A b i) := by
      rw [map_sum]
    _ = scalarEmbedding A f x := by
      rw [(Algebra.TensorProduct.basis A b).sum_repr]

/-- Full scalar-extension norm formula for a subextension of a
finite Galois extension. -/
theorem includeLeft_norm_eq_prod_scalarEmbeddings
    [Infinite K]
    (A : Type*) [CommRing A] [Algebra K A]
    [Nontrivial A] (x : A ⊗[K] L) :
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M))
        (Algebra.norm A x) =
      ∏ f : L →ₐ[K] M,
        scalarEmbedding A f x := by
  classical
  let b := Module.Free.chooseBasis K L
  let c : Module.Free.ChooseBasisIndex K L → A :=
    fun i ↦
      (Algebra.TensorProduct.basis A b).repr x i
  let iL : A →+* A ⊗[K] M :=
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M)).toRingHom
  let iR : M →+* A ⊗[K] M :=
    (Algebra.TensorProduct.includeRight
      (R := K) (A := A) (B := M)).toRingHom
  have hmaps :
      iL.comp (algebraMap K A) =
        iR.comp (algebraMap K M) := by
    ext t
    simp [iL, iR]
  have hleft :
      MvPolynomial.eval₂ iR
          (fun i ↦ iL (c i))
          (MvPolynomial.map (algebraMap K M)
            (normPolynomial b)) =
        iL (Algebra.norm A x) := by
    rw [MvPolynomial.eval₂_map]
    rw [← hmaps]
    rw [← MvPolynomial.hom_eval₂]
    rw [eval₂_normPolynomial_baseChange]
  have hright :
      MvPolynomial.eval₂ iR
          (fun i ↦ iL (c i))
          (embeddingProductPolynomial
            (M := M) b) =
        ∏ f : L →ₐ[K] M,
          scalarEmbedding A f x := by
    rw [embeddingProductPolynomial,
      MvPolynomial.eval₂_prod]
    apply Finset.prod_congr rfl
    intro f hf
    exact
      eval₂_embeddingPolynomial_baseChange
        A b f x
  change iL (Algebra.norm A x) =
    ∏ f : L →ₐ[K] M,
      scalarEmbedding A f x
  rw [← hright, ← hleft,
    map_normPolynomial_eq_embeddingProductPolynomial b]

/-- Coset form of the scalar-extension formula.  The product is indexed
by `Gal(M/K) / Gal(M/L)`. -/
theorem includeLeft_norm_eq_prod_galoisCosets
    [Infinite K]
    (A : Type*) [CommRing A] [Algebra K A]
    [Nontrivial A] (x : A ⊗[K] L) :
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M))
        (Algebra.norm A x) =
      ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        scalarEmbedding A
          (cosetEquivEmbedding q) x := by
  calc
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := A) (B := M))
        (Algebra.norm A x) =
      ∏ f : L →ₐ[K] M,
        scalarEmbedding A f x :=
      includeLeft_norm_eq_prod_scalarEmbeddings
        (K := K) (L := L) (M := M) A x
    _ = ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        scalarEmbedding A
          (cosetEquivEmbedding q) x := by
      exact
        ((cosetEquivEmbedding
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ scalarEmbedding A f x)).symm

end UniversalPolynomial

section RelativeAdeles

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [Field L] [Field M]
    [NumberField K]
    [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsGalois K M]

local instance :
    Fintype
      ((M ≃ₐ[K] M) ⧸
        fixingSubextension
          (K := K) (L := L) (M := M)) :=
  Fintype.ofFinite _

/-- A field embedding inside an ambient Galois extension, extended to
relative adèles. -/
def adeleEmbedding (f : L →ₐ[K] M) :
    RelativeAdeleRing K L →ₐ[
      NumberField.AdeleRing (𝓞 K) K]
      RelativeAdeleRing K M :=
  scalarEmbedding
    (NumberField.AdeleRing (𝓞 K) K) f

/-- The induced homomorphism on relative idèles. -/
def ideleEmbedding (f : L →ₐ[K] M) :
    RelativeIdeleGroup K L →*
      RelativeIdeleGroup K M :=
  Units.map (adeleEmbedding f).toMonoidHom

/-- The embedded-subextension adèle form of the Galois product norm formula. -/
theorem adeleInclusion_norm_eq_prod_embeddings
    (x : RelativeAdeleRing K L) :
    adeleInclusion K M
        (Algebra.norm
          (NumberField.AdeleRing (𝓞 K) K) x) =
      ∏ f : L →ₐ[K] M,
        adeleEmbedding f x := by
  exact
    includeLeft_norm_eq_prod_scalarEmbeddings
      (K := K) (L := L) (M := M)
      (NumberField.AdeleRing (𝓞 K) K) x

/-- The embedded-subextension idèle form of the Galois product norm formula. -/
theorem inclusion_norm_eq_prod_embeddings
    (a : RelativeIdeleGroup K L) :
    inclusion K M (norm K L a) =
      ∏ f : L →ₐ[K] M,
        ideleEmbedding f a := by
  apply Units.ext
  simp only [inclusion, norm, MonoidHom.comp_apply,
    Units.coe_map, Units.coe_prod, ideleEmbedding,
    adeleEmbedding]
  exact
    adeleInclusion_norm_eq_prod_embeddings
      (K := K) (L := L) (M := M)
      (a : RelativeAdeleRing K L)

/-- The literal coset form for arbitrary relative idèles:

`i_{M/K}(N_{L/K}(a)) = ∏_{σ ∈ Gal(M/K)/Gal(M/L)} σ(a)`.
-/
theorem inclusion_norm_eq_prod_galoisCosets
    (a : RelativeIdeleGroup K L) :
    inclusion K M (norm K L a) =
      ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        ideleEmbedding
          (cosetEquivEmbedding q) a := by
  calc
    inclusion K M (norm K L a) =
      ∏ f : L →ₐ[K] M,
        ideleEmbedding f a :=
      inclusion_norm_eq_prod_embeddings
        (K := K) (L := L) (M := M) a
    _ = ∏ q :
          (M ≃ₐ[K] M) ⧸
            fixingSubextension
              (K := K) (L := L) (M := M),
        ideleEmbedding
          (cosetEquivEmbedding q) a := by
      exact
        ((cosetEquivEmbedding
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ ideleEmbedding f a)).symm

end RelativeAdeles

end RelativeIdeleGroup

end

end
