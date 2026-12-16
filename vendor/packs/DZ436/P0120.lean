-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0112
public import DZ436.P0001
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.FieldTheory.Galois.Profinite
public import DZ436.P0116
public import DZ436.P0061
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import DZ436.P0062
public import DZ436.P0074

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitCore
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The rational absolute idele-class direct limit

Finite Galois relative idele class groups over `ℚ`, their scalar-extension
maps, and the induced absolute Galois representation.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open CyclicCohomology

universe u

/-- The rational algebra structure on the chosen separable closure is
the one induced by its realization inside the algebraic closure. -/
@[reducible]
noncomputable instance rationalSeparableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) :=
    AlgebraicClosure.instAlgebra ℚ
  IntermediateField.algebra' (R' := ℚ)
    (separableClosure ℚ (AlgebraicClosure ℚ))

/-- A rational intermediate field uses its actual inclusion into the
chosen separable closure as its algebra structure. -/
@[reducible]
noncomputable instance rationalIntermediateFieldAlgebra
    (E : IntermediateField ℚ (SeparableClosure ℚ)) :
    Algebra ℚ E :=
  IntermediateField.algebra' (R' := ℚ) E

/-- Every finite-dimensional rational intermediate field is a number
field. -/
noncomputable instance rationalIntermediateFieldNumberField
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E] :
    NumberField E :=
  NumberField.of_module_finite ℚ E

/-- A finite quotient of nested closed rational absolute Galois
subgroups carries its canonical finite type. -/
noncomputable instance rationalClosedSubgroupQuotientFintype
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    Fintype (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
  Fintype.ofFinite _

/-- Extending the diagonal rational idele class through two nested
intermediate fields is the diagonal class at the larger field. -/
theorem rationalRelativeIdeleClassEmbedding_classInclusion
    {E F : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField E] [NumberField F]
    (h : E ≤ F)
    (c : IdeleClassGroup ℚ) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h)
        (RelativeIdeleGroup.classInclusion ℚ E c) =
      RelativeIdeleGroup.classInclusion ℚ F c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  rfl

/-- The action of the rational absolute Galois group on one finite
relative idele class group, obtained by restricting automorphisms. -/
@[reducible]
noncomputable def rationalAbsoluteGaloisIdeleClassAction
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    MulDistribMulAction
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ E) := by
  letI :
      MulDistribMulAction (E ≃ₐ[ℚ] E)
        (RelativeIdeleGroup.ClassGroup ℚ E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction ℚ E
  exact
    MulDistribMulAction.compHom
      (RelativeIdeleGroup.ClassGroup ℚ E)
      (AlgEquiv.restrictNormalHom E)

/-- The rational absolute Galois action on every finite-Galois
relative idele class group. -/
noncomputable instance rationalFiniteGaloisIdeleClassMulDistribMulAction
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    MulDistribMulAction
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ E) :=
  rationalAbsoluteGaloisIdeleClassAction E

 instance
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    Monoid (RelativeIdeleGroup.ClassGroup ℚ E) :=
  inferInstance

 noncomputable instance :
    ∀ E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ),
      MulDistribMulAction
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
        (RelativeIdeleGroup.ClassGroup ℚ E) :=
  fun E => rationalAbsoluteGaloisIdeleClassAction E

 noncomputable instance :
    ∀ E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ),
      SMul
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
        (RelativeIdeleGroup.ClassGroup ℚ E) :=
  fun E => (rationalAbsoluteGaloisIdeleClassAction E).toSMul

@[simp]
theorem rationalAbsoluteGaloisIdeleClass_smul_mk
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (a : RelativeIdeleGroup ℚ E) :
    σ • QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup ℚ E) a =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup ℚ E)
        ((AlgEquiv.restrictNormalHom E σ) • a) :=
  rfl

/-- Relative-adele scalar extension intertwines conjugation with the
restriction of an absolute Galois automorphism. -/
theorem rationalRelativeAdeleEmbedding_conjugation_of_restrict
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ (F : IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (z : RelativeAdeleRing ℚ E) :
    RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion h)
        (RelativeIdeleGroup.conjugation ℚ E τ z) =
      RelativeIdeleGroup.conjugation ℚ F
        (AlgEquiv.restrictNormalHom F σ)
        (RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion h) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.conjugation_tmul,
        RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      congr 1
      apply Subtype.ext
      calc
        ((IntermediateField.inclusion h (τ x) : F) :
            SeparableClosure ℚ) =
            ((τ x : E) : SeparableClosure ℚ) := rfl
        _ = σ (x : SeparableClosure ℚ) := hστ x
        _ = σ ((IntermediateField.inclusion h x : F) :
            SeparableClosure ℚ) := rfl
        _ = (((AlgEquiv.restrictNormalHom F σ)
              (IntermediateField.inclusion h x) : F) :
            SeparableClosure ℚ) :=
          (AlgEquiv.restrictNormal_commutes σ F
            (IntermediateField.inclusion h x)).symm
  | add x y hx hy =>
      simp only [map_add, hx, hy]

/-- Relative-idele scalar extension intertwines conjugation with the
restriction of an absolute Galois automorphism. -/
theorem rationalRelativeIdeleEmbedding_conjugation_of_restrict
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ (F : IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (a : RelativeIdeleGroup ℚ E) :
    RelativeIdeleGroup.ideleEmbedding (IntermediateField.inclusion h)
        (τ • a) =
      (AlgEquiv.restrictNormalHom F σ) •
        RelativeIdeleGroup.ideleEmbedding (IntermediateField.inclusion h) a := by
  apply Units.ext
  exact
    rationalRelativeAdeleEmbedding_conjugation_of_restrict
      h σ τ hστ
      (a : RelativeAdeleRing ℚ E)

/-- Relative idele-class scalar extension intertwines conjugation with
the restriction of an absolute Galois automorphism. -/
theorem
    rationalRelativeIdeleClassEmbedding_conjugation_of_restrict
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ (F : IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) (τ • c) =
      σ • RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ F))
    (rationalRelativeIdeleEmbedding_conjugation_of_restrict
      h σ τ hστ a)

/-- The transition map between finite Galois relative idele class groups
is equivariant for the rational absolute Galois action. -/
theorem rationalRelativeIdeleClassEmbedding_smul
    {E F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ F)
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) (σ • c) =
      σ • RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c := by
  apply rationalRelativeIdeleClassEmbedding_conjugation_of_restrict
    h σ (AlgEquiv.restrictNormalHom E σ)
  intro x
  simp only [AlgEquiv.restrictNormalHom_apply]

/-- Acting after scalar extension agrees with the class embedding induced
by the resulting restricted field embedding. -/
theorem
    rationalRelativeIdeleClassEmbedding_smul_eq_classEmbedding
    {E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E]
    {F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ F)
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    (AlgEquiv.restrictNormalHom F σ) •
        RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c =
      RelativeIdeleGroup.classEmbedding
        ((AlgEquiv.restrictNormalHom F σ).toAlgHom.comp
          (IntermediateField.inclusion h)) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ F))
  apply Units.ext
  change
    RelativeIdeleGroup.conjugation ℚ F
        (AlgEquiv.restrictNormalHom F σ)
        (RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion h)
          (a : RelativeAdeleRing ℚ E)) =
      RelativeIdeleGroup.adeleEmbedding
        ((AlgEquiv.restrictNormalHom F σ).toAlgHom.comp
          (IntermediateField.inclusion h))
        (a : RelativeAdeleRing ℚ E)
  induction (a : RelativeAdeleRing ℚ E) using
      TensorProduct.inductionOn with
  | tmul y x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul,
        RelativeIdeleGroup.conjugation_tmul]
      congr 1
  | add x y hx hy =>
      simp only [map_add, hx, hy]

/-- The equivariant scalar-extension transition map in the
finite-Galois idele-class system. -/
noncomputable def rationalRelativeIdeleClassTransition
    {E F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (h : E ≤ F) :
    MulDistribMulActionHom
      (MonoidHom.id
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
      (RelativeIdeleGroup.ClassGroup ℚ E)
      (RelativeIdeleGroup.ClassGroup ℚ F) where
  toMonoidHom :=
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h)
  map_smul' σ c := by
    simpa using rationalRelativeIdeleClassEmbedding_smul h σ c

/-- Scalar extension of relative adeles along the identity inclusion is
the identity. -/
theorem rationalRelativeAdeleEmbedding_self
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [NumberField E]
    (z : RelativeAdeleRing ℚ E) :
    RelativeIdeleGroup.adeleEmbedding
      (IntermediateField.inclusion (show E ≤ E from le_rfl)) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      congr 1
  | add x y hx hy =>
      simp only [map_add, hx, hy]

/-- Scalar extension of relative adeles is transitive in a tower of
intermediate fields. -/
theorem rationalRelativeAdeleEmbedding_comp
    {E F H : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField E] [NumberField F] [NumberField H]
    (hEF : E ≤ F) (hFH : F ≤ H)
    (z : RelativeAdeleRing ℚ E) :
    RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion hFH)
        (RelativeIdeleGroup.adeleEmbedding (IntermediateField.inclusion hEF) z) =
      RelativeIdeleGroup.adeleEmbedding
        (IntermediateField.inclusion (hEF.trans hFH)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      congr 1
  | add x y hx hy =>
      simp only [map_add, hx, hy]

/-- Scalar extension of relative idele classes along the identity
inclusion is the identity. -/
theorem rationalRelativeIdeleClassEmbedding_self
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [NumberField E]
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding
      (IntermediateField.inclusion (show E ≤ E from le_rfl)) c = c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ E))
    (Units.ext
      (rationalRelativeAdeleEmbedding_self E
        (a : RelativeAdeleRing ℚ E)))

/-- Scalar extension of relative idele classes is transitive in a tower
of intermediate fields. -/
theorem rationalRelativeIdeleClassEmbedding_comp
    {E F H : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField E] [NumberField F] [NumberField H]
    (hEF : E ≤ F) (hFH : F ≤ H)
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion hFH)
        (RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion hEF) c) =
      RelativeIdeleGroup.classEmbedding
        (IntermediateField.inclusion (hEF.trans hFH)) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ H))
    (Units.ext
      (rationalRelativeAdeleEmbedding_comp hEF hFH
        (a : RelativeAdeleRing ℚ E)))

 noncomputable instance :
    DirectedSystem
      (fun E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
        RelativeIdeleGroup.ClassGroup ℚ E)
      (fun _ _ h => rationalRelativeIdeleClassTransition h) where
  map_self {i} c :=
    rationalRelativeIdeleClassEmbedding_self
      (i : IntermediateField ℚ (SeparableClosure ℚ)) c
  map_map {k} {j} {i} hIJ hJK c :=
    rationalRelativeIdeleClassEmbedding_comp
      (E := (i : IntermediateField ℚ (SeparableClosure ℚ)))
      (F := (j : IntermediateField ℚ (SeparableClosure ℚ)))
      (H := (k : IntermediateField ℚ (SeparableClosure ℚ)))
      hIJ hJK c

/-- The direct limit of the actual idele class groups of the finite
Galois subextensions of `SeparableClosure ℚ / ℚ`. -/
noncomputable abbrev rationalIdeleClassDirectLimit :=
  DirectLimit
    (fun E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
      RelativeIdeleGroup.ClassGroup ℚ E)
    (fun _ _ h => rationalRelativeIdeleClassTransition h)

/-- The multiplicative structure on the rational absolute idele-class
direct limit supplied by Mathlib's directed-limit construction. -/
noncomputable instance rationalIdeleClassDirectLimitMonoid :
    Monoid rationalIdeleClassDirectLimit :=
  DirectLimit.instMonoid

theorem rationalIdeleClassDirectLimit_mk_apply
    {E F : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (c : RelativeIdeleGroup.ClassGroup ℚ E)
    (h : E ≤ F) :
    (⟦⟨F, RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion h) c⟩⟧ :
        rationalIdeleClassDirectLimit) =
      ⟦⟨E, c⟩⟧ := by
  exact
    DirectLimit.mk_apply
      (F := fun E :
        FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
          RelativeIdeleGroup.ClassGroup ℚ E)
      (f := fun _ _ h =>
        rationalRelativeIdeleClassTransition h)
      E F c h

/-- The canonical map from one finite-level relative idele class group
to the directed limit. -/
def rationalRelativeIdeleClassToDirectLimit
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    RelativeIdeleGroup.ClassGroup ℚ E →*
      rationalIdeleClassDirectLimit where
  toFun c := ⟦⟨E, c⟩⟧
  map_one' := by
    exact
      (DirectLimit.one_def
        (G := fun E :
          FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
            RelativeIdeleGroup.ClassGroup ℚ E)
        (f := fun _ _ h =>
          rationalRelativeIdeleClassTransition h)
        E).symm
  map_mul' c d := by
    exact
      (DirectLimit.mul_def
        (G := fun E :
          FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
            RelativeIdeleGroup.ClassGroup ℚ E)
        (f := fun _ _ h =>
          rationalRelativeIdeleClassTransition h)
        E c d).symm

/-- The rational absolute Galois action on the idele-class direct limit,
supplied by Mathlib from the equivariant transition maps. -/
noncomputable instance
    rationalIdeleClassDirectLimitMulDistribMulAction :
    MulDistribMulAction
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      rationalIdeleClassDirectLimit :=
  DirectLimit.instMulDistribMulActionOfMulActionHomClass

/-- The scalar action underlying the canonical absolute Galois action on
the rational idele-class direct limit. -/
noncomputable instance rationalIdeleClassDirectLimitSMul :
    SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      rationalIdeleClassDirectLimit :=
  rationalIdeleClassDirectLimitMulDistribMulAction.toSMul

/-- The coefficient representation of the global class formation:
the rational absolute Galois group acts on the direct limit of the
actual finite-level idele class groups. -/
noncomputable def rationalIdeleClassRepresentation :
    Rep ℤ (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  Rep.ofMulDistribMulAction
    (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    rationalIdeleClassDirectLimit

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFiniteLevelCore
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Finite levels of the rational idele-class direct limit

Normal closures, finite-level scalar extension, tower base change, and the
canonical embeddings into the rational idele-class direct limit.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open CyclicCohomology

attribute [local instance]
  relativeAdeleRingIntermediateAlgebra

local instance rationalIntermediateNumberField
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] : NumberField K :=
  NumberField.of_module_finite ℚ K

instance rationalTowerClassGroupCommGroup
    (K N : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ N]
    [Algebra K N] [IsScalarTower ℚ K N] [FiniteDimensional K N] :
    CommGroup (TowerRelativeIdeleGroup.ClassGroup ℚ K N) := by
  letI : CommGroup (TowerRelativeIdeleGroup ℚ K N) := inferInstance
  exact
    QuotientGroup.Quotient.commGroup
      (TowerRelativeIdeleGroup.principalSubgroup ℚ K N)

instance rationalTowerClassGroupMul
    (K N : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ N]
    [Algebra K N] [IsScalarTower ℚ K N] [FiniteDimensional K N] :
    Mul (TowerRelativeIdeleGroup.ClassGroup ℚ K N) := by
  letI : CommGroup (TowerRelativeIdeleGroup ℚ K N) := inferInstance
  exact
    (QuotientGroup.Quotient.commGroup
      (TowerRelativeIdeleGroup.principalSubgroup ℚ K N)).toMul

/-- The canonical finite Galois closure, inside `SeparableClosure ℚ`,
of a finite rational intermediate field. -/
noncomputable def rationalNormalClosure
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
  { IntermediateField.normalClosure
      ℚ K (SeparableClosure ℚ) with
    finiteDimensional :=
      normalClosure.is_finiteDimensional
        ℚ K (SeparableClosure ℚ)
    isGalois :=
      IsGalois.normalClosure ℚ K (SeparableClosure ℚ) }

/-- Absolute left cosets fixing a finite rational intermediate field,
identified with its embeddings into the canonical normal closure. -/
noncomputable def
    rationalBaseFixingCosetEquivNormalClosure
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    ((RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ))).toSubgroup ⧸
      extensionSubgroup
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)) ≃
      (K →ₐ[ℚ] rationalNormalClosure K) :=
  (LocalClassFieldTheory.baseFixingCosetEquivAlgHom
      ℚ (SeparableClosure ℚ) K).trans
    (normalClosure.algHomEquiv
      (F := ℚ) (K := K) (L := SeparableClosure ℚ)).symm

/-- Embed the actual idele class group of a finite rational
intermediate field into the relative presentation at its canonical
finite Galois closure. -/
noncomputable def rationalIntermediateIdeleClassToNormalClosure
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    IdeleClassGroup K →*
      RelativeIdeleGroup.ClassGroup ℚ (rationalNormalClosure K) :=
  (RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion (IntermediateField.le_normalClosure K))).comp
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := K)).symm.toMonoidHom

/-- The canonical map from the actual idele class group of a finite
rational intermediate field to the absolute idele-class direct limit. -/
noncomputable def rationalIntermediateIdeleClassToDirectLimit
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    IdeleClassGroup K →* rationalIdeleClassDirectLimit :=
  (rationalRelativeIdeleClassToDirectLimit
      (rationalNormalClosure K)).comp
    (rationalIntermediateIdeleClassToNormalClosure K)

/-- Passing from the relative presentation of a finite rational
intermediate field to its ordinary idele class group commutes with the
canonical map to the absolute direct limit. -/
theorem
    rationalIntermediateIdeleClassToDirectLimit_baseChange
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    rationalIntermediateIdeleClassToDirectLimit K
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) c) =
      rationalRelativeIdeleClassToDirectLimit
        (rationalNormalClosure K)
        (RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion (IntermediateField.le_normalClosure K)) c) := by
  simp only [rationalIntermediateIdeleClassToDirectLimit,
    rationalIntermediateIdeleClassToNormalClosure]
  change
    rationalRelativeIdeleClassToDirectLimit
        (rationalNormalClosure K)
        (RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion (IntermediateField.le_normalClosure K))
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)).symm
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) =
      rationalRelativeIdeleClassToDirectLimit
        (rationalNormalClosure K)
        (RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion (IntermediateField.le_normalClosure K)) c)
  rw [(_root_.relativeIdeleClassBaseChangeMulEquiv
    (K := ℚ) (L := K)).symm_apply_apply]

/-- At a finite Galois rational intermediate field, the ordinary
idele-class comparison followed by the absolute direct-limit map is the
canonical finite-level map itself. -/
theorem
    rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    rationalIntermediateIdeleClassToDirectLimit
        (E : IntermediateField ℚ (SeparableClosure ℚ))
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) c) =
      rationalRelativeIdeleClassToDirectLimit E c := by
  rw [rationalIntermediateIdeleClassToDirectLimit_baseChange]
  exact rationalIdeleClassDirectLimit_mk_apply c
    (IntermediateField.le_normalClosure
      (E : IntermediateField ℚ (SeparableClosure ℚ)))

private theorem rationalRelativeIdeleClassEmbedding_commutativeSquare
    {F E N₁ N₂ : IntermediateField ℚ (SeparableClosure ℚ)}
    [NumberField F] [NumberField E] [NumberField N₁] [NumberField N₂]
    (hFE : F ≤ E) (hFN₁ : F ≤ N₁) (hEN₂ : E ≤ N₂) (hN₁N₂ : N₁ ≤ N₂)
    (c : RelativeIdeleGroup.ClassGroup ℚ F) :
    RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N₂)
        (IntermediateField.inclusion hEN₂)
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
          (IntermediateField.inclusion hFE) c) =
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := N₁) (M := N₂)
        (IntermediateField.inclusion hN₁N₂)
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := N₁)
          (IntermediateField.inclusion hFN₁) c) := by
  calc
    _ = RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := N₂)
        (IntermediateField.inclusion (hFE.trans hEN₂)) c :=
      rationalRelativeIdeleClassEmbedding_comp hFE hEN₂ c
    _ = RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := N₂)
        (IntermediateField.inclusion (hFN₁.trans hN₁N₂)) c := by
      rfl
    _ = _ :=
      (rationalRelativeIdeleClassEmbedding_comp hFN₁ hN₁N₂ c).symm

/-- The canonical maps from nested rational intermediate fields to the
idele-class direct limit agree after scalar extension. -/
theorem
    rationalIntermediateIdeleClassToDirectLimit_extension
    {F E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ F] [FiniteDimensional ℚ E]
    (hFE : F ≤ E)
    (c : RelativeIdeleGroup.ClassGroup ℚ F) :
    rationalIntermediateIdeleClassToDirectLimit E
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E)
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
            (IntermediateField.inclusion hFE) c)) =
      rationalIntermediateIdeleClassToDirectLimit F
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c) := by
  let hFN :
      F ≤ (rationalNormalClosure F :
        IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure F
  let hEN :
      E ≤ (rationalNormalClosure E :
        IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure E
  let hN : rationalNormalClosure F ≤ rationalNormalClosure E :=
    IntermediateField.normalClosure_mono F E hFE
  have hcomp :
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E)
          (M := rationalNormalClosure E) (IntermediateField.inclusion hEN)
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
            (IntermediateField.inclusion hFE) c) =
        RelativeIdeleGroup.classEmbedding (K := ℚ)
          (L := rationalNormalClosure F) (M := rationalNormalClosure E)
          (IntermediateField.inclusion hN)
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F)
            (M := rationalNormalClosure F)
            (IntermediateField.inclusion hFN) c) := by
    exact rationalRelativeIdeleClassEmbedding_commutativeSquare
      hFE hFN hEN hN c
  calc
    _ = rationalRelativeIdeleClassToDirectLimit (rationalNormalClosure E)
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E)
          (M := rationalNormalClosure E) (IntermediateField.inclusion hEN)
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
            (IntermediateField.inclusion hFE) c)) :=
      rationalIntermediateIdeleClassToDirectLimit_baseChange E
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
          (IntermediateField.inclusion hFE) c)
    _ = rationalRelativeIdeleClassToDirectLimit (rationalNormalClosure E)
        (RelativeIdeleGroup.classEmbedding (K := ℚ)
          (L := rationalNormalClosure F) (M := rationalNormalClosure E)
          (IntermediateField.inclusion hN)
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F)
            (M := rationalNormalClosure F)
            (IntermediateField.inclusion hFN) c)) := by
      exact congrArg
        (rationalRelativeIdeleClassToDirectLimit (rationalNormalClosure E)) hcomp
    _ = rationalRelativeIdeleClassToDirectLimit (rationalNormalClosure F)
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F)
          (M := rationalNormalClosure F)
          (IntermediateField.inclusion hFN) c) :=
      rationalIdeleClassDirectLimit_mk_apply
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F)
          (M := rationalNormalClosure F)
          (IntermediateField.inclusion hFN) c)
        hN
    _ = _ :=
      (rationalIntermediateIdeleClassToDirectLimit_baseChange F c).symm


end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFiniteLevel
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Tensor comparison and injectivity at finite rational levels

This endpoint leaf contains the tensor-unflattening comparisons and the
resulting injectivity theorems.  The finite-level normal-closure maps and
their tower compatibility live in the reusable core leaf.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open CyclicCohomology

attribute [local instance]
  relativeAdeleRingIntermediateAlgebra

local instance rationalFiniteLevelEndpointNumberField
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] : NumberField K :=
  NumberField.of_module_finite ℚ K
/-- Rational relative-adele scalar extension agrees with unflattening
the corresponding fixed-bottom tensor tower. -/
theorem rationalRelativeAdeleEmbedding_unflatten
    {K N : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ N]
    (hKN : K ≤ N)
    (a : RelativeAdeleRing ℚ K) :
    letI : Algebra K N :=
      (IntermediateField.inclusion hKN).toRingHom.toAlgebra
    letI : IsScalarTower ℚ K N :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional K N :=
      FiniteDimensional.right ℚ K N
    towerRelativeAdeleUnflatten ℚ K N
        (RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) a) =
      a ⊗ₜ[K] (1 : N) := by
  let : Algebra K N :=
    (IntermediateField.inclusion hKN).toRingHom.toAlgebra
  let : IsScalarTower ℚ K N :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional K N :=
    FiniteDimensional.right ℚ K N
  have hflatten :
      towerRelativeAdeleFlatten ℚ K N
          (towerRelativeAdeleUnflatten ℚ K N
            (RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
              (IntermediateField.inclusion hKN) a)) =
        RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) a :=
    (towerRelativeAdeleRingEquiv ℚ K N).apply_symm_apply
      (RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN) a)
  apply
    (towerRelativeAdeleRingEquiv ℚ K N).injective
  change
    towerRelativeAdeleFlatten ℚ K N
        (towerRelativeAdeleUnflatten ℚ K N
          (RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) a)) =
      towerRelativeAdeleFlatten ℚ K N
        (a ⊗ₜ[K] (1 : N))
  rw [hflatten]
  rw [towerRelativeAdeleFlatten_tmul]
  simp only [map_one, mul_one]
  rfl

/-- Rational relative-idele scalar extension agrees with unflattening
the corresponding fixed-bottom tensor tower. -/
theorem rationalRelativeIdeleEmbedding_unflatten
    {K N : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ N]
    (hKN : K ≤ N)
    (a : RelativeIdeleGroup ℚ K) :
    letI : Algebra K N :=
      (IntermediateField.inclusion hKN).toRingHom.toAlgebra
    letI : IsScalarTower ℚ K N :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional K N :=
      FiniteDimensional.right ℚ K N
    letI : Algebra K (RelativeAdeleRing ℚ K) :=
      relativeAdeleRingIntermediateAlgebra ℚ K
    (towerRelativeIdeleEquiv ℚ K N).symm
        (RelativeIdeleGroup.ideleEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) a) =
      (Units.map
        (@Algebra.TensorProduct.includeLeft
          K K (RelativeAdeleRing ℚ K) N
          inferInstance inferInstance
          (relativeAdeleRingIntermediateAlgebra ℚ K)
          inferInstance
          ((IntermediateField.inclusion hKN).toRingHom.toAlgebra)
          inferInstance
          (relativeAdeleRingIntermediateAlgebra ℚ K)
          (smulCommClass_self K (RelativeAdeleRing ℚ K))).toRingHom a :
        TowerRelativeIdeleGroup ℚ K N) := by
  let : Algebra K N :=
    (IntermediateField.inclusion hKN).toRingHom.toAlgebra
  let : IsScalarTower ℚ K N :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional K N :=
    FiniteDimensional.right ℚ K N
  let : Algebra K (RelativeAdeleRing ℚ K) :=
    relativeAdeleRingIntermediateAlgebra ℚ K
  apply Units.ext
  exact
    rationalRelativeAdeleEmbedding_unflatten
      hKN (a : RelativeAdeleRing ℚ K)

/-- Rational relative idele-class scalar extension agrees with the
fixed-bottom tower base-change equivalence. -/
theorem
    rationalRelativeIdeleClassEmbedding_towerBaseChange
    {K N : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ N]
    (hKN : K ≤ N)
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    letI : Algebra K N :=
      (IntermediateField.inclusion hKN).toRingHom.toAlgebra
    letI : IsScalarTower ℚ K N :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional K N :=
      FiniteDimensional.right ℚ K N
    towerRelativeIdeleClassBaseChangeMulEquiv ℚ K N
        ((TowerRelativeIdeleGroup.classGroupEquiv ℚ K N).symm
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) c)) =
      RelativeIdeleGroup.classInclusion K N
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) c) := by
  let : Algebra K N :=
    (IntermediateField.inclusion hKN).toRingHom.toAlgebra
  let : IsScalarTower ℚ K N :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional K N :=
    FiniteDimensional.right ℚ K N
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K N)
        (towerRelativeIdeleBaseChangeMulEquiv ℚ K N
          ((towerRelativeIdeleEquiv ℚ K N).symm
            (RelativeIdeleGroup.ideleEmbedding (K := ℚ) (L := K) (M := N)
              (IntermediateField.inclusion hKN) a))) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K N)
        (RelativeIdeleGroup.inclusion K N
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K) a))
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K N))
  rw [rationalRelativeIdeleEmbedding_unflatten hKN a]
  exact
    towerRelativeIdeleBaseChangeMulEquiv_includeLeft
      ℚ K N a

/-- Scalar extension between finite rational relative idele class groups
is injective. -/
theorem rationalRelativeIdeleClassEmbedding_injective
    {K N : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ N]
    (hKN : K ≤ N) :
    Function.Injective
      (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN)) := by
  let : Algebra K N :=
    (IntermediateField.inclusion hKN).toRingHom.toAlgebra
  let : IsScalarTower ℚ K N :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional K N :=
    FiniteDimensional.right ℚ K N
  intro a b hab
  have htransport :=
    congrArg
      (fun c : RelativeIdeleGroup.ClassGroup ℚ N =>
        towerRelativeIdeleClassBaseChangeMulEquiv ℚ K N
          ((TowerRelativeIdeleGroup.classGroupEquiv ℚ K N).symm c))
      hab
  rw [rationalRelativeIdeleClassEmbedding_towerBaseChange hKN a,
    rationalRelativeIdeleClassEmbedding_towerBaseChange hKN b]
      at htransport
  apply
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := K)).injective
  exact
    RelativeIdeleGroup.classInclusion_injective K N htransport

/-- Each finite-level relative idele class group embeds into the rational
idele-class direct limit. -/
theorem rationalRelativeIdeleClassToDirectLimit_injective
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)) :
    Function.Injective
      (rationalRelativeIdeleClassToDirectLimit E) := by
  exact
    DirectLimit.mk_injective
      (F := fun E :
        FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) =>
          RelativeIdeleGroup.ClassGroup ℚ E)
      (f := fun _ _ h =>
        rationalRelativeIdeleClassTransition h)
      (fun _ _ h =>
        rationalRelativeIdeleClassEmbedding_injective h)
      E

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFixedPointDescentCore
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Descent of fixed rational idele classes

An element of the rational idele-class direct limit which is fixed over a
finite intermediate field is represented at a finite Galois level.  Its
actual tower base change is Galois-fixed, hence descends to an idele class
of the intermediate field.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

/-- If a finite-level representative of the rational idele-class direct
limit is fixed by the absolute Galois subgroup over `K`, then its actual
tower base change from `ℚ` to `K` is fixed by `Gal(U/K)`. -/
theorem rationalTowerRelativeIdeleClass_fixed_of_directLimit_fixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [Algebra K U]
    [IsScalarTower ℚ K U]
    [FiniteDimensional K U]
    [IsGalois K U]
    (h_algebraMap : ∀ x : K,
      ((algebraMap K U x : U) : SeparableClosure ℚ) =
        (x : SeparableClosure ℚ))
    (d : RelativeIdeleGroup.ClassGroup ℚ U)
    (z : rationalIdeleClassDirectLimit)
    (hzU :
      z = (⟦⟨U, d⟩⟧ : rationalIdeleClassDirectLimit))
    (hz_fixed :
      ∀ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
        σ ∈ K.fixingSubgroup → σ • z = z) :
    towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
          ((TowerRelativeIdeleGroup.classGroupEquiv
            ℚ K U).symm d) ∈
      RelativeIdeleGroup.galoisFixedClassSubgroup K U := by
  intro η
  let τ : U ≃ₐ[ℚ] U :=
    η.restrictScalars ℚ
  obtain ⟨σ, hσU⟩ :=
    (AlgEquiv.restrictNormalHom_surjective
      (F := ℚ) (K₁ := U) (E := SeparableClosure ℚ)) τ
  have hσK : σ ∈ K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    let yK : K := ⟨y, hy⟩
    let yU : U := algebraMap K U yK
    have hη : η yU = yU := by
      exact η.commutes yK
    have hres :=
      DFunLike.congr_fun hσU yU
    calc
      σ y =
          σ ((yU : U) : SeparableClosure ℚ) := by
        rw [h_algebraMap yK]
      _ =
          (((AlgEquiv.restrictNormalHom U σ) yU : U) :
            SeparableClosure ℚ) :=
        (AlgEquiv.restrictNormal_commutes σ U yU).symm
      _ = ((τ yU : U) : SeparableClosure ℚ) :=
        congrArg Subtype.val hres
      _ = ((η yU : U) : SeparableClosure ℚ) := rfl
      _ = ((yU : U) : SeparableClosure ℚ) :=
        congrArg Subtype.val hη
      _ = y :=
        h_algebraMap yK
  have hzσ := hz_fixed σ hσK
  rw [hzU, DirectLimit.smul_def] at hzσ
  have hdQ :
      (AlgEquiv.restrictNormalHom U σ) • d = d :=
    (rationalRelativeIdeleClassToDirectLimit_injective U) hzσ
  have hdτ : τ • d = d := by
    rw [← hσU]
    exact hdQ
  calc
    η •
        towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
          ((TowerRelativeIdeleGroup.classGroupEquiv
            ℚ K U).symm d) =
        towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
          ((TowerRelativeIdeleGroup.classGroupEquiv
            ℚ K U).symm
            ((η.restrictScalars ℚ) • d)) :=
      (towerRelativeIdeleClassBaseChangeMulEquiv_smul
        ℚ K U η d).symm
    _ =
        towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
          ((TowerRelativeIdeleGroup.classGroupEquiv
            ℚ K U).symm d) :=
      congrArg
        (fun a =>
          towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
            ((TowerRelativeIdeleGroup.classGroupEquiv
              ℚ K U).symm a))
        hdτ

/-- An algebra structure on nested rational intermediate fields is the
canonical one induced by intermediate-field inclusion whenever its algebra
map agrees with the ambient inclusions. -/
theorem rationalIntermediateField_algebra_eq_inclusion
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [Algebra K U]
    (hKU :
      K ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)))
    (h_algebraMap : ∀ x : K,
      ((algebraMap K U x : U) : SeparableClosure ℚ) =
        (x : SeparableClosure ℚ)) :
    (inferInstance : Algebra K U) =
      (IntermediateField.inclusion hKU).toRingHom.toAlgebra := by
  apply Algebra.algebra_ext
  intro x
  apply Subtype.ext
  exact h_algebraMap x

/-- The actual tower comparison from rational relative idele classes at `U`
to relative idele classes over the intermediate field `K`. -/
noncomputable def rationalRelativeIdeleClassTowerBaseChangeEquiv
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [Algebra K U]
    [IsScalarTower ℚ K U]
    [FiniteDimensional K U]
    [IsGalois K U] :
    RelativeIdeleGroup.ClassGroup ℚ U ≃*
      RelativeIdeleGroup.ClassGroup K U :=
  (TowerRelativeIdeleGroup.classGroupEquiv
    ℚ K U).symm.trans
      (towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U)

/-- The actual idele class group of `K`, identified with the subgroup of
relative idele classes at `U` fixed by `Gal(U/K)`. This transports the
Herbrand fixed-subgroup target of `baseIdeleClassEquivFixed` to the concrete
Galois-fixed subgroup. -/
noncomputable def rationalIntermediateIdeleClassEquivGaloisFixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [Algebra K U]
    [IsScalarTower ℚ K U]
    [FiniteDimensional K U]
    [IsGalois K U] :
    IdeleClassGroup K ≃*
      RelativeIdeleGroup.galoisFixedClassSubgroup K U := by
  letI :
      MulDistribMulAction (U ≃ₐ[K] U)
        (RelativeIdeleGroup.ClassGroup K U) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K U
  exact
    (RelativeIdeleGroup.Cohomology.baseIdeleClassEquivFixed K U).trans
      (MulEquiv.subgroupCongr
        (RelativeIdeleGroup.Cohomology.ideleClass_fixedSubgroup_eq_galoisFixed
          K U))

/-- Under the concrete fixed-point equivalence, an idele class maps to its
actual relative class inclusion. -/
@[simp]
theorem rationalIntermediateIdeleClassEquivGaloisFixed_coe
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [Algebra K U]
    [IsScalarTower ℚ K U]
    [FiniteDimensional K U]
    [IsGalois K U]
    (q : IdeleClassGroup K) :
    ((rationalIntermediateIdeleClassEquivGaloisFixed K U q :
        RelativeIdeleGroup.galoisFixedClassSubgroup K U) :
      RelativeIdeleGroup.ClassGroup K U) =
        RelativeIdeleGroup.classInclusion K U q := by
  let :
      MulDistribMulAction (U ≃ₐ[K] U)
        (RelativeIdeleGroup.ClassGroup K U) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K U
  change
    ((RelativeIdeleGroup.Cohomology.baseIdeleClassEquivFixed K U q :
        CyclicCohomology.ProfiniteCohomology.Herbrand.fixedSubgroup
          (U ≃ₐ[K] U)
          (RelativeIdeleGroup.ClassGroup K U)) :
      RelativeIdeleGroup.ClassGroup K U) =
        RelativeIdeleGroup.classInclusion K U q
  exact
    RelativeIdeleGroup.Cohomology.baseIdeleClassEquivFixed_coe K U q


end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFixedPointDescent
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Finite-level and direct-limit fixed-point descent endpoints

This endpoint leaf turns the reusable fixed-point comparisons into actual
descent witnesses first at one finite Galois level and then in the rational
idèle-class direct limit.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity
/-- The tower base-change equivalence carries extension of a rational
relative idele class along `K ↪ U` to relative class inclusion of the
corresponding idele class of `K`. This is the actual commuting square used
for descent. -/
theorem rationalRelativeIdeleClass_descent_square
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [Algebra K U]
    [IsScalarTower ℚ K U]
    [FiniteDimensional K U]
    [IsGalois K U]
    (hKU :
      K ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)))
    (h_algebraMap : ∀ x : K,
      ((algebraMap K U x : U) : SeparableClosure ℚ) =
        (x : SeparableClosure ℚ))
    (q : IdeleClassGroup K) :
    rationalRelativeIdeleClassTowerBaseChangeEquiv K U
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := U)
          (IntermediateField.inclusion hKU)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)).symm q)) =
      RelativeIdeleGroup.classInclusion K U q := by
  have hAlgebra :=
    rationalIntermediateField_algebra_eq_inclusion
      K U hKU h_algebraMap
  cases hAlgebra
  let : Algebra K U :=
    (IntermediateField.inclusion hKU).toRingHom.toAlgebra
  let : IsScalarTower ℚ K U :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional K U :=
    FiniteDimensional.right ℚ K U
  let : IsGalois K U :=
    IsGalois.tower_top_of_isGalois ℚ K U
  calc
    rationalRelativeIdeleClassTowerBaseChangeEquiv K U
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := U)
            (IntermediateField.inclusion hKU)
            ((_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K)).symm q)) =
        RelativeIdeleGroup.classInclusion K U
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)
            ((_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K)).symm q)) := by
      change
        towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
            ((TowerRelativeIdeleGroup.classGroupEquiv ℚ K U).symm
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := U)
                (IntermediateField.inclusion hKU)
                ((_root_.relativeIdeleClassBaseChangeMulEquiv
                  (K := ℚ) (L := K)).symm q))) =
          RelativeIdeleGroup.classInclusion K U
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K)
              ((_root_.relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := K)).symm q))
      exact
        rationalRelativeIdeleClassEmbedding_towerBaseChange
          hKU
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)).symm q)
    _ = RelativeIdeleGroup.classInclusion K U q := by
      exact
        congrArg (RelativeIdeleGroup.classInclusion K U)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)).apply_symm_apply q)

/-- A rational relative idele class at a finite Galois level whose actual
tower base change is fixed over `K` descends to an actual idele class of
`K`.  The conclusion is the commuting square with relative scalar
extension, not merely an abstract preimage. -/
theorem rationalRelativeIdeleClass_exists_descent_of_tower_fixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [Algebra K U]
    [IsScalarTower ℚ K U]
    [FiniteDimensional K U]
    [IsGalois K U]
    (hKU :
      K ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)))
    (h_algebraMap : ∀ x : K,
      ((algebraMap K U x : U) : SeparableClosure ℚ) =
        (x : SeparableClosure ℚ))
    (d : RelativeIdeleGroup.ClassGroup ℚ U)
    (hd_fixed :
      towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
            ((TowerRelativeIdeleGroup.classGroupEquiv
              ℚ K U).symm d) ∈
        RelativeIdeleGroup.galoisFixedClassSubgroup K U) :
    ∃ q : IdeleClassGroup K,
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := U)
          (IntermediateField.inclusion hKU)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)).symm q) =
        d := by
  let e :
      RelativeIdeleGroup.ClassGroup ℚ U ≃*
        RelativeIdeleGroup.ClassGroup K U :=
    rationalRelativeIdeleClassTowerBaseChangeEquiv K U
  let dK : RelativeIdeleGroup.ClassGroup K U :=
    towerRelativeIdeleClassBaseChangeMulEquiv ℚ K U
      ((TowerRelativeIdeleGroup.classGroupEquiv ℚ K U).symm d)
  have hdK_fixed :
      dK ∈
        RelativeIdeleGroup.galoisFixedClassSubgroup K U := by
    exact hd_fixed
  let dFixed :
      RelativeIdeleGroup.galoisFixedClassSubgroup K U :=
    ⟨dK, hdK_fixed⟩
  let q : IdeleClassGroup K :=
    (rationalIntermediateIdeleClassEquivGaloisFixed K U).symm dFixed
  have hqU :
      RelativeIdeleGroup.classInclusion K U q = dK := by
    calc
      RelativeIdeleGroup.classInclusion K U q =
          ((rationalIntermediateIdeleClassEquivGaloisFixed K U q :
              RelativeIdeleGroup.galoisFixedClassSubgroup K U) :
            RelativeIdeleGroup.ClassGroup K U) :=
        (rationalIntermediateIdeleClassEquivGaloisFixed_coe
          K U q).symm
      _ = dK := by
        exact congrArg Subtype.val
          ((rationalIntermediateIdeleClassEquivGaloisFixed
            K U).apply_symm_apply dFixed)
  refine ⟨q, e.injective ?_⟩
  calc
    e
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := U)
          (IntermediateField.inclusion hKU)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)).symm q)) =
        RelativeIdeleGroup.classInclusion K U q :=
      rationalRelativeIdeleClass_descent_square
        K U hKU h_algebraMap q
    _ = dK := hqU
    _ = e d := rfl

/-- Every rational direct-limit idele class fixed by the absolute Galois
subgroup over a finite intermediate field comes from an actual idele
class of that field.  The proof chooses an actual finite-Galois
representative and descends it through the tower comparison. -/
theorem rationalDirectLimit_fixed_exists_ideleClass
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (z : rationalIdeleClassDirectLimit)
    (hz_fixed :
      ∀ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
        σ ∈ K.fixingSubgroup → σ • z = z) :
    ∃ q : IdeleClassGroup K,
      rationalIntermediateIdeleClassToDirectLimit K q = z := by
  obtain ⟨E, c, hzc⟩ :=
    DirectLimit.exists_eq_mk
      (fun _ _ h => rationalRelativeIdeleClassTransition h) z
  let U :
      FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    E ⊔ rationalNormalClosure K
  let hEU : E ≤ U :=
    le_sup_left
  let hNU : rationalNormalClosure K ≤ U :=
    le_sup_right
  let hKU :
      K ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)) :=
    (IntermediateField.le_normalClosure K).trans hNU
  let d : RelativeIdeleGroup.ClassGroup ℚ U :=
    RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
      (IntermediateField.inclusion hEU) c
  have hzU :
      z = (⟦⟨U, d⟩⟧ : rationalIdeleClassDirectLimit) := by
    exact hzc.trans
      (rationalIdeleClassDirectLimit_mk_apply c hEU).symm
  let : Algebra K U :=
    (IntermediateField.inclusion hKU).toRingHom.toAlgebra
  let : IsScalarTower ℚ K U :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional K U :=
    FiniteDimensional.right ℚ K U
  let : IsGalois K U :=
    IsGalois.tower_top_of_isGalois ℚ K U
  have h_algebraMap (x : K) :
      ((algebraMap K U x : U) : SeparableClosure ℚ) =
        (x : SeparableClosure ℚ) :=
    rfl
  have hd_fixed :=
    rationalTowerRelativeIdeleClass_fixed_of_directLimit_fixed
      K U h_algebraMap d z hzU hz_fixed
  obtain ⟨q, hq⟩ :=
    rationalRelativeIdeleClass_exists_descent_of_tower_fixed
      K U hKU h_algebraMap d hd_fixed
  refine ⟨q, ?_⟩
  calc
    rationalIntermediateIdeleClassToDirectLimit K q =
        (⟦⟨U,
          RelativeIdeleGroup.classEmbedding (K := ℚ)
            (L := rationalNormalClosure K) (M := U)
            (IntermediateField.inclusion hNU)
            (rationalIntermediateIdeleClassToNormalClosure K q)⟩⟧ :
          rationalIdeleClassDirectLimit) :=
      (rationalIdeleClassDirectLimit_mk_apply
        (rationalIntermediateIdeleClassToNormalClosure K q)
        hNU).symm
    _ =
        (⟦⟨U,
          RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := U)
            (IntermediateField.inclusion hKU)
            ((_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K)).symm q)⟩⟧ :
          rationalIdeleClassDirectLimit) := by
      apply congrArg
        (fun a : RelativeIdeleGroup.ClassGroup ℚ U =>
          (⟦⟨U, a⟩⟧ : rationalIdeleClassDirectLimit))
      change
        RelativeIdeleGroup.classEmbedding (K := ℚ)
            (L := rationalNormalClosure K) (M := U)
            (IntermediateField.inclusion hNU)
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K)
              (M := rationalNormalClosure K)
              (IntermediateField.inclusion
                (IntermediateField.le_normalClosure K))
              ((_root_.relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := K)).symm q)) =
          RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := U)
            (IntermediateField.inclusion
              ((IntermediateField.le_normalClosure K).trans hNU))
            ((_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K)).symm q)
      exact
        rationalRelativeIdeleClassEmbedding_comp
          (IntermediateField.le_normalClosure K) hNU
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K)).symm q)
    _ = ⟦⟨U, d⟩⟧ := by rw [hq]
    _ = z := hzU.symm

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFixedPoints
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Fixed points of the rational idele-class direct limit

The actual idele class group of a finite rational intermediate field is
identified with the corresponding fixed subgroup of the direct limit.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

/-- Scalar extension of a rational relative adele is fixed by every
absolute Galois element fixing the source field. -/
theorem
    rationalRelativeAdeleEmbedding_fixed_of_mem_fixingSubgroup
    {K : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K]
    {N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (hKN : K ≤ (N :
      IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (hσ : σ ∈ K.fixingSubgroup)
    (z : RelativeAdeleRing ℚ K) :
    RelativeIdeleGroup.conjugation ℚ N
        (AlgEquiv.restrictNormalHom N σ)
        (RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) z) =
      RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul,
        RelativeIdeleGroup.conjugation_tmul]
      congr 1
      apply Subtype.ext
      calc
        (((AlgEquiv.restrictNormalHom N σ)
              (IntermediateField.inclusion hKN x) : N) :
            SeparableClosure ℚ) =
            σ ((IntermediateField.inclusion hKN x : N) :
              SeparableClosure ℚ) :=
          AlgEquiv.restrictNormal_commutes σ N
            (IntermediateField.inclusion hKN x)
        _ = σ (x : SeparableClosure ℚ) := rfl
        _ = (x : SeparableClosure ℚ) :=
          (IntermediateField.mem_fixingSubgroup_iff K σ).1
            hσ x.1 x.2
        _ = ((IntermediateField.inclusion hKN x : N) :
            SeparableClosure ℚ) := rfl
  | add x y hx hy =>
      simp only [map_add, hx, hy]

/-- Scalar extension of a rational relative idele class is fixed by every
absolute Galois element fixing the source field. -/
theorem
    rationalRelativeIdeleClassEmbedding_fixed_of_mem_fixingSubgroup
    {K : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K]
    {N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (hKN : K ≤ (N :
      IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (hσ : σ ∈ K.fixingSubgroup)
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN) c =
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup ℚ N)
        ((AlgEquiv.restrictNormalHom N σ) •
          RelativeIdeleGroup.ideleEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup ℚ N)
        (RelativeIdeleGroup.ideleEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) a)
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ N))
  apply Units.ext
  exact
    rationalRelativeAdeleEmbedding_fixed_of_mem_fixingSubgroup
      hKN σ hσ (a : RelativeAdeleRing ℚ K)

/-- The map from an intermediate idele class group to the direct limit
intertwines compatible finite and absolute Galois actions. -/
theorem rationalIntermediateIdeleClassToDirectLimit_conjugation
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    σ • rationalIntermediateIdeleClassToDirectLimit E
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) c) =
      rationalIntermediateIdeleClassToDirectLimit E
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) (τ • c)) := by
  let N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    rationalNormalClosure E
  let hEN : E ≤ (N : IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure E
  let : SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ N) :=
    (rationalAbsoluteGaloisIdeleClassAction
      N).toSMul
  have hconjugation :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN) c =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN)
          (τ • c) :=
    (rationalRelativeIdeleClassEmbedding_conjugation_of_restrict
      hEN σ τ hστ c).symm
  have hlimit_smul
      (d : RelativeIdeleGroup.ClassGroup ℚ N) :
      σ • rationalRelativeIdeleClassToDirectLimit N d =
        rationalRelativeIdeleClassToDirectLimit N
          (σ • d) := by
    exact DirectLimit.smul_def _ _ _
  calc
    σ • rationalIntermediateIdeleClassToDirectLimit E
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) c) =
      σ • rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN) c) := by
        convert congrArg (fun z => σ • z)
          (rationalIntermediateIdeleClassToDirectLimit_baseChange E c) using 1
        simp only [N, rationalNormalClosure]
        congr 4
    _ = rationalRelativeIdeleClassToDirectLimit N
        (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN) c) :=
      hlimit_smul _
    _ = rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN)
          (τ • c)) :=
      congrArg
        (rationalRelativeIdeleClassToDirectLimit N)
        hconjugation
    _ = rationalIntermediateIdeleClassToDirectLimit E
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) (τ • c)) :=
      by
        convert
          (rationalIntermediateIdeleClassToDirectLimit_baseChange E (τ • c)).symm
            using 1
        simp only [N, rationalNormalClosure]
        congr 4

/-- The canonical direct-limit realization of idèle classes is natural
under an equivalence between two finite rational intermediate fields
which is induced by an automorphism of the rational separable closure. -/
theorem rationalIntermediateIdeleClassToDirectLimit_ambientAlgEquiv
    {E F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (e : E ≃ₐ[ℚ] F)
    (hσe : ∀ x : E,
      ((e x : F) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : IdeleClassGroup E) :
    σ • rationalIntermediateIdeleClassToDirectLimit E c =
      rationalIntermediateIdeleClassToDirectLimit F
        (ideleClassCongr e c) := by
  let U :
      FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    rationalNormalClosure E ⊔ rationalNormalClosure F
  let hEU :
      E ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)) :=
    (IntermediateField.le_normalClosure E).trans le_sup_left
  let hFU :
      F ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)) :=
    (IntermediateField.le_normalClosure F).trans le_sup_right
  let cE : RelativeIdeleGroup.ClassGroup ℚ E :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E)).symm c
  let cF : RelativeIdeleGroup.ClassGroup ℚ F :=
    relativeIdeleClassCongr (K := ℚ) e cE
  let : MulDistribMulAction
      (U ≃ₐ[ℚ] U)
      (RelativeIdeleGroup.ClassGroup ℚ U) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction ℚ U
  let : SMul
      (U ≃ₐ[ℚ] U)
      (RelativeIdeleGroup.ClassGroup ℚ U) :=
    (RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction ℚ U).toSMul
  let : SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ U) :=
    (rationalAbsoluteGaloisIdeleClassAction U).toSMul
  have hcF :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) cF =
        ideleClassCongr e c := by
    calc
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) cF =
        ideleClassCongr e
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) cE) := by
        simpa only [cF] using
          (_root_.relativeIdeleClassBaseChangeMulEquiv_relativeIdeleClassCongr
            e cE)
      _ = ideleClassCongr e c := by
        simp only [cE,
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)).apply_symm_apply]
  have hE :
      rationalIntermediateIdeleClassToDirectLimit E c =
        rationalRelativeIdeleClassToDirectLimit U
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE) := by
    calc
      rationalIntermediateIdeleClassToDirectLimit E c =
          rationalIntermediateIdeleClassToDirectLimit E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) cE) := by
        simp only [cE,
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)).apply_symm_apply]
      _ =
          rationalIntermediateIdeleClassToDirectLimit
            (U : IntermediateField ℚ (SeparableClosure ℚ))
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := U)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
                (IntermediateField.inclusion hEU) cE)) :=
        (rationalIntermediateIdeleClassToDirectLimit_extension
          hEU cE).symm
      _ =
          rationalRelativeIdeleClassToDirectLimit U
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
              (IntermediateField.inclusion hEU) cE) :=
        rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
          U (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE)
  have hF :
      rationalIntermediateIdeleClassToDirectLimit F
          (ideleClassCongr e c) =
        rationalRelativeIdeleClassToDirectLimit U
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
            (IntermediateField.inclusion hFU) cF) := by
    calc
      rationalIntermediateIdeleClassToDirectLimit F
          (ideleClassCongr e c) =
          rationalIntermediateIdeleClassToDirectLimit F
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) cF) := by
        rw [hcF]
      _ =
          rationalIntermediateIdeleClassToDirectLimit
            (U : IntermediateField ℚ (SeparableClosure ℚ))
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := U)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
                (IntermediateField.inclusion hFU) cF)) :=
        (rationalIntermediateIdeleClassToDirectLimit_extension
          hFU cF).symm
      _ =
          rationalRelativeIdeleClassToDirectLimit U
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
              (IntermediateField.inclusion hFU) cF) :=
        rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
          U (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
            (IntermediateField.inclusion hFU) cF)
  have hrestricted :
      (AlgEquiv.restrictNormalHom U σ) •
          RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
            (IntermediateField.inclusion hEU)) cE := by
    exact rationalRelativeIdeleClassEmbedding_smul_eq_classEmbedding hEU σ cE
  have hsmul :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
            (IntermediateField.inclusion hEU)) cE := by
    change (AlgEquiv.restrictNormalHom U σ) •
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
        ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
          (IntermediateField.inclusion hEU)) cE
    exact hrestricted
  have hclass' :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU)
          (relativeIdeleClassCongr (K := ℚ) e cE) := by
    calc
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
            (IntermediateField.inclusion hEU)) cE :=
        hsmul
      _ = RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU)
          (relativeIdeleClassCongr (K := ℚ) e cE) := by
        rw [RelativeIdeleGroup.classEmbedding_relativeIdeleClassCongr]
        apply congrArg
          (fun f : E →ₐ[ℚ] U =>
            RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U) f cE)
        apply AlgHom.ext
        intro x
        apply Subtype.ext
        calc
          (((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
                (IntermediateField.inclusion hEU)) x :
              SeparableClosure ℚ) =
              σ (x : SeparableClosure ℚ) := by
            exact
              AlgEquiv.restrictNormal_commutes σ U
                (IntermediateField.inclusion hEU x)
          _ = ((e x : F) : SeparableClosure ℚ) :=
            (hσe x).symm
          _ =
              (((IntermediateField.inclusion hFU).comp
                e.toAlgHom) x : U) :=
            rfl
  have hclass :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU) cF := by
    simpa only [cF] using hclass'
  have hlimit_smul :
      σ • rationalRelativeIdeleClassToDirectLimit U
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE) =
        rationalRelativeIdeleClassToDirectLimit U
          (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE) := by
    exact DirectLimit.smul_def _ _ _
  calc
    σ • rationalIntermediateIdeleClassToDirectLimit E c =
      σ • rationalRelativeIdeleClassToDirectLimit U
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE) := by
      rw [hE]
    _ = rationalRelativeIdeleClassToDirectLimit U
        (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE) :=
      hlimit_smul
    _ = rationalRelativeIdeleClassToDirectLimit U
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU) cF) :=
      congrArg (rationalRelativeIdeleClassToDirectLimit U) hclass
    _ = rationalIntermediateIdeleClassToDirectLimit F
        (ideleClassCongr e c) :=
      hF.symm

/-- The image in the direct limit of an idele class over `K` is fixed by
the absolute Galois subgroup fixing `K`. -/
theorem rationalIntermediateIdeleClassToDirectLimit_fixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : IdeleClassGroup K)
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (hσ : σ ∈ K.fixingSubgroup) :
    σ • rationalIntermediateIdeleClassToDirectLimit K c =
      rationalIntermediateIdeleClassToDirectLimit K c := by
  let N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    rationalNormalClosure K
  let hKN : K ≤ (N : IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure K
  let : SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ N) :=
    (rationalAbsoluteGaloisIdeleClassAction
      N).toSMul
  let d : RelativeIdeleGroup.ClassGroup ℚ K :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := K)).symm c
  have hd :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) d = c := by
    simp only [d,
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := K)).apply_symm_apply]
  have hfixed :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d :=
    rationalRelativeIdeleClassEmbedding_fixed_of_mem_fixingSubgroup
      hKN σ hσ d
  have hlimit_smul :
      σ • rationalRelativeIdeleClassToDirectLimit N
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) d) =
        rationalRelativeIdeleClassToDirectLimit N
          (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) d) := by
    exact DirectLimit.smul_def _ _ _
  calc
    σ • rationalIntermediateIdeleClassToDirectLimit K c =
      σ • rationalIntermediateIdeleClassToDirectLimit K
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) d) := by
        rw [hd]
    _ = σ • rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d) := by
        convert congrArg (fun z => σ • z)
          (rationalIntermediateIdeleClassToDirectLimit_baseChange K d) using 1
        simp only [N, rationalNormalClosure]
        congr 4
    _ = rationalRelativeIdeleClassToDirectLimit N
        (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d) :=
      hlimit_smul
    _ = rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d) :=
      congrArg
        (rationalRelativeIdeleClassToDirectLimit N) hfixed
    _ = rationalIntermediateIdeleClassToDirectLimit K
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) d) :=
      by
        convert
          (rationalIntermediateIdeleClassToDirectLimit_baseChange K d).symm
            using 1
        simp only [N, rationalNormalClosure]
        congr 4
    _ = rationalIntermediateIdeleClassToDirectLimit K c := by
      rw [hd]

/-- Additive idele classes map into the fixed subgroup of the rational
idele-class representation. -/
theorem rationalIntermediateIdeleClassToDirectLimit_mem_fixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : Additive (IdeleClassGroup K)) :
    MonoidHom.toAdditive
        (rationalIntermediateIdeleClassToDirectLimit K) c ∈
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K) := by
  change
    (show rationalIdeleClassRepresentation from
      MonoidHom.toAdditive
        (rationalIntermediateIdeleClassToDirectLimit K) c) ∈
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
  rw [KummerTheory.mem_ambientFixedAddSubgroup_iff]
  intro σ
  change
    Additive.ofMul
        (σ.1 •
          rationalIntermediateIdeleClassToDirectLimit K
            (Additive.toMul c)) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit K
          (Additive.toMul c))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_fixed
      K (Additive.toMul c) σ.1 σ.2)

/-- The canonical additive homomorphism from the idele class group of a
finite rational intermediate field to the corresponding fixed subgroup. -/
noncomputable def rationalIntermediateIdeleClassToFixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Additive (IdeleClassGroup K) →+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K) :=
  (MonoidHom.toAdditive
      (rationalIntermediateIdeleClassToDirectLimit K)).codRestrict
    (KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ) K))
    (rationalIntermediateIdeleClassToDirectLimit_mem_fixed K)

/-- The canonical map from a finite rational idele class group to the
corresponding fixed subgroup is injective. -/
theorem rationalIntermediateIdeleClassToFixed_injective
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Function.Injective
      (rationalIntermediateIdeleClassToFixed K) := by
  intro a b hab
  have hlim :
      rationalIntermediateIdeleClassToDirectLimit K
          (Additive.toMul a) =
        rationalIntermediateIdeleClassToDirectLimit K
          (Additive.toMul b) := by
    exact congrArg
      (fun z :
          KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation
            (RamificationTheory.closedFixingSubgroup
              ℚ (SeparableClosure ℚ) K) =>
        Additive.toMul
          (z.1 : (rationalIdeleClassRepresentation).V))
      hab
  have hnormal :
      rationalIntermediateIdeleClassToNormalClosure K
          (Additive.toMul a) =
        rationalIntermediateIdeleClassToNormalClosure K
          (Additive.toMul b) :=
    (rationalRelativeIdeleClassToDirectLimit_injective
      (rationalNormalClosure K)) hlim
  have hrelative :
      (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K)).symm (Additive.toMul a) =
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K)).symm (Additive.toMul b) :=
    (rationalRelativeIdeleClassEmbedding_injective
      (IntermediateField.le_normalClosure K)) hnormal
  apply Additive.toMul.injective
  exact
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := K)).symm.injective hrelative

/-- The canonical map from a finite rational idele class group to the
corresponding fixed subgroup is surjective. -/
theorem rationalIntermediateIdeleClassToFixed_surjective
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Function.Surjective
      (rationalIntermediateIdeleClassToFixed K) := by
  intro x
  let z : rationalIdeleClassDirectLimit :=
    Additive.toMul
      (x.1 : (rationalIdeleClassRepresentation).V)
  have hz_fixed
      (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (hσ : σ ∈ K.fixingSubgroup) :
      σ • z = z := by
    have hfixed := x.2 ⟨σ, hσ⟩
    change Additive.ofMul (σ • z) = Additive.ofMul z at hfixed
    exact Additive.ofMul.injective hfixed
  obtain ⟨q, hqz⟩ :=
    rationalDirectLimit_fixed_exists_ideleClass
      K z hz_fixed
  refine ⟨Additive.ofMul q, ?_⟩
  apply Subtype.ext
  change
    (show rationalIdeleClassRepresentation from
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit K q)) =
      x.1
  rw [hqz]
  exact
    ofMul_toMul
      (x.1 : Additive rationalIdeleClassDirectLimit)

/-- The subgroup of the absolute idele-class direct limit fixed by the
absolute Galois group over a finite rational intermediate field is
exactly that field's actual idele class group. -/
noncomputable def rationalIdeleClassEquivFixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Additive (IdeleClassGroup K) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K) :=
  AddEquiv.ofBijective
    (rationalIntermediateIdeleClassToFixed K)
    ⟨rationalIntermediateIdeleClassToFixed_injective K,
      rationalIntermediateIdeleClassToFixed_surjective K⟩

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitAbstractFixedField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Abstract fixed fields in the rational idele-class representation

Fixed-point comparisons for finite-index closed subgroups and their actual
abstract fixed fields.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open CyclicCohomology

/-- The ordinary rational idele class group is the fixed part at the
distinguished base subgroup.  This is `rationalIdeleClassEquivFixed` at
the bottom intermediate field, transported along mathlib's canonical
`ℚ ≃ₐ[ℚ] ⊥` equivalence and the identity
`Gal(ℚ̄/⊥) = baseField`. -/
noncomputable def rationalIdeleClassEquivBaseFixed :
    Additive (IdeleClassGroup ℚ) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) := by
  let B := (⊥ :
    IntermediateField ℚ (SeparableClosure ℚ))
  letI : FiniteDimensional ℚ B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm.toLinearEquiv.finiteDimensional
  letI : NumberField B :=
    NumberField.of_module_finite ℚ B
  let e : ℚ ≃ₐ[ℚ] B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm
  let hB :
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) B =
        baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    LocalClassFieldTheory.closedFixingSubgroup_bot_eq_baseField
      ℚ (SeparableClosure ℚ)
  exact
    (MulEquiv.toAdditive
      (ideleClassCongr e)).trans
        ((rationalIdeleClassEquivFixed B).trans
          (AddEquiv.addSubgroupCongr
            (congrArg
              (KummerTheory.ambientFixedAddSubgroup
                rationalIdeleClassRepresentation)
              hB)))

/-- Scalar extension between finite rational intermediate fields becomes
the literal inclusion between their fixed parts in the absolute
idele-class representation. -/
theorem rationalIdeleClassEquivFixed_extension_coe
    {F E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ F] [FiniteDimensional ℚ E]
    (hFE : F ≤ E)
    (c : RelativeIdeleGroup.ClassGroup ℚ F) :
    (rationalIdeleClassEquivFixed E
        (Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
              (IntermediateField.inclusion hFE) c)))).1 =
      (rationalIdeleClassEquivFixed F
        (Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))).1 := by
  change
    Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
              (IntermediateField.inclusion hFE) c))) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit F
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_extension hFE c)

/-- The distinguished base fixed-part equivalence sends an ordinary
rational idele class to its diagonal class at every finite Galois level
of the absolute direct limit. -/
theorem rationalIdeleClassEquivBaseFixed_coe
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    (c : IdeleClassGroup ℚ) :
    (rationalIdeleClassEquivBaseFixed
        (Additive.ofMul c)).1 =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit E
          (RelativeIdeleGroup.classInclusion ℚ E c)) := by
  let B := (⊥ :
    IntermediateField ℚ (SeparableClosure ℚ))
  let : FiniteDimensional ℚ B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm.toLinearEquiv.finiteDimensional
  let : NumberField B :=
    NumberField.of_module_finite ℚ B
  let e : ℚ ≃ₐ[ℚ] B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm
  let hBE :
      B ≤ (E : IntermediateField ℚ (SeparableClosure ℚ)) :=
    bot_le
  let cB : RelativeIdeleGroup.ClassGroup ℚ B :=
    RelativeIdeleGroup.classInclusion ℚ B c
  have hbaseChange :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := B) cB =
        ideleClassCongr e c := by
    calc
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := B) cB =
          ideleClassExtension ℚ B c := by
        simpa only [cB] using
          (_root_.relativeIdeleClassBaseChangeMulEquiv_classInclusion
            (K := ℚ) (L := B) c)
      _ = ideleClassCongr e c :=
        DFunLike.congr_fun
          (rationalIdeleClassExtension_eq_ideleClassCongr e) c
  have hclassEmbedding :
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
          (IntermediateField.inclusion hBE) cB =
        RelativeIdeleGroup.classInclusion ℚ E c := by
    simpa only [cB] using
      (rationalRelativeIdeleClassEmbedding_classInclusion hBE c)
  have h0 :
      (rationalIdeleClassEquivBaseFixed (Additive.ofMul c)).1 =
        (rationalIdeleClassEquivFixed B
          (Additive.ofMul (ideleClassCongr e c))).1 := by
    rfl
  have h1 :
      (rationalIdeleClassEquivFixed B
          (Additive.ofMul (ideleClassCongr e c))).1 =
        (rationalIdeleClassEquivFixed B
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := B) cB))).1 :=
    congrArg
      (fun x : IdeleClassGroup B =>
        (rationalIdeleClassEquivFixed B (Additive.ofMul x)).1)
      hbaseChange.symm
  have h2 :
      (rationalIdeleClassEquivFixed B
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := B) cB))).1 =
        (rationalIdeleClassEquivFixed E
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
                (IntermediateField.inclusion hBE) cB)))).1 :=
    (rationalIdeleClassEquivFixed_extension_coe hBE cB).symm
  have h3 :
      (rationalIdeleClassEquivFixed E
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
                (IntermediateField.inclusion hBE) cB)))).1 =
        Additive.ofMul
          (rationalIntermediateIdeleClassToDirectLimit E
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classInclusion ℚ E c))) := by
    change
      Additive.ofMul
          (rationalIntermediateIdeleClassToDirectLimit E
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
                (IntermediateField.inclusion hBE) cB))) = _
    rw [hclassEmbedding]
  have h4 :
      Additive.ofMul
          (rationalIntermediateIdeleClassToDirectLimit E
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classInclusion ℚ E c))) =
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit E
            (RelativeIdeleGroup.classInclusion ℚ E c)) :=
    congrArg Additive.ofMul
      (rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
        E (RelativeIdeleGroup.classInclusion ℚ E c))
  exact Eq.trans h0 (Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4)))

 noncomputable instance
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hfinite
  exact
    NumberField.of_module_finite ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K)

/-- The actual idele class group of the fixed field represented by a
finite-index closed subgroup is the corresponding fixed part of the
rational absolute idele-class representation.  This is the closed-subgroup
endpoint of `rationalIdeleClassEquivFixed`. -/
noncomputable def rationalAbstractFixedFieldIdeleClassEquivFixed
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    Additive
        (IdeleClassGroup
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) K)) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K := by
  letI : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hfinite
  have hclosed :
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) K) =
        K :=
    LocalClassFieldTheory.closedFixingSubgroup_abstractFixedField_eq
      ℚ (SeparableClosure ℚ) K
  exact
    (rationalIdeleClassEquivFixed
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K)).trans
      (AddEquiv.addSubgroupCongr
        (congrArg
          (KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation)
          hclosed))

/-- The closed-subgroup fixed-field endpoint has the same underlying
direct-limit class as the intermediate-field comparison from which it is
transported. -/
@[simp]
theorem rationalAbstractFixedFieldIdeleClassEquivFixed_coe
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) K))) :
    (rationalAbstractFixedFieldIdeleClassEquivFixed K c).1 =
      (rationalIdeleClassEquivFixed
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) K) c).1 := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hfinite
  rfl

/-- The relative abstract fixed-field idele class group, identified with
the fixed part at the upper closed subgroup when finite dimensionality is
already available. -/
noncomputable def
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK)]
    [NumberField
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK)] :
    Additive
        (IdeleClassGroup
          (LocalClassFieldTheory.abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) hLK)) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L := by
  let E :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let hclosed :
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) (E.restrictScalars ℚ) =
        L := by
    change
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) L) =
        L
    exact
      LocalClassFieldTheory.closedFixingSubgroup_abstractFixedField_eq
        ℚ (SeparableClosure ℚ) L
  exact
    (rationalIdeleClassEquivFixed
      (E.restrictScalars ℚ)).trans
      (AddEquiv.addSubgroupCongr
        (congrArg
          (KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation)
          hclosed))

end Reciprocity
end GlobalClassFieldTheory

end

end
