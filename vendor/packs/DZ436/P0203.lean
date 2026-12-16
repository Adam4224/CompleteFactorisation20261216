-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.Galois.Abelian
public import DZ436.P0201
public import DZ436.P0196
public import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section

-- Begin source: ClassFieldTheory.Algebra.AbelianGaloisEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Abelian Galois extensions under equivalent field presentations

Compatible equivalences of the base and extension fields identify their
Galois automorphisms and preserve the abelian Galois property. These results
use only Mathlib's algebra and Galois APIs; they do not depend on local class
field theory or ramification.
-/

noncomputable section

namespace ClassFieldTheory

/-- Abelian Galois extensions remain abelian Galois after compatible ring
equivalences on both the base and extension fields. -/
theorem isAbelianGalois_of_equiv_equiv
    {K L M N : Type*}
    [Field K] [Field L] [Algebra K L] [IsAbelianGalois K L]
    [Field M] [Field N] [Algebra M N]
    (f : K ≃+* M) (g : L ≃+* N)
    (hcomp : (algebraMap M N).comp f.toRingHom =
      g.toRingHom.comp (algebraMap K L)) :
    IsAbelianGalois M N := by
  let : IsGalois M N := IsGalois.of_equiv_equiv (f := f) (g := g) hcomp
  have hbase (x : K) :
      g (algebraMap K L x) = algebraMap M N (f x) := by
    exact congrArg (fun h : K →+* N => h x) hcomp.symm
  let transport (σ : Gal(N/M)) : Gal(L/K) :=
    AlgEquiv.ofRingEquiv
      (f := (g.trans σ.toRingEquiv).trans g.symm) (by
        intro x
        apply g.injective
        simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
        rw [hbase]
        change σ (algebraMap M N (f x)) = algebraMap M N (f x)
        exact σ.commutes (f x))
  have htransport_mul (σ τ : Gal(N/M)) :
      transport (σ * τ) = transport σ * transport τ := by
    ext x
    simp only [transport, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply,
      AlgEquiv.mul_apply, RingEquiv.apply_symm_apply]
    congr 1
  have htransport_injective : Function.Injective transport := by
    intro σ τ h
    ext x
    have hx := congrArg (fun e : Gal(L/K) => e (g.symm x)) h
    have hx' := congrArg g hx
    change σ.toRingEquiv x = τ.toRingEquiv x
    simpa only [transport,
      AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply,
      RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] using hx'
  let : IsMulCommutative Gal(N/M) :=
    .of_comm fun σ τ => htransport_injective (by
      calc
        transport (σ * τ) = transport σ * transport τ := htransport_mul σ τ
        _ = transport τ * transport σ := mul_comm' _ _
        _ = transport (τ * σ) := (htransport_mul τ σ).symm)
  exact { }

/-- Compatible equivalences of field extensions identify their Galois
automorphisms by conjugation. -/
noncomputable def galEquiv_of_equiv_equiv
    {K L M N : Type*}
    [Field K] [Field L] [Algebra K L]
    [Field M] [Field N] [Algebra M N]
    (f : K ≃+* M) (g : L ≃+* N)
    (hcomp : (algebraMap M N).comp f.toRingHom =
      g.toRingHom.comp (algebraMap K L)) :
    Gal(N/M) ≃ Gal(L/K) := by
  have hbase (x : K) :
      g (algebraMap K L x) = algebraMap M N (f x) :=
    congrArg (fun h : K →+* N => h x) hcomp.symm
  have hbase' (x : M) :
      g.symm (algebraMap M N x) = algebraMap K L (f.symm x) := by
    apply g.injective
    rw [g.apply_symm_apply, hbase, f.apply_symm_apply]
  let forward (σ : Gal(N/M)) : Gal(L/K) :=
    AlgEquiv.ofRingEquiv
      (f := (g.trans σ.toRingEquiv).trans g.symm) (by
        intro x
        apply g.injective
        simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
        rw [hbase]
        change σ (algebraMap M N (f x)) = algebraMap M N (f x)
        exact σ.commutes (f x))
  let backward (τ : Gal(L/K)) : Gal(N/M) :=
    AlgEquiv.ofRingEquiv
      (f := (g.symm.trans τ.toRingEquiv).trans g) (by
        intro x
        apply g.symm.injective
        simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
        rw [hbase']
        change τ (algebraMap K L (f.symm x)) = algebraMap K L (f.symm x)
        exact τ.commutes (f.symm x))
  refine {
    toFun := forward
    invFun := backward
    left_inv := ?_
    right_inv := ?_ }
  · intro σ
    ext x
    simp [forward, backward, AlgEquiv.ofRingEquiv_apply]
  · intro τ
    ext x
    simp [forward, backward, AlgEquiv.ofRingEquiv_apply]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkFiniteAbelianFields
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite abelian intermediate fields under a small change of base

The intermediate field itself is unchanged as a subfield of the original
separable closure.  Its finite-dimensional and abelian Galois properties are
transported along the base-field equivalence.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The same underlying intermediate field, now considered over `Shrink K`. -/
def shrinkIntermediateFieldRingEquiv
    (E : IntermediateField K (SeparableClosure K)) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    E ≃+* shrinkIntermediateField K E := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  exact RingEquiv.refl E

/-- The base-field and intermediate-field equivalences commute with their
algebra embeddings. -/
theorem shrinkIntermediateFieldRingEquiv_commutes
    (E : IntermediateField K (SeparableClosure K)) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    (algebraMap (Shrink.{0} K) (shrinkIntermediateField K E)).comp
        (Shrink.ringEquiv K).symm.toRingHom =
      (shrinkIntermediateFieldRingEquiv K E).toRingHom.comp
        (algebraMap K E) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  ext x
  have hAlg (a : Shrink.{0} K) :
      algebraMap (Shrink.{0} K) (SeparableClosure K) a =
        algebraMap K (SeparableClosure K) (Shrink.ringEquiv K a) := by
    rfl
  have hbase :
      algebraMap (Shrink.{0} K) (SeparableClosure K)
          ((Shrink.ringEquiv K).symm x) =
        algebraMap K (SeparableClosure K) x := by
    rw [hAlg]
    simp
  have hfield :
      algebraMap K (SeparableClosure K) x =
        ((algebraMap K E x : E) : SeparableClosure K) :=
    (IntermediateField.coe_algebraMap_apply E x).symm
  exact congrArg (fun y : SeparableClosure K => (y : AlgebraicClosure K))
    (hbase.trans hfield)

/-- Finite-dimensionality is invariant under the base-field equivalence. -/
theorem shrinkIntermediateField_finiteDimensional
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    FiniteDimensional (Shrink.{0} K) (shrinkIntermediateField K E.1) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  let : FiniteDimensional K E.1 := E.2.1
  exact Module.Finite.of_equiv_equiv
    (Shrink.ringEquiv K).symm (shrinkIntermediateFieldRingEquiv K E.1)
    (shrinkIntermediateFieldRingEquiv_commutes K E.1)

/-- The abelian Galois property is invariant under the base-field
equivalence. -/
theorem shrinkIntermediateField_isAbelianGalois
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    IsAbelianGalois (Shrink.{0} K) (shrinkIntermediateField K E.1) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  let : IsAbelianGalois K E.1 := E.2.2
  exact ClassFieldTheory.isAbelianGalois_of_equiv_equiv
    (Shrink.ringEquiv K).symm (shrinkIntermediateFieldRingEquiv K E.1)
    (shrinkIntermediateFieldRingEquiv_commutes K E.1)

end LocalFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.UnshrinkFiniteAbelianFields
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Returning finite abelian intermediate fields from the small base

The converse to the small-base transport: an intermediate field over
`Shrink K` in the original separable closure remains finite abelian over `K`.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The same underlying field after undoing the small base change. -/
def unshrinkIntermediateFieldRingEquiv :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    (F : IntermediateField (Shrink.{0} K) (SeparableClosure K)) →
      F ≃+* unshrinkIntermediateField K F := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  intro F
  exact RingEquiv.refl F

/-- The inverse intermediate-field equivalence commutes with the base-field
embeddings. -/
theorem unshrinkIntermediateFieldRingEquiv_commutes :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    ∀ F : IntermediateField (Shrink.{0} K) (SeparableClosure K),
      (algebraMap K (unshrinkIntermediateField K F)).comp
          (Shrink.ringEquiv K).toRingHom =
        (unshrinkIntermediateFieldRingEquiv K F).toRingHom.comp
          (algebraMap (Shrink.{0} K) F) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  intro F
  ext x
  have hbase :
      algebraMap K (SeparableClosure K) (Shrink.ringEquiv K x) =
        algebraMap (Shrink.{0} K) (SeparableClosure K) x := by
    rfl
  have hfieldK :
      ((algebraMap K (unshrinkIntermediateField K F)
        (Shrink.ringEquiv K x) : unshrinkIntermediateField K F) :
          SeparableClosure K) =
        algebraMap K (SeparableClosure K) (Shrink.ringEquiv K x) :=
    IntermediateField.coe_algebraMap_apply (unshrinkIntermediateField K F) _
  have hfieldS :
      algebraMap (Shrink.{0} K) (SeparableClosure K) x =
        ((algebraMap (Shrink.{0} K) F x : F) : SeparableClosure K) :=
    (IntermediateField.coe_algebraMap_apply F x).symm
  exact congrArg (fun y : SeparableClosure K => (y : AlgebraicClosure K))
    (hfieldK.trans (hbase.trans hfieldS))

/-- Finite-dimensionality is preserved when returning to `K`. -/
theorem unshrinkIntermediateField_finiteDimensional :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    ∀ F : IntermediateField (Shrink.{0} K) (SeparableClosure K),
      FiniteDimensional (Shrink.{0} K) F →
        FiniteDimensional K (unshrinkIntermediateField K F) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  intro F hF
  let : FiniteDimensional (Shrink.{0} K) F := hF
  exact Module.Finite.of_equiv_equiv
    (Shrink.ringEquiv K) (unshrinkIntermediateFieldRingEquiv K F)
    (unshrinkIntermediateFieldRingEquiv_commutes K F)

/-- The abelian Galois property is preserved when returning to `K`. -/
theorem unshrinkIntermediateField_isAbelianGalois :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    ∀ F : IntermediateField (Shrink.{0} K) (SeparableClosure K),
      IsAbelianGalois (Shrink.{0} K) F →
        IsAbelianGalois K (unshrinkIntermediateField K F) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  intro F hF
  let : IsAbelianGalois (Shrink.{0} K) F := hF
  exact ClassFieldTheory.isAbelianGalois_of_equiv_equiv
    (Shrink.ringEquiv K) (unshrinkIntermediateFieldRingEquiv K F)
    (unshrinkIntermediateFieldRingEquiv_commutes K F)

end LocalFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkFiniteAbelianNorms
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norm subgroups under a small change of local base field

The field norm from an intermediate field is unchanged after re-expressing
that intermediate field over the equivalent small base field.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The norm subgroup attached to an intermediate field is carried to the
norm subgroup of the same field viewed over `Shrink K`. -/
theorem shrinkIntermediateField_normSubgroup_map
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    letI : FiniteDimensional (Shrink.{0} K) (shrinkIntermediateField K E.1) :=
      shrinkIntermediateField_finiteDimensional K E
    (E.normSubgroup).map
        (Units.mapEquiv (Shrink.ringEquiv K).symm.toMulEquiv).toMonoidHom =
      ClassFieldTheory.fieldNormSubgroup (Shrink.{0} K)
        (shrinkIntermediateField K E.1) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  let : FiniteDimensional (Shrink.{0} K) (shrinkIntermediateField K E.1) :=
    shrinkIntermediateField_finiteDimensional K E
  change (ClassFieldTheory.fieldNormSubgroup K E.1).map
      (Units.mapEquiv (Shrink.ringEquiv K).symm.toMulEquiv).toMonoidHom =
    ClassFieldTheory.fieldNormSubgroup (Shrink.{0} K)
      (shrinkIntermediateField K E.1)
  exact ClassFieldTheory.fieldNormSubgroup_map_ringEquiv
    (Shrink.ringEquiv K).symm
    (shrinkIntermediateFieldRingEquiv K E.1)
    (shrinkIntermediateFieldRingEquiv_commutes K E.1)

end LocalFieldTheory

end

end

-- Begin source: ClassFieldTheory.Algebra.IntermediateFieldAlgEquivOrderIso
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Intermediate fields under an algebra equivalence

An algebra equivalence of ambient fields induces an order equivalence of
their intermediate-field lattices.  This is the ambient-change step used for
Mathlib's chosen separable closures.
-/

noncomputable section

namespace ClassFieldTheory

universe u v w

variable {F : Type u} {L : Type v} {L' : Type w}
  [Field F] [Field L] [Field L'] [Algebra F L] [Algebra F L']

/-- Map intermediate fields along an algebra equivalence of ambient fields. -/
def intermediateFieldAlgEquivOrderIso (e : L ≃ₐ[F] L') :
    IntermediateField F L ≃o IntermediateField F L' where
  toEquiv := {
    toFun := fun E => E.map e.toAlgHom
    invFun := fun E => E.map e.symm.toAlgHom
    left_inv := by
      intro E
      apply SetLike.coe_injective
      change e.symm '' (e '' (E : Set L)) = E
      ext x
      simp
    right_inv := by
      intro E
      apply SetLike.coe_injective
      change e '' (e.symm '' (E : Set L')) = E
      ext x
      simp
  }
  map_rel_iff' := by
    intro E G
    change e '' (E : Set L) ⊆ e '' (G : Set L) ↔ (E : Set L) ⊆ G
    exact Set.image_subset_image_iff e.injective

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Algebra.FiniteAbelianIntermediateFieldAlgEquiv
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite abelian intermediate fields under an ambient algebra equivalence

An algebra equivalence of ambient fields transports finite-dimensionality and
the abelian Galois property of every intermediate field.
-/

noncomputable section

namespace ClassFieldTheory

universe u v w

variable {F : Type u} {L : Type v} {L' : Type w}
  [Field F] [Field L] [Field L'] [Algebra F L] [Algebra F L']
  (e : L ≃ₐ[F] L') (E : IntermediateField F L)

/-- The equivalence of intermediate fields commutes with their base-field
embeddings. -/
theorem intermediateFieldMap_commutes :
    (algebraMap F (E.map e.toAlgHom)).comp (RingEquiv.refl F).toRingHom =
      (IntermediateField.intermediateFieldMap e E).toRingHom.comp
        (algebraMap F E) := by
  ext x
  simp

/-- Mapping an intermediate field through an ambient algebra equivalence
preserves its finite-dimensionality. -/
theorem finiteDimensional_intermediateField_map_algEquiv
    [FiniteDimensional F E] :
    FiniteDimensional F (E.map e.toAlgHom) := by
  exact Module.Finite.of_equiv_equiv
    (RingEquiv.refl F) (IntermediateField.intermediateFieldMap e E).toRingEquiv
    (intermediateFieldMap_commutes e E)

/-- Mapping an intermediate field through an ambient algebra equivalence
preserves its abelian Galois property. -/
theorem isAbelianGalois_intermediateField_map_algEquiv
    [IsAbelianGalois F E] :
    IsAbelianGalois F (E.map e.toAlgHom) := by
  exact isAbelianGalois_of_equiv_equiv
    (RingEquiv.refl F) (IntermediateField.intermediateFieldMap e E).toRingEquiv
    (intermediateFieldMap_commutes e E)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Algebra.All
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
Aggregate of the modules and subdirectories in ClassFieldTheory.Algebra.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkChosenFiniteAbelianFields
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite abelian fields in the chosen small-base separable closure

The base equivalence and the equivalence between the two chosen separable
closures together transport finite abelian intermediate fields, preserving
their inclusion order.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The underlying intermediate-field order equivalence, before imposing
finite-dimensional and abelian Galois conditions. -/
def shrinkChosenIntermediateFieldOrderIso :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    IntermediateField K (SeparableClosure K) ≃o
      IntermediateField (Shrink.{0} K) (SeparableClosure (Shrink.{0} K)) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  exact (shrinkIntermediateFieldOrderIso K).trans
    (ClassFieldTheory.intermediateFieldAlgEquivOrderIso
      (shrinkSeparableClosureEquiv K).symm)

/-- Move a finite abelian intermediate field of the chosen closure of `K`
to the chosen closure of `Shrink K`. -/
def shrinkChosenFiniteAbelianField
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    ClassFieldTheory.FiniteAbelianLocalExtension (Shrink.{0} K) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  let M := shrinkIntermediateField K E.1
  let c := shrinkSeparableClosureEquiv K
  let : FiniteDimensional (Shrink.{0} K) M :=
    shrinkIntermediateField_finiteDimensional K E
  let : IsAbelianGalois (Shrink.{0} K) M :=
    shrinkIntermediateField_isAbelianGalois K E
  exact ⟨M.map c.symm.toAlgHom,
    ClassFieldTheory.finiteDimensional_intermediateField_map_algEquiv c.symm M,
    ClassFieldTheory.isAbelianGalois_intermediateField_map_algEquiv c.symm M⟩

/-- Undo the chosen-closure and small-base transports. -/
def unshrinkChosenFiniteAbelianField :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    ClassFieldTheory.FiniteAbelianLocalExtension (Shrink.{0} K) →
      ClassFieldTheory.FiniteAbelianLocalExtension K := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  intro F
  let c := shrinkSeparableClosureEquiv K
  let M := F.1.map c.toAlgHom
  let : FiniteDimensional (Shrink.{0} K) F.1 := F.2.1
  let : IsAbelianGalois (Shrink.{0} K) F.1 := F.2.2
  let : FiniteDimensional (Shrink.{0} K) M :=
    ClassFieldTheory.finiteDimensional_intermediateField_map_algEquiv c F.1
  let : IsAbelianGalois (Shrink.{0} K) M :=
    ClassFieldTheory.isAbelianGalois_intermediateField_map_algEquiv c F.1
  exact ⟨unshrinkIntermediateField K M,
    unshrinkIntermediateField_finiteDimensional K M inferInstance,
    unshrinkIntermediateField_isAbelianGalois K M inferInstance⟩

/-- The finite abelian fields in both chosen separable closures are
order-isomorphic. -/
def shrinkChosenFiniteAbelianOrderIso :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    ClassFieldTheory.FiniteAbelianLocalExtension K ≃o
      ClassFieldTheory.FiniteAbelianLocalExtension (Shrink.{0} K) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  exact {
    toEquiv := {
      toFun := shrinkChosenFiniteAbelianField K
      invFun := unshrinkChosenFiniteAbelianField K
      left_inv := by
        intro E
        apply Subtype.ext
        exact (shrinkChosenIntermediateFieldOrderIso K).symm_apply_apply E.1
      right_inv := by
        intro E
        apply Subtype.ext
        exact (shrinkChosenIntermediateFieldOrderIso K).apply_symm_apply E.1
    }
    map_rel_iff' := by
      intro E F
      exact (shrinkChosenIntermediateFieldOrderIso K).le_iff_le
  }

end LocalFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkChosenFiniteAbelianNorms
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Actual norm subgroups in the chosen small-base separable closure

The finite-abelian-field order equivalence carries the actual field-norm
subgroup, not merely an abstract subgroup assigned by a classification.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The two-step finite-field transport preserves the actual field-norm
subgroup after identifying the multiplicative groups of `K` and `Shrink K`. -/
theorem shrinkChosenFiniteAbelian_normSubgroup_map
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    (E.normSubgroup).map
        (Units.mapEquiv (Shrink.ringEquiv K).symm.toMulEquiv).toMonoidHom =
      (shrinkChosenFiniteAbelianField K E).normSubgroup := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  let M := shrinkIntermediateField K E.1
  let c := shrinkSeparableClosureEquiv K
  let : FiniteDimensional (Shrink.{0} K) M :=
    shrinkIntermediateField_finiteDimensional K E
  let : FiniteDimensional (Shrink.{0} K) (M.map c.symm.toAlgHom) :=
    ClassFieldTheory.finiteDimensional_intermediateField_map_algEquiv c.symm M
  change (ClassFieldTheory.fieldNormSubgroup K E.1).map
      (Units.mapEquiv (Shrink.ringEquiv K).symm.toMulEquiv).toMonoidHom =
    ClassFieldTheory.fieldNormSubgroup (Shrink.{0} K)
      (M.map c.symm.toAlgHom)
  calc
    _ = ClassFieldTheory.fieldNormSubgroup (Shrink.{0} K) M :=
      shrinkIntermediateField_normSubgroup_map K E
    _ = ClassFieldTheory.fieldNormSubgroup (Shrink.{0} K)
        (M.map c.symm.toAlgHom) := by
          have h := ClassFieldTheory.fieldNormSubgroup_map_ringEquiv
            (RingEquiv.refl (Shrink.{0} K))
            (IntermediateField.intermediateFieldMap c.symm M).toRingEquiv
            (ClassFieldTheory.intermediateFieldMap_commutes c.symm M)
          have hmapid :
              (Units.mapEquiv
                (RingEquiv.refl (Shrink.{0} K)).toMulEquiv).toMonoidHom =
                MonoidHom.id (Shrink.{0} K)ˣ := by
            ext x
            rfl
          rw [hmapid, Subgroup.map_id] at h
          exact h

end LocalFieldTheory

end

end
