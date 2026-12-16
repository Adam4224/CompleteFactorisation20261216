-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0093
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import DZ436.P0096
public import DZ436.P0087
public import DZ436.P0083
public import DZ436.P0086
public import DZ436.P0034
public import DZ436.P0067
public import DZ436.P0052
public import DZ436.P0050
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
public import DZ436.P0053
public import DZ436.P0072
public import DZ436.P0055
public import DZ436.P0021
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import DZ436.P0027
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.AdicCompletionMap
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The canonical map between adic completions

A finite place above a base finite place determines the continuous
extension of the number-field algebra map to their concrete adic
completions.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

universe u v w

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The canonical map between adic completions at a finite place and a
chosen place above it.  It is obtained by completing the algebra map
between the corresponding valued copies of the number fields. -/
noncomputable def finitePlaceAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    w.adicCompletion K →+* W.1.adicCompletion L := by
  letI : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  exact
    (HeightOneSpectrum.adicCompletion.equiv L W.1).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom
        (algebraMap
          (WithVal (w.valuation K))
          (WithVal (W.1.valuation L)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
          K L w W.1).continuous).comp
        (HeightOneSpectrum.adicCompletion.equiv K w).toRingHom)

/-- On the dense copy of the base field, the canonical map of adic
completions is the original field embedding. -/
theorem finitePlaceAdicCompletionMap_coe
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : K) :
    finitePlaceAdicCompletionMap K L w W
        (x : w.adicCompletion K) =
      (algebraMap K L x : W.1.adicCompletion L) := by
  let : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  change
    HeightOneSpectrum.adicCompletion.ofCompletion
      (UniformSpace.Completion.mapRingHom
        (algebraMap
          (WithVal (w.valuation K))
          (WithVal (W.1.valuation L)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
          K L w W.1).continuous
        (algebraMap K (w.valuation K).Completion x)) =
      _
  congr 1
  change
    UniformSpace.Completion.mapRingHom
        (algebraMap
          (WithVal (w.valuation K))
          (WithVal (W.1.valuation L)))
        (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
          K L w W.1).continuous
        ((WithVal.equiv (w.valuation K)).symm x :
          (w.valuation K).Completion) =
      ((algebraMap
        (WithVal (w.valuation K))
        (WithVal (W.1.valuation L)))
        ((WithVal.equiv (w.valuation K)).symm x) :
          (W.1.valuation L).Completion)
  rw [UniformSpace.Completion.mapRingHom_coe]

/-- The canonical map of adic completions is compatible with the original
number-field tower. -/
theorem finitePlaceAdicCompletionMap_isScalarTower
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    letI : Algebra (w.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L w W).toAlgebra
    IsScalarTower K (w.adicCompletion K) (W.1.adicCompletion L) := by
  let : Algebra (w.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L w W).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change
    (algebraMap K (W.1.adicCompletion L)) x =
      finitePlaceAdicCompletionMap K L w W
        (x : w.adicCompletion K)
  rw [finitePlaceAdicCompletionMap_coe K L w W x]
  exact IsScalarTower.algebraMap_apply K L (W.1.adicCompletion L) x

/-- The canonical map between the two adic completions is continuous. -/
theorem finitePlaceAdicCompletionMap_continuous
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    Continuous (finitePlaceAdicCompletionMap K L w W) := by
  let : W.1.asIdeal.LiesOver w.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  unfold finitePlaceAdicCompletionMap
  exact
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L W.1).comp
      (UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion K w))

/-- The canonical map on a finite-place adic completion induced by the
identity field extension is the identity map. -/
@[simp]
theorem finitePlaceAdicCompletionMap_self_apply
    (W : HeightOneSpectrum (𝓞 K))
    (x : W.adicCompletion K) :
    finitePlaceAdicCompletionMap K K W
        ⟨W, finitePlaceBelow_self W⟩ x =
      x := by
  let P : (W.valuation K).Completion → Prop := fun y =>
    finitePlaceAdicCompletionMap K K W
        ⟨W, finitePlaceBelow_self W⟩
        (HeightOneSpectrum.adicCompletion.ofCompletion y) =
      HeightOneSpectrum.adicCompletion.ofCompletion y
  change P x.toCompletion
  refine UniformSpace.Completion.induction_on
    (α := WithVal (W.valuation K)) x.toCompletion ?_ ?_
  · exact isClosed_eq
      ((finitePlaceAdicCompletionMap_continuous
        K K W ⟨W, finitePlaceBelow_self W⟩).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K W))
      (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K W)
  · intro r
    let k : K := WithVal.equiv (W.valuation K) r
    change
      finitePlaceAdicCompletionMap K K W
          ⟨W, finitePlaceBelow_self W⟩
          (k : W.adicCompletion K) =
        (k : W.adicCompletion K)
    rw [finitePlaceAdicCompletionMap_coe
      K K W ⟨W, finitePlaceBelow_self W⟩ k]
    simp

/-- Canonical maps between concrete adic completions compose in a
number-field tower. -/
theorem finitePlaceAdicCompletionMap_comp
    {M : Type w}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    (vK : HeightOneSpectrum (𝓞 K))
    (vM : HeightOneSpectrum (𝓞 M))
    (vL : HeightOneSpectrum (𝓞 L))
    (hMK : finitePlaceBelow (K := K) vM = vK)
    (hLM : finitePlaceBelow (K := M) vL = vM)
    (hLK : finitePlaceBelow (K := K) vL = vK)
    (x : vK.adicCompletion K) :
    finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
        (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩ x) =
      finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩ x := by
  let P : (vK.valuation K).Completion → Prop := fun y =>
    finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
        (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩
          (HeightOneSpectrum.adicCompletion.ofCompletion y)) =
      finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩
        (HeightOneSpectrum.adicCompletion.ofCompletion y)
  change P x.toCompletion
  refine UniformSpace.Completion.induction_on
    (α := WithVal (vK.valuation K)) x.toCompletion ?_ ?_
  · exact isClosed_eq
      ((finitePlaceAdicCompletionMap_continuous
          M L vM ⟨vL, hLM⟩).comp
        ((finitePlaceAdicCompletionMap_continuous
            K M vK ⟨vM, hMK⟩).comp
          (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K vK)))
      ((finitePlaceAdicCompletionMap_continuous
          K L vK ⟨vL, hLK⟩).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K vK))
  · intro r
    let k : K := WithVal.equiv (vK.valuation K) r
    change
      finitePlaceAdicCompletionMap M L vM ⟨vL, hLM⟩
          (finitePlaceAdicCompletionMap K M vK ⟨vM, hMK⟩
            (k : vK.adicCompletion K)) =
        finitePlaceAdicCompletionMap K L vK ⟨vL, hLK⟩
          (k : vK.adicCompletion K)
    rw [finitePlaceAdicCompletionMap_coe
        K M vK ⟨vM, hMK⟩ k,
      finitePlaceAdicCompletionMap_coe
        M L vM ⟨vL, hLM⟩ (algebraMap K M k),
      finitePlaceAdicCompletionMap_coe
        K L vK ⟨vL, hLK⟩ k,
      IsScalarTower.algebraMap_apply K M L]

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.AdicCompletionComparison
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Comparing the exact-extension and concrete adic-completion maps

The completion map attached to an exact extension of a finite-place
absolute value agrees with the canonical map between the concrete adic
completions at the corresponding finite places.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The concrete homomorphism of adic completions associated with an
exact extension of the normalized absolute value. -/
noncomputable def finitePlaceExtensionAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    w.adicCompletion K →+*
      (finitePlaceExtensionCentre
        (K := K) (L := L) w a).adicCompletion L :=
  (finitePlaceExtensionAdicCompletionRingEquiv
      (K := K) (L := L) w a).toRingHom.comp
    ((AbsoluteValue.completionMap
      (HeightOneSpectrum.adicAbv K w) a.1 a.2).comp
      (relativeFinitePlaceCompletionAlgEquiv w).symm.toRingHom)

/-- The exact-extension completion map agrees with the field embedding
on elements of the base number field. -/
theorem finitePlaceExtensionAdicCompletionMap_coe
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : K) :
    finitePlaceExtensionAdicCompletionMap K L w a
        (x : w.adicCompletion K) =
      (algebraMap K L x :
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).adicCompletion L) := by
  have hcomparison :
      (relativeFinitePlaceCompletionAlgEquiv w).symm
          (x : w.adicCompletion K) =
        algebraMap K
          (HeightOneSpectrum.adicAbv K w).Completion x := by
    change
      (relativeFinitePlaceCompletionAlgEquiv w).symm
          (algebraMap K (w.adicCompletion K) x) =
        algebraMap K
          (HeightOneSpectrum.adicAbv K w).Completion x
    exact (relativeFinitePlaceCompletionAlgEquiv w).symm.commutes x
  change
    finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
        (AbsoluteValue.completionMap
          (HeightOneSpectrum.adicAbv K w) a.1 a.2
          ((relativeFinitePlaceCompletionAlgEquiv w).symm
            (x : w.adicCompletion K))) =
      _
  rw [hcomparison,
    AbsoluteValue.completionMap_coe,
    finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
  rfl

/-- The completion map defined using an exact absolute-value extension
is continuous. -/
theorem finitePlaceExtensionAdicCompletionMap_continuous
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    Continuous
      (finitePlaceExtensionAdicCompletionMap K L w a) := by
  have hrelative :
      Isometry (relativeFinitePlaceCompletionAlgEquiv w).symm :=
    AddMonoidHomClass.isometry_of_norm
      (relativeFinitePlaceCompletionAlgEquiv w).symm
      (relativeFinitePlaceCompletionAlgEquiv_symm_norm w)
  exact
    ((relativeFinitePlaceCompletionRingHom_isometry
      (finitePlaceExtensionCentre
        (K := K) (L := L) w a)).continuous.comp
      (finitePlaceExtensionCompletionRingEquiv_continuous
        (K := K) (L := L) w a)).comp
      ((AbsoluteValue.completionMap_isometry
        (HeightOneSpectrum.adicAbv K w) a.1 a.2).continuous.comp
        hrelative.continuous)

/-- The exact-extension construction and the canonical completion of the
field embedding agree.  Equality on the dense copy of `K` is extended by
continuity. -/
theorem finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K) :
    finitePlaceExtensionAdicCompletionMap K L w a x =
      finitePlaceAdicCompletionMap K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a) x := by
  let P : (w.valuation K).Completion → Prop := fun y =>
    finitePlaceExtensionAdicCompletionMap K L w a
        (HeightOneSpectrum.adicCompletion.ofCompletion y) =
      finitePlaceAdicCompletionMap K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a)
        (HeightOneSpectrum.adicCompletion.ofCompletion y)
  change P x.toCompletion
  refine UniformSpace.Completion.induction_on
    (α := WithVal (w.valuation K)) x.toCompletion ?_ ?_
  · change IsClosed
      {y | finitePlaceExtensionAdicCompletionMap K L w a
          (HeightOneSpectrum.adicCompletion.ofCompletion y) =
        finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a)
          (HeightOneSpectrum.adicCompletion.ofCompletion y)}
    exact isClosed_eq
      ((finitePlaceExtensionAdicCompletionMap_continuous K L w a).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w))
      ((finitePlaceAdicCompletionMap_continuous K L w
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a)).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w))
  · intro r
    let k : K := WithVal.equiv (w.valuation K) r
    change
      finitePlaceExtensionAdicCompletionMap K L w a
          (HeightOneSpectrum.adicCompletion.ofCompletion
            (r : (w.valuation K).Completion)) =
        finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a)
          (HeightOneSpectrum.adicCompletion.ofCompletion
            (r : (w.valuation K).Completion))
    change
      finitePlaceExtensionAdicCompletionMap K L w a
          (k : w.adicCompletion K) =
        finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a)
          (k : w.adicCompletion K)
    rw [finitePlaceExtensionAdicCompletionMap_coe,
      finitePlaceAdicCompletionMap_coe]
    change
      (algebraMap K L k :
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).adicCompletion L) =
      (algebraMap K L k :
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).adicCompletion L)
    rfl

/-- The concrete completion at a finite place above `w` is finite over the
concrete completion at `w`, for the canonical completion map. -/
theorem finitePlaceAdicCompletionMap_moduleFinite
    [FiniteDimensional K L]
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w}) :
    letI : Algebra (w.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L w W).toAlgebra
    Module.Finite (w.adicCompletion K) (W.1.adicCompletion L) := by
  classical
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  let vK := HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  let : Algebra
      (w.adicCompletion K)
      ((finitePlaceExtensionEquivAbove
        (K := K) (L := L) w a).1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L w
      (finitePlaceExtensionEquivAbove
        (K := K) (L := L) w a)).toAlgebra
  let : Module
      (w.adicCompletion K)
      ((finitePlaceExtensionEquivAbove
        (K := K) (L := L) w a).1.adicCompletion L) :=
    Algebra.toModule
  let : Algebra (w.adicCompletion K) vK.Completion :=
    (relativeFinitePlaceCompletionAlgEquiv w).symm.toRingHom.toAlgebra
  let : Algebra vK.Completion a.1.Completion :=
    AbsoluteValue.completionAlgebra vK a.1 a.2
  let : Algebra (w.adicCompletion K) a.1.Completion :=
    ((algebraMap vK.Completion a.1.Completion).comp
      (relativeFinitePlaceCompletionAlgEquiv w).symm.toRingHom).toAlgebra
  let : IsScalarTower
      (w.adicCompletion K) vK.Completion a.1.Completion :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite (w.adicCompletion K) vK.Completion :=
    Module.Finite.of_surjective
      (Algebra.linearMap (w.adicCompletion K) vK.Completion)
      (relativeFinitePlaceCompletionAlgEquiv w).symm.surjective
  let : Module.Finite vK.Completion a.1.Completion :=
    completionModuleFinite vK hvK a
  let : Module.Finite (w.adicCompletion K) a.1.Completion :=
    Module.Finite.trans vK.Completion a.1.Completion
  let e :
      a.1.Completion ≃ₐ[w.adicCompletion K]
        (finitePlaceExtensionEquivAbove
          (K := K) (L := L) w a).1.adicCompletion L :=
    { __ :=
        finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) w a
      commutes' := fun x => by
        change
          finitePlaceExtensionAdicCompletionMap K L w a x =
            finitePlaceAdicCompletionMap K L w
              (finitePlaceExtensionEquivAbove
                (K := K) (L := L) w a) x
        exact
          finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
            K L w a x }
  exact Module.Finite.equiv e.toLinearEquiv

/-- The norm of the image under the concrete adic-completion map is
raised to the exact-extension exponent. -/
theorem finitePlaceExtensionAdicCompletionMap_norm
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K) :
    ‖finitePlaceExtensionAdicCompletionMap K L w a x‖ =
      ‖x‖ ^ finitePlaceExtensionExponent
        (K := K) (L := L) w a := by
  change
    ‖finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) w a
        (AbsoluteValue.completionMap
          (HeightOneSpectrum.adicAbv K w) a.1 a.2
          ((relativeFinitePlaceCompletionAlgEquiv w).symm x))‖ =
      _
  rw [
    finitePlaceExtensionAdicCompletionRingEquiv_norm,
    (AbsoluteValue.completionMap_isometry
      (HeightOneSpectrum.adicAbv K w) a.1 a.2).norm_map_of_map_zero
        (map_zero
          (AbsoluteValue.completionMap
            (HeightOneSpectrum.adicAbv K w) a.1 a.2)),
    relativeFinitePlaceCompletionAlgEquiv_symm_norm]

/-- The canonical map between concrete adic completions preserves the
valuation ring, expressed by the norm bound defining its unit ball. -/
theorem finitePlaceAdicCompletionMap_norm_le_one_iff
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : w.adicCompletion K) :
    ‖finitePlaceAdicCompletionMap K L w W x‖ ≤ 1 ↔
      ‖x‖ ≤ 1 := by
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  have hnorm :
      ‖finitePlaceExtensionAdicCompletionMap K L w a x‖ =
        ‖finitePlaceAdicCompletionMap K L w
          (finitePlaceExtensionEquivAbove
            (K := K) (L := L) w a) x‖ :=
    congrArg (fun y => ‖y‖)
      (finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap
        K L w a x)
  rw [← hnorm,
    finitePlaceExtensionAdicCompletionMap_norm]
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow_iff (norm_nonneg x) zero_le_one
      (finitePlaceExtensionExponent_pos
        (K := K) (L := L) w a)

/-- The valuation of the image under the concrete adic-completion map
is multiplied by the ramification index.  This extends the corresponding
formula for elements of `K` to every element of the completion. -/
theorem finitePlaceExtensionAdicCompletionMap_valued
    (w : HeightOneSpectrum (𝓞 K))
    (a : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K) :
    Valued.v (finitePlaceExtensionAdicCompletionMap K L w a x) =
      Valued.v x ^ w.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) w a).asIdeal := by
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) w a
  let : W.asIdeal.LiesOver w.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) w a
  by_cases hx : x = 0
  · subst x
    have he :
        w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        W.asIdeal w.ne_bot
    simp only [map_zero]
    exact (zero_pow he).symm
  obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v x.toCompletion
  let k : K := WithVal.equiv (w.valuation K) r
  have hkval : w.valuation K k = Valued.v x := by
    change Valued.v r = Valued.v x
    rw [← HeightOneSpectrum.adicCompletion.valued_toCompletion]
    exact hr.symm
  have hk : k ≠ 0 := by
    intro hk
    have : Valued.v x = 0 := by
      rw [← hkval, hk, map_zero]
    apply hx
    simpa using this
  let z : w.adicCompletion K := x * (k : w.adicCompletion K)⁻¹
  have hzval : Valued.v z = 1 := by
    simp [z, hkval, hx]
  have hznorm : ‖z‖ = 1 := by
    simp [FinitePlace.norm_def, hzval]
  have hmapznorm :
      ‖finitePlaceExtensionAdicCompletionMap K L w a z‖ = 1 := by
    rw [finitePlaceExtensionAdicCompletionMap_norm, hznorm]
    simp
  have hmapzval :
      Valued.v
        (finitePlaceExtensionAdicCompletionMap K L w a z) = 1 := by
    rw [FinitePlace.norm_def] at hmapznorm
    exact
      (WithZeroMulInt.toNNReal_eq_one_iff
        (Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a z))
        (HeightOneSpectrum.absNorm_ne_zero W)
        (HeightOneSpectrum.one_lt_absNorm_nnreal W).ne').mp
        (NNReal.eq hmapznorm)
  have hkcoe :
      (k : w.adicCompletion K) ≠ 0 := by
    change algebraMap K (w.adicCompletion K) k ≠ 0
    exact (map_ne_zero
      (algebraMap K (w.adicCompletion K))).2 hk
  have hx_factor :
      x = z * (k : w.adicCompletion K) := by
    dsimp [z]
    rw [mul_assoc, inv_mul_cancel₀ hkcoe, mul_one]
  calc
    Valued.v
        (finitePlaceExtensionAdicCompletionMap K L w a x) =
        Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a
            (z * (k : w.adicCompletion K))) := by
          rw [← hx_factor]
    _ = Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a z) *
        Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a
            (k : w.adicCompletion K)) := by
          rw [map_mul, map_mul]
    _ = Valued.v
          (finitePlaceExtensionAdicCompletionMap K L w a
            (k : w.adicCompletion K)) := by
          rw [hmapzval, one_mul]
    _ = W.valuation L (algebraMap K L k) := by
          rw [finitePlaceExtensionAdicCompletionMap_coe,
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    _ = (w.valuation K k) ^
          w.asIdeal.ramificationIdx' W.asIdeal := by
      rw [Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal W.asIdeal w.ne_bot]
      exact (HeightOneSpectrum.valuation_liesOver L w W k).symm
    _ = Valued.v x ^
          w.asIdeal.ramificationIdx' W.asIdeal := by
      rw [hkval]

/-- Under the canonical map to a place above `w`, the completed
valuation is raised to the ramification index. -/
theorem finitePlaceAdicCompletionMap_valued
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      finitePlaceBelow (K := K) W = w})
    (x : w.adicCompletion K) :
    Valued.v (finitePlaceAdicCompletionMap K L w W x) =
      Valued.v x ^ w.asIdeal.ramificationIdx' W.1.asIdeal := by
  obtain ⟨a, rfl⟩ :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) w).surjective W
  rw [←
    finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap]
  exact finitePlaceExtensionAdicCompletionMap_valued K L w a x

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Integer rings in the two finite-place completion models

This file restricts the canonical equivalences between the absolute-value and
adic completion models to their valuation rings.  It also identifies the
residue field of a rational finite-place completion.
-/

open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

/-- Embed global integers into the valuation ring of their finite-place
completion. -/
noncomputable def finitePlaceIntegerToCompletion
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K) →+* 𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] :=
  RingHom.codRestrict
    ((algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v)).comp
      (algebraMap (𝓞 K) K))
    𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] (by
      intro x
      rw [finitePlaceCompletion_mem_integers_iff_norm_le_one]
      change ‖algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v) (x : K)‖ ≤ 1
      rw [← AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.toCompletion_apply,
        AbsoluteValue.Completion.norm_coe]
      change HeightOneSpectrum.adicAbv K v (x : K) ≤ 1
      rw [HeightOneSpectrum.adicAbv_def]
      apply (WithZeroMulInt.toNNReal_le_one_iff
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)).2
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one x)

@[simp]
theorem finitePlaceIntegerToCompletion_coe
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    ((finitePlaceIntegerToCompletion v x :
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]) :
        ChosenFinitePlaceBaseCompletion (K := K) v) =
      algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v) (x : K) :=
  rfl

/-- The comparison with the adic model takes a global element to its
standard finite-place embedding. -/
@[simp]
theorem finitePlaceCompletionRingEquiv_toCompletion
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    finitePlaceCompletionRingEquiv v
        (algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v) x) =
      FinitePlace.embedding v x := by
  change finitePlaceCompletionRingHom v
    (algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) v) x) = _
  rw [← AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.toCompletion_apply,
    finitePlaceCompletionRingHom_coe, finitePlaceCompletionBaseMap_apply]
  rfl

/-- Localizing the ring of integers at a finite prime preserves its residue
field.  This is the ideal-theoretic end of the finite-completion residue
comparison. -/
noncomputable def finitePlaceIdealResidueEquivLocalization
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      IsLocalRing.ResidueField (v.valuationSubringAtPrime K) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal
    v.asIdeal (v.valuationSubringAtPrime K)).toRingEquiv

/-- The residue field at a finite prime is canonically the residue field of
its normalized absolute-value completion. -/
noncomputable def finitePlaceIdealResidueEquivCompletion
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      𝓀[ChosenFinitePlaceBaseCompletion (K := K) v] := by
  let a := HeightOneSpectrum.adicAbv K v
  let ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat a).1
      (HeightOneSpectrum.isNonarchimedean_adicAbv K v)
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC : LubinTate.Valuations.NonarchimedeanAbsoluteValue aC :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat aC).1
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean a
        (HeightOneSpectrum.isNonarchimedean_adicAbv K v))
  let eBase :
      (v.valuationSubringAtPrime K) ≃+*
        LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation a ha) :=
    RingEquiv.restrict (RingEquiv.refl K)
      (v.valuationSubringAtPrime K)
      (LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation a ha)) (by
          intro x
          rw [v.valuationSubringAtPrime_eq_valuationSubring]
          change (v.valuation K) x ≤ 1 ↔
            x ∈ LubinTate.Valuations.exponentialValuationSubring
              (absoluteValueExponentialValuation a ha)
          rw [mem_absoluteValueExponentialSubring_iff]
          rw [HeightOneSpectrum.adicAbv_def]
          exact (WithZeroMulInt.toNNReal_le_one_iff
            (HeightOneSpectrum.one_lt_absNorm_nnreal v)).symm)
  let eCompletion :
      LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation aC haC) ≃+*
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] :=
    RingEquiv.restrict (RingEquiv.refl a.Completion)
      (LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation aC haC))
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] (by
        intro x
        rw [mem_absoluteValueExponentialSubring_iff]
        rw [finitePlaceCompletion_mem_integers_iff_norm_le_one]
        rfl)
  exact (finitePlaceIdealResidueEquivLocalization v).trans
    ((IsLocalRing.ResidueField.mapEquiv eBase).trans
      ((completionResidueEquiv a ha).trans
        (IsLocalRing.ResidueField.mapEquiv eCompletion)))

@[simp]
theorem finitePlaceIdealResidueEquivCompletion_apply_mk
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    finitePlaceIdealResidueEquivCompletion v
        (Ideal.Quotient.mk v.asIdeal x) =
      IsLocalRing.residue
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
        (finitePlaceIntegerToCompletion v x) := by
  unfold finitePlaceIdealResidueEquivCompletion
    finitePlaceIdealResidueEquivLocalization
  rfl

/-- The finite completion and its defining prime ideal have residue fields
of the same cardinality. -/
theorem finitePlaceCompletion_residueField_card
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card 𝓀[ChosenFinitePlaceBaseCompletion (K := K) v] =
      Nat.card (𝓞 K ⧸ v.asIdeal) :=
  Nat.card_congr (finitePlaceIdealResidueEquivCompletion v).symm.toEquiv

/-- The canonical equivalence of completion fields identifies their two
valuation rings. -/
theorem finitePlaceCompletionRingEquiv_mem_integers_iff
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (x : ChosenFinitePlaceBaseCompletion (K := K) v) :
    finitePlaceCompletionRingEquiv v x ∈
        v.adicCompletionIntegers K ↔
      x ∈ 𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] := by
  symm
  have hnorm :
      ‖finitePlaceCompletionRingEquiv v x‖ = ‖x‖ :=
    (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero (finitePlaceCompletionRingHom v)) x
  rw [finitePlaceCompletion_mem_integers_iff_norm_le_one
    (HeightOneSpectrum.adicAbv K v)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x]
  constructor
  · intro hx
    apply mem_adicCompletionIntegers_of_norm_le_one v
    simpa only [hnorm] using hx
  · intro hx
    have hxnorm :=
      norm_le_one_of_mem_adicCompletionIntegers v hx
    simpa only [hnorm] using hxnorm

/-- The canonical equivalence between the valuation ring of the
absolute-value completion and mathlib's adic completion integers. -/
noncomputable def finitePlaceCompletionIntegerRingEquiv
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] ≃+*
      v.adicCompletionIntegers K :=
  RingEquiv.restrict
    (finitePlaceCompletionRingEquiv v)
    𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
    (v.adicCompletionIntegers K).toSubring
      (fun x =>
        (finitePlaceCompletionRingEquiv_mem_integers_iff v x).symm)

/-- The canonical equivalence between the valuation ring of the chosen
localized completion and the concrete adic completion integers at its
centre. -/
noncomputable def chosenFinitePlaceLocalizedIntegerRingEquiv
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W :=
      finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v)
    𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] ≃+*
      W.adicCompletionIntegers L := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let eField : E ≃+* W.adicCompletion L :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK (RayClass.adicAbv_isNontrivial v) w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)
  exact
    RingEquiv.restrict eField 𝒪[E]
      (W.adicCompletionIntegers L).toSubring (by
        intro x
        symm
        change
          eField x ∈ W.adicCompletionIntegers L ↔
            x ∈ 𝒪[E]
        change
          finitePlaceExtensionAdicCompletionRingEquiv
                (K := K) (L := L) v w
                (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
                  vK (RayClass.adicAbv_isNontrivial v) w x) ∈
              W.adicCompletionIntegers L ↔
            x ∈ 𝒪[E]
        rw [
          finitePlaceExtensionAdicCompletionRingEquiv_mem_integers_iff,
          mem_absoluteValueCompletionIntegers_iff,
          localizedCompletion_mem_integers_iff_norm_le_one
            vK w
            (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x]
        rfl)

/-- The integer rings of the standard completion at the centre and of the
chosen localized completion are canonically equivalent. -/
noncomputable def standardToChosenLocalizedIntegerRingEquiv
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    𝒪[ChosenFinitePlaceBaseCompletion (K := L) W] ≃+*
      𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  exact (finitePlaceCompletionIntegerRingEquiv W).trans
    (chosenFinitePlaceLocalizedIntegerRingEquiv (K := K) (L := L) v).symm

/-- Embed global integers into the integer ring of the chosen localized
completion, through the canonical comparison of completion models. -/
noncomputable def chosenFinitePlaceIntegerToLocalizedCompletion
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 L) →+*
      𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  exact (standardToChosenLocalizedIntegerRingEquiv
    (K := K) (L := L) v).toRingHom.comp
      (finitePlaceIntegerToCompletion W)

/-- On global integers the chosen localized integer-ring map is the
standard field embedding into the algebraic localization. -/
@[simp]
theorem chosenFinitePlaceIntegerToLocalizedCompletion_coe
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 L) :
    ((chosenFinitePlaceIntegerToLocalizedCompletion
        (K := K) (L := L) v x :
        𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) :
        ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v) =
      AbsoluteValue.toAlgebraicLocalization
        (HeightOneSpectrum.adicAbv K v)
        (chosenFinitePlaceExtension (L := L) v).1
        (chosenFinitePlaceExtension (L := L) v).2
        (x : L) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let eField : E ≃+* W.adicCompletion L :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK (RayClass.adicAbv_isNontrivial v) w).toRingEquiv.trans
      (finitePlaceExtensionAdicCompletionRingEquiv
        (K := K) (L := L) v w)
  have hRight :
      eField (AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 (x : L)) =
        FinitePlace.embedding W (x : L) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
          (K := K) (L := L) v w
          (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
            vK (RayClass.adicAbv_isNontrivial v) w
            (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (x : L))) =
        FinitePlace.embedding W (x : L)
    rw [AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion_coe,
      AbsoluteValue.toAlgebraicLocalization_apply]
    exact finitePlaceExtensionAdicCompletionRingEquiv_toCompletion v w (x : L)
  apply eField.injective
  calc
    eField
        ((chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x : 𝒪[E]) : E) =
      finitePlaceCompletionRingEquiv W
        ((finitePlaceIntegerToCompletion W x :
          𝒪[ChosenFinitePlaceBaseCompletion (K := L) W]) :
            ChosenFinitePlaceBaseCompletion (K := L) W) := by
        have hInteger :
            chosenFinitePlaceLocalizedIntegerRingEquiv (K := K) (L := L) v
                (chosenFinitePlaceIntegerToLocalizedCompletion
                  (K := K) (L := L) v x) =
              finitePlaceCompletionIntegerRingEquiv W
                (finitePlaceIntegerToCompletion W x) := by
          change
            (chosenFinitePlaceLocalizedIntegerRingEquiv (K := K) (L := L) v)
                ((chosenFinitePlaceLocalizedIntegerRingEquiv
                  (K := K) (L := L) v).symm
                  ((finitePlaceCompletionIntegerRingEquiv W)
                    (finitePlaceIntegerToCompletion W x))) = _
          exact RingEquiv.apply_symm_apply _ _
        exact congrArg
          (fun y : W.adicCompletionIntegers L =>
            (y : W.adicCompletion L)) hInteger
    _ = FinitePlace.embedding W (x : L) := by
      rw [finitePlaceIntegerToCompletion_coe]
      exact finitePlaceCompletionRingEquiv_toCompletion W (x : L)
    _ = eField (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (x : L)) :=
      hRight.symm

/-- Restriction of a decomposition-group automorphism to global integers
commutes with their embedding in the chosen algebraic localization. -/
theorem chosenFinitePlaceIntegerToLocalizedCompletion_equivariant
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (σ : HilbertRamification.absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) v).1)
    (x : 𝓞 L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    (HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
        vK (RayClass.adicAbv_isNontrivial v) w σ)
        ((chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x :
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) :
          ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v) =
      ((chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x) :
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) :
          ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  rw [chosenFinitePlaceIntegerToLocalizedCompletion_coe,
    chosenFinitePlaceIntegerToLocalizedCompletion_coe]
  change
    (HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
        vK (RayClass.adicAbv_isNontrivial v) w σ)
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (x : L)) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        ((σ : L ≃ₐ[K] L) (x : L))
  exact
    HilbertRamification.localizationRamificationGroups_decompositionGroupEquiv_toLocalization
      vK (RayClass.adicAbv_isNontrivial v) w σ (x : L)

/-- The centre ideal and the chosen localized completion have canonically
equivalent residue fields.  This transfers ideal-theoretic Frobenius
conditions to the local field on which the chosen Artin map acts. -/
noncomputable def chosenFinitePlaceLocalizedResidueEquiv
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    (𝓞 L ⧸ W.asIdeal) ≃+*
      𝓀[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  exact (finitePlaceIdealResidueEquivCompletion W).trans
    (IsLocalRing.ResidueField.mapEquiv
      (standardToChosenLocalizedIntegerRingEquiv (K := K) (L := L) v))

@[simp]
theorem chosenFinitePlaceLocalizedResidueEquiv_apply_mk
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 L) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal x) =
      IsLocalRing.residue
        𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]
        (chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x) := by
  let W := finitePlaceExtensionCentre
    (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
  let eInteger :
      𝒪[ChosenFinitePlaceBaseCompletion (K := L) W] ≃+*
        𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] :=
    standardToChosenLocalizedIntegerRingEquiv (K := K) (L := L) v
  have hMap :
      eInteger (finitePlaceIntegerToCompletion W x) =
        chosenFinitePlaceIntegerToLocalizedCompletion
          (K := K) (L := L) v x := by
    rfl
  calc
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal x) =
      (IsLocalRing.ResidueField.mapEquiv eInteger)
        (finitePlaceIdealResidueEquivCompletion W
          (Ideal.Quotient.mk W.asIdeal x)) := by
        rfl
    _ = (IsLocalRing.ResidueField.mapEquiv eInteger)
          (IsLocalRing.residue
            𝒪[ChosenFinitePlaceBaseCompletion (K := L) W]
            (finitePlaceIntegerToCompletion W x)) := by
      exact congrArg (IsLocalRing.ResidueField.mapEquiv eInteger)
        (finitePlaceIdealResidueEquivCompletion_apply_mk W x)
    _ = IsLocalRing.residue
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]
          (eInteger (finitePlaceIntegerToCompletion W x)) := by
      rfl
    _ = IsLocalRing.residue
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]
          (chosenFinitePlaceIntegerToLocalizedCompletion
            (K := K) (L := L) v x) := by
      exact congrArg
        (IsLocalRing.residue
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) hMap

/-- The chosen comparison from the prime-ideal residue field to the localized
completion residue field respects the decomposition-group action. -/
theorem chosenFinitePlaceLocalizedResidueEquiv_equivariant
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (σ : HilbertRamification.absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) v).1)
    (x : 𝓞 L) :
    let vK := HeightOneSpectrum.adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    let W := finitePlaceExtensionCentre (K := K) (L := L) v w
    let C := ChosenFinitePlaceBaseCompletion (K := K) v
    let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x)) =
      LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E
        ((HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
          vK (RayClass.adicAbv_isNontrivial v) w) σ)
        (chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
          (Ideal.Quotient.mk W.asIdeal x)) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let f : E ≃ₐ[C] E :=
    (HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
      vK (RayClass.adicAbv_isNontrivial v) w) σ
  let y : 𝒪[E] := chosenFinitePlaceIntegerToLocalizedCompletion
    (K := K) (L := L) v x
  have hInt :
      LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure C E f y =
        chosenFinitePlaceIntegerToLocalizedCompletion (K := K) (L := L) v
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x) := by
    apply Subtype.ext
    rw [LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure_apply]
    exact chosenFinitePlaceIntegerToLocalizedCompletion_equivariant
      (K := K) (L := L) v σ x
  calc
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
        (Ideal.Quotient.mk W.asIdeal
          (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x)) =
        IsLocalRing.residue 𝒪[E]
          (chosenFinitePlaceIntegerToLocalizedCompletion (K := K) (L := L) v
            (NumberField.RingOfIntegers.mapAlgEquiv (σ : L ≃ₐ[K] L) x)) :=
      chosenFinitePlaceLocalizedResidueEquiv_apply_mk (K := K) (L := L) v _
    _ = IsLocalRing.residue 𝒪[E]
          (LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure C E f y) :=
      congrArg (IsLocalRing.residue 𝒪[E]) hInt.symm
    _ = LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E f
          (IsLocalRing.residue 𝒪[E] y) :=
      (LocalFieldTheory.galoisGroupResidueFieldEquivOfIsIntegralClosure_residue
        C E f y).symm
    _ = LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E f
          (chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
            (Ideal.Quotient.mk W.asIdeal x)) := by
      exact congrArg
        (LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E f)
        (chosenFinitePlaceLocalizedResidueEquiv_apply_mk
          (K := K) (L := L) v x).symm

/-- The residue cardinality of the chosen localized extension is the norm
of its centre ideal. -/
theorem chosenFinitePlaceLocalized_residueField_card
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    let W := finitePlaceExtensionCentre
      (K := K) (L := L) v (chosenFinitePlaceExtension (L := L) v)
    Nat.card 𝓀[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] =
      Nat.card (𝓞 L ⧸ W.asIdeal) := by
  exact Nat.card_congr (chosenFinitePlaceLocalizedResidueEquiv
    (K := K) (L := L) v).symm.toEquiv

/-- The residue field of the absolute-value completion at a rational finite
place has cardinality equal to the natural prime represented by that place. -/
theorem rationalFinitePlaceCompletion_residueField_card
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card
        𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] =
      ((Rat.HeightOneSpectrum.primesEquiv
        (R := 𝓞 ℚ) v : Nat.Primes) : ℕ) := by
  let p : Nat.Primes :=
    Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v
  let : Fact p.1.Prime := ⟨p.2⟩
  let eIntegers :
      𝒪[ChosenFinitePlaceBaseCompletion (K := ℚ) v] ≃+*
        v.adicCompletionIntegers ℚ :=
    finitePlaceCompletionIntegerRingEquiv v
  let ePadicIntegers :
      v.adicCompletionIntegers ℚ ≃+* ℤ_[p.1] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let eResidue :
      𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] ≃+*
        ZMod p.1 :=
    (IsLocalRing.ResidueField.mapEquiv
      (eIntegers.trans ePadicIntegers)).trans
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntResidueFieldEquivZMod
          p.1)
  change Nat.card
      𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] = p.1
  calc
    Nat.card
          𝓀[ChosenFinitePlaceBaseCompletion (K := ℚ) v] =
        Nat.card (ZMod p.1) :=
      Nat.card_congr eResidue.toEquiv
    _ = p.1 := Nat.card_zmod p.1

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormLocalOrder
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Local orders of finite-place norms

For a finite extension of number fields and a place upstairs, the order of
the concrete local field norm is the inertia degree times the upstairs
order.  The proof uses the actual norm–valuation theorem for finite separable
local-field extensions.  The two normalization comparisons needed here are
also concrete:

* the intrinsic local-field valuation is compared with the distinguished
  `ℤᵐ⁰`-valued completion valuation;
* the residue degree of the completed extension is identified with the
  inertia degree of the corresponding prime of the number-field extension.
-/

open scoped NumberField ValuativeRel WithZero
open NumberField IsDedekindDomain

noncomputable section

namespace FiniteIdeleGroup

universe u v w

private lemma withZeroMultiplicativeInt_le_exp_neg_one_of_lt_one
    (γ : WithZero (Multiplicative ℤ)) (hγ : γ < 1) :
    γ ≤ WithZero.exp (-1 : ℤ) := by
  cases γ using WithZero.recZeroCoe with
  | zero =>
      exact bot_le
  | coe γ =>
      rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe]
      rw [← Multiplicative.toAdd_le]
      change Multiplicative.toAdd γ ≤ (-1 : ℤ)
      have hγ' : Multiplicative.toAdd γ < (0 : ℤ) := by
        have : γ < (1 : Multiplicative ℤ) := by
          simpa using hγ
        change
          Multiplicative.toAdd γ <
            Multiplicative.toAdd (1 : Multiplicative ℤ)
        exact Multiplicative.toAdd_lt.mpr this
      omega

/-- A surjective standard integer valuation gives the same normalized
integer value as the intrinsic local-field valuation. -/
private theorem normalizedValue_eq_withZeroLog_of_surjective
    (F : Type w)
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ν : Valuation F (WithZero (Multiplicative ℤ)))
    [ν.Compatible]
    (hν : Function.Surjective ν)
    (x : Fˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.v F
        (Additive.ofMul x) =
      WithZero.log (ν (x : F)) := by
  let ν₀ := ValuativeRel.valuation F
  have hEquiv : ν₀.IsEquiv ν :=
    ValuativeRel.isEquiv ν₀ ν
  obtain ⟨π, hπ⟩ :=
    hν (WithZero.exp (-1 : ℤ))
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  let ϖ : Fˣ := Units.mk0 π hπ0
  have hπlt : ν π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hπIntrinsicLt : ν₀ π < 1 :=
    hEquiv.lt_one_iff_lt_one.mpr hπlt
  have hπIntrinsicMax :
      ∀ γ : ValuativeRel.ValueGroupWithZero F,
        γ < 1 → γ ≤ ν₀ π := by
    intro γ hγ
    obtain ⟨y, hy⟩ :=
      ValuativeRel.valuation_surjective γ
    have hylt : ν y < 1 := by
      apply hEquiv.lt_one_iff_lt_one.mp
      simpa [ν₀, hy]
    have hyle : ν y ≤ ν π := by
      rw [hπ]
      exact
        withZeroMultiplicativeInt_le_exp_neg_one_of_lt_one
          (ν y) hylt
    have hyle' : ν₀ y ≤ ν₀ π :=
      hEquiv.le_iff_le.mpr hyle
    simpa [ν₀, hy] using hyle'
  let φ :=
    _root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hφπ :
      φ (ν₀ π) = WithZero.exp (-1 : ℤ) := by
    apply le_antisymm
    · exact
        withZeroMultiplicativeInt_le_exp_neg_one_of_lt_one
          (φ (ν₀ π)) (by
            have h := φ.strictMono hπIntrinsicLt
            simpa [φ] using h)
    · let γ : ValuativeRel.ValueGroupWithZero F :=
        φ.symm (WithZero.exp (-1 : ℤ))
      have hγlt : γ < 1 := by
        have hneg :
            WithZero.exp (-1 : ℤ) <
              (1 : WithZero (Multiplicative ℤ)) := by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
          omega
        have h := φ.symm.strictMono hneg
        simpa [γ, φ] using h
      have hγle := hπIntrinsicMax γ hγlt
      have hmap := φ.toOrderIso.monotone hγle
      rw [← φ.apply_symm_apply (WithZero.exp (-1 : ℤ))]
      exact hmap
  have hϖValue :
      LocalFieldTheory.IsNonarchimedeanLocalField.v F
          (Additive.ofMul ϖ) = -1 := by
    rw [LocalFieldTheory.IsNonarchimedeanLocalField.v_apply]
    apply (WithZero.toAdd_unzero_eq_iff _ (-1 : ℤ)).2
    change
      φ (ν₀ ((ϖ : Fˣ) : F)) =
        ((Multiplicative.ofAdd (-1 : ℤ) :
            Multiplicative ℤ) :
          WithZero (Multiplicative ℤ))
    change
      φ (ν₀ π) =
        ((Multiplicative.ofAdd (-1 : ℤ) :
            Multiplicative ℤ) :
          WithZero (Multiplicative ℤ))
    simpa only [WithZero.exp_eq_coe_ofAdd] using hφπ
  let n : ℤ := WithZero.log (ν (x : F))
  let y : Fˣ := x * ϖ ^ n
  have hxν0 : ν (x : F) ≠ 0 :=
    (Valuation.ne_zero_iff ν).2 x.ne_zero
  have hyν : ν (y : F) = 1 := by
    have hϖν : ν (ϖ : F) = WithZero.exp (-1 : ℤ) := by
      simpa [ϖ] using hπ
    calc
      ν (y : F) =
          ν (x : F) * ν (ϖ : F) ^ n := by
            simp [y]
      _ =
          WithZero.exp n * WithZero.exp (-1 : ℤ) ^ n := by
            rw [← WithZero.exp_log hxν0]
            rw [hϖν]
      _ =
          WithZero.exp n *
            WithZero.exp (n • (-1 : ℤ)) := by
              rw [WithZero.exp_zsmul]
      _ = WithZero.exp (n + n • (-1 : ℤ)) := by
            rw [WithZero.exp_add]
      _ = 1 := by
            simp
  have hyInvν : ν ((y⁻¹ : Fˣ) : F) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hyν, inv_one]
  have hyMem : (y : F) ∈ 𝒪[F] := by
    change ν₀ (y : F) ≤ 1
    exact hEquiv.le_one_iff_le_one.mpr (by rw [hyν])
  have hyInvMem : ((y⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
    change ν₀ ((y⁻¹ : Fˣ) : F) ≤ 1
    exact hEquiv.le_one_iff_le_one.mpr (by rw [hyInvν])
  let yInteger : 𝒪[F]ˣ :=
    { val := ⟨(y : F), hyMem⟩
      inv := ⟨((y⁻¹ : Fˣ) : F), hyInvMem⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  have hyField :
      LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          F yInteger =
        y := by
    apply Units.ext
    rfl
  have hyValue :
      LocalFieldTheory.IsNonarchimedeanLocalField.v F
          (Additive.ofMul y) = 0 := by
    rw [← hyField]
    exact
      LocalFieldTheory.IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits
        F yInteger
  have hdecomp : y * ϖ ^ (-n) = x := by
    rw [show y = x * ϖ ^ n by rfl, mul_assoc, zpow_neg,
      mul_inv_cancel, mul_one]
  have hdecompValue :=
    congrArg
      (fun z : Fˣ =>
        LocalFieldTheory.IsNonarchimedeanLocalField.v F
          (Additive.ofMul z))
      hdecomp
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.v_mul,
    hyValue,
    LocalFieldTheory.IsNonarchimedeanLocalField.v_zpow,
    hϖValue] at hdecompValue
  dsimp [n] at hdecompValue ⊢
  linarith

/-- Identity on the underlying field gives the equivalence between the
intrinsic valuation ring and the distinguished valued-field integer ring. -/
 noncomputable def intrinsicIntegerEquivValuedInteger
    (F : Type w)
    [Field F] [ValuativeRel F]
    [Valued F (WithZero (Multiplicative ℤ))]
    [(Valued.v :
      Valuation F (WithZero (Multiplicative ℤ))).Compatible] :
    𝒪[F] ≃+* Valued.integer F := by
  apply RingEquiv.subringCongr
  exact congrArg ValuationSubring.toSubring <|
    (Valuation.isEquiv_iff_valuationSubring
      (ValuativeRel.valuation F)
      (Valued.v : Valuation F (WithZero (Multiplicative ℤ)))).mp <|
      ValuativeRel.isEquiv
        (ValuativeRel.valuation F)
        (Valued.v :
          Valuation F (WithZero (Multiplicative ℤ)))

/-- The residue field for the intrinsic valuation is the residue field of
the distinguished `ℤᵐ⁰`-valued completion valuation. -/
 noncomputable def intrinsicResidueFieldEquivValuedResidueField
    (F : Type w)
    [Field F] [ValuativeRel F]
    [Valued F (WithZero (Multiplicative ℤ))]
    [(Valued.v :
      Valuation F (WithZero (Multiplicative ℤ))).Compatible] :
    𝓀[F] ≃+* Valued.ResidueField F :=
  IsLocalRing.ResidueField.mapEquiv
    (intrinsicIntegerEquivValuedInteger F)


private theorem absNorm_eq_card_intrinsicAdicResidueField
    (K : Type u) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    [ValuativeRel (v.adicCompletion K)]
    [(Valued.v :
      Valuation (v.adicCompletion K)
        (WithZero (Multiplicative ℤ))).Compatible] :
    Ideal.absNorm v.asIdeal =
      Nat.card 𝓀[v.adicCompletion K] := by
  calc
    Ideal.absNorm v.asIdeal =
        Nat.card
          (Valued.ResidueField (v.adicCompletion K)) := by
      rw [Ideal.absNorm_apply]
      exact
        Nat.card_congr
          (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField
            (K := K) v).toEquiv
    _ = Nat.card 𝓀[v.adicCompletion K] := by
      exact
        (Nat.card_congr
          (intrinsicResidueFieldEquivValuedResidueField
            (v.adicCompletion K)).toEquiv).symm

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

/-- The local order of the actual norm between finite-place completions is
multiplied by the inertia degree of the upstairs prime. -/
theorem localOrder_normUnits
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀})
    (x : (W.1.adicCompletion L)ˣ) :
    letI : Algebra
        (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
    (localOrder v₀
      (LocalFieldTheory.normUnits
        (v₀.adicCompletion K) (W.1.adicCompletion L) x)).toAdd =
      (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        (localOrder W.1 x).toAdd := by
  classical
  let F := v₀.adicCompletion K
  let E := W.1.adicCompletion L
  let : Algebra F E :=
    (finitePlaceAdicCompletionMap K L v₀ W).toAlgebra
  let : IsScalarTower K F E :=
    finitePlaceAdicCompletionMap_isScalarTower K L v₀ W
  let : FiniteDimensional F E :=
    finitePlaceAdicCompletionMap_moduleFinite K L v₀ W
  let : CharZero F :=
    charZero_of_injective_algebraMap
      (algebraMap K F).injective
  let : Algebra.IsIntegral F E :=
    Algebra.IsIntegral.of_finite F E
  let : Algebra.IsSeparable F E :=
    Algebra.IsSeparable.of_integral F E
  let νF : Valuation F (WithZero (Multiplicative ℤ)) :=
    Valued.v
  let νE : Valuation E (WithZero (Multiplicative ℤ)) :=
    Valued.v
  have hνF : Function.Surjective νF := by
    simpa [F, νF] using
      v₀.valuedAdicCompletion_surjective K
  have hνE : Function.Surjective νE := by
    simpa [E, νE] using
      W.1.valuedAdicCompletion_surjective L
  let : ValuativeRel F :=
    ValuativeRel.ofValuation νF
  let : ValuativeRel E :=
    ValuativeRel.ofValuation νE
  let : νF.Compatible :=
    Valuation.Compatible.ofValuation νF
  let : νE.Compatible :=
    Valuation.Compatible.ofValuation νE
  let : νF.IsNontrivial := by
    obtain ⟨π, hπ⟩ :=
      hνF (WithZero.exp (-1 : ℤ))
    refine ⟨⟨π, ?_, ?_⟩⟩
    · rw [hπ]
      simp
    · rw [hπ]
      change
        WithZero.exp (-1 : ℤ) ≠
          WithZero.exp (0 : ℤ)
      simp
  let : νE.IsNontrivial := by
    obtain ⟨π, hπ⟩ :=
      hνE (WithZero.exp (-1 : ℤ))
    refine ⟨⟨π, ?_, ?_⟩⟩
    · rw [hπ]
      simp
    · rw [hπ]
      change
        WithZero.exp (-1 : ℤ) ≠
          WithZero.exp (0 : ℤ)
      simp
  let : ValuativeRel.IsNontrivial F :=
    (ValuativeRel.isNontrivial_iff_isNontrivial νF).2
      inferInstance
  let : ValuativeRel.IsNontrivial E :=
    (ValuativeRel.isNontrivial_iff_isNontrivial νE).2
      inferInstance
  let : IsValuativeTopology F :=
    LocalFieldTheory.isValuativeTopology_of_valued_ofValuation
      F (WithZero (Multiplicative ℤ))
  let : IsValuativeTopology E :=
    LocalFieldTheory.isValuativeTopology_of_valued_ofValuation
      E (WithZero (Multiplicative ℤ))
  let : IsNonarchimedeanLocalField F :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let : IsNonarchimedeanLocalField E :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let ν₀F := ValuativeRel.valuation F
  let ν₀E := ValuativeRel.valuation E
  let : W.1.asIdeal.LiesOver v₀.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  let : ν₀F.HasExtension ν₀E := by
    apply Valuation.HasExtension.ofComapInteger
    ext z
    change
      ν₀E (algebraMap F E z) ≤ 1 ↔
        ν₀F z ≤ 1
    rw [(ValuativeRel.isEquiv ν₀E νE).le_one_iff_le_one,
      (ValuativeRel.isEquiv ν₀F νF).le_one_iff_le_one]
    have hmap :
        νE (algebraMap F E z) =
          νF z ^
            W.1.asIdeal.ramificationIdx (𝓞 K) := by
      have h :=
        finitePlaceAdicCompletionMap_valued
          K L v₀ W z
      rw [Ideal.ramificationIdx'_eq_ramificationIdx
        v₀.asIdeal W.1.asIdeal v₀.ne_bot] at h
      exact h
    rw [hmap,
      pow_le_one_iff
        (W.1.asIdeal.ramificationIdx_pos
          (𝓞 K)).ne']
  let : Algebra 𝒪[F] E :=
    Algebra.ofSubsemiring 𝒪[F]
  let : IsIntegralClosure 𝒪[E] 𝒪[F] E :=
    LocalFieldTheory.localCompleteDVF_integerRing_isIntegralClosure F E
  have hNormValue :=
    LocalClassFieldTheory.v_normUnits_eq_residue_finrank_mul_of_isSeparable
      F E x
  rw [
    normalizedValue_eq_withZeroLog_of_surjective
      F νF hνF
        (LocalFieldTheory.normUnits F E x),
    normalizedValue_eq_withZeroLog_of_surjective
      E νE hνE x
  ] at hNormValue
  have hResidueDegree :
      Module.finrank 𝓀[F] 𝓀[E] =
        W.1.asIdeal.inertiaDeg (𝓞 K) := by
    apply
      Nat.pow_right_injective
        (Nat.succ_le_iff.mpr
          (HeightOneSpectrum.one_lt_absNorm v₀))
    calc
      Ideal.absNorm v₀.asIdeal ^
            Module.finrank 𝓀[F] 𝓀[E] =
          Nat.card 𝓀[F] ^
            Module.finrank 𝓀[F] 𝓀[E] := by
              rw [
                absNorm_eq_card_intrinsicAdicResidueField
                  K v₀
              ]
      _ = Nat.card 𝓀[E] :=
        Module.natCard_eq_pow_finrank.symm
      _ = Ideal.absNorm W.1.asIdeal := by
        rw [
          absNorm_eq_card_intrinsicAdicResidueField
            L W.1
        ]
      _ =
          Ideal.absNorm v₀.asIdeal ^
            W.1.asIdeal.inertiaDeg (𝓞 K) := by
        exact
          (Ideal.absNorm_pow_inertiaDeg
            v₀.asIdeal W.1.asIdeal).symm
  rw [hResidueDegree] at hNormValue
  rw [localOrder_apply, localOrder_apply]
  change
    -WithZero.log
        (νF
          (LocalFieldTheory.normUnits F E x : F)) =
      (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        -WithZero.log (νE (x : E))
  calc
    -WithZero.log
          (νF
            (LocalFieldTheory.normUnits F E x : F)) =
        -((W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          WithZero.log (νE (x : E))) := by
            rw [hNormValue]
    _ =
        (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          -WithZero.log (νE (x : E)) := by
            ring

end FiniteIdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.IdealToCompletion
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# From ideal-theoretic to completed unramifiedness

This file proves that ideal-theoretic unramifiedness at the centre of the
actual chosen finite-place extension implies unramifiedness of its localized
completion.
-/

open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- A uniformizer of a finite-place completion induced by an element of the
global integer ring, together with its valuation and comparison properties. -/
structure FinitePlaceCompletionIntegralUniformizer
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) where
  /-- The inducing element of the global integer ring. -/
  integer : 𝓞 F
  /-- The corresponding element of the completion integer ring. -/
  completionInteger :
    𝒪[ChosenFinitePlaceBaseCompletion (K := F) v]
  /-- The inducing global integer has normalized valuation `-1`. -/
  intValuation_eq_exp_neg_one :
    v.intValuation integer = WithZero.exp (-1 : ℤ)
  /-- The completion element is the image of the global integer. -/
  coe_completionInteger :
    (completionInteger :
        ChosenFinitePlaceBaseCompletion (K := F) v) =
      algebraMap F
        (ChosenFinitePlaceBaseCompletion (K := F) v)
        (integer : F)
  /-- The completion element is a uniformizer for the intrinsic valuation. -/
  completionInteger_isUniformizer :
    (ValuativeRel.valuation
        (ChosenFinitePlaceBaseCompletion (K := F) v)).IsUniformizer
      (completionInteger :
        ChosenFinitePlaceBaseCompletion (K := F) v)
  /-- The completion element lies in the completion's maximal ideal. -/
  completionInteger_mem_maximalIdeal :
    completionInteger ∈
      (𝓂[ChosenFinitePlaceBaseCompletion (K := F) v] :
        Ideal
          𝒪[ChosenFinitePlaceBaseCompletion (K := F) v])

/-- A chosen global integral uniformizer and its image in a finite-place
completion. -/
noncomputable def chosenFinitePlaceCompletionIntegralUniformizer
    {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    FinitePlaceCompletionIntegralUniformizer v := by
  let vF := HeightOneSpectrum.adicAbv F v
  let eBaseField :
      vF.Completion ≃+* v.adicCompletion F :=
    finitePlaceCompletionRingEquiv v
  let eBase :
      𝒪[vF.Completion] ≃+*
        v.adicCompletionIntegers F :=
    finitePlaceCompletionIntegerRingEquiv v
  let π : 𝓞 F :=
    Classical.choose v.intValuation_exists_uniformizer
  have hπ :
      v.intValuation π = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec v.intValuation_exists_uniformizer
  let πConcrete :
      v.adicCompletionIntegers F :=
    ⟨algebraMap (𝓞 F) (v.adicCompletion F) π, by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v (π : v.adicCompletion F) ≤ 1
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap, hπ]
      change WithZero.exp (-1 : ℤ) ≤ WithZero.exp 0
      rw [WithZero.exp_le_exp]
      omega⟩
  let baseDVF :
      ValuationTheory.DiscreteValuationField.DVF
        (v.adicCompletion F) :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := Valued.v }
  have hπConcreteUniformizer :
      baseDVF.valuation.IsUniformizer
        (πConcrete : v.adicCompletion F) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v.valuedAdicCompletion_surjective F)]
    change Valued.v (π : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap, hπ]
  let πCompletion : 𝒪[vF.Completion] :=
    eBase.symm πConcrete
  have hπCompletionField :
      (πCompletion : vF.Completion) =
        algebraMap F vF.Completion (π : F) := by
    apply eBaseField.injective
    have happ :=
      congrArg Subtype.val
        (eBase.apply_symm_apply πConcrete)
    change
      eBaseField (πCompletion : vF.Completion) =
        (πConcrete : v.adicCompletion F) at happ
    rw [happ]
    change (π : v.adicCompletion F) =
      finitePlaceCompletionRingHom v (algebraMap F vF.Completion (π : F))
    rw [← AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.toCompletion_apply,
      finitePlaceCompletionRingHom_coe]
    rfl
  have hπCompletionMaximal :
      πCompletion ∈
        (IsLocalRing.maximalIdeal
          𝒪[vF.Completion]) := by
    have hπConcreteMaximal :
        πConcrete ∈
          (IsLocalRing.maximalIdeal
            (v.adicCompletionIntegers F)) :=
      baseDVF.uniformizer_mem_maximalIdeal
        hπConcreteUniformizer
    have hpow :
        eBase πCompletion ∈
          (IsLocalRing.maximalIdeal
              (v.adicCompletionIntegers F)) ^ 1 := by
      simpa [πCompletion] using hπConcreteMaximal
    have hmem :=
      (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        eBase 1 πCompletion).1 hpow
    simpa using hmem
  have hπConcreteNotDeep :
      πConcrete ∉
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers F)) ^ 2 :=
    baseDVF.uniformizer_not_mem_maximalIdeal_sq
      hπConcreteUniformizer
  have hπCompletionNotDeep :
      πCompletion ∉
        (IsLocalRing.maximalIdeal
          𝒪[vF.Completion]) ^ 2 := by
    intro hdeep
    apply hπConcreteNotDeep
    simpa [πCompletion] using
      ((ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        eBase 2 πCompletion).2 hdeep)
  let completionDVF :
      ValuationTheory.DiscreteValuationField.DVF
        vF.Completion :=
    { ValueGroup := ValuativeRel.ValueGroupWithZero vF.Completion
      valuation := ValuativeRel.valuation vF.Completion }
  have hπCompletionUniformizer :
      completionDVF.valuation.IsUniformizer
        (πCompletion : vF.Completion) :=
    completionDVF.isUniformizer_of_mem_maximalIdeal_of_not_mem_maximalIdeal_sq
      hπCompletionMaximal hπCompletionNotDeep
  exact
    { integer := π
      completionInteger := πCompletion
      intValuation_eq_exp_neg_one := hπ
      coe_completionInteger := hπCompletionField
      completionInteger_isUniformizer :=
        hπCompletionUniformizer
      completionInteger_mem_maximalIdeal :=
        hπCompletionMaximal }

/-- If the centre of the chosen finite-place extension has ramification
index one, a global integral uniformizer remains a uniformizer after passing
to the chosen localized completion. In particular it is not in the square of
the target maximal ideal. -/
theorem chosenFinitePlace_integral_uniformizer_not_mem_maximalIdeal_sq
    (v : HeightOneSpectrum (𝓞 K))
    (π : 𝓞 K)
    (πBase :
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v])
    (hπ :
      v.intValuation π = WithZero.exp (-1 : ℤ))
    (hπBase :
      (πBase :
          ChosenFinitePlaceBaseCompletion (K := K) v) =
        algebraMap K
          (ChosenFinitePlaceBaseCompletion (K := K) v)
          (π : K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    algebraMap
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
        𝒪[ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) v] πBase ∉
      (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]) ^ 2 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let eTarget :
      𝒪[E] ≃+* W.adicCompletionIntegers L :=
    chosenFinitePlaceLocalizedIntegerRingEquiv
      (K := K) (L := L) v
  let πTarget : 𝒪[E] :=
    algebraMap 𝒪[vK.Completion] 𝒪[E] πBase
  change πTarget ∉
    (IsLocalRing.maximalIdeal 𝒪[E]) ^ 2
  intro hπTargetDeep
  have hπTargetConcrete :
      eTarget πTarget ∈
        (IsLocalRing.maximalIdeal
          (W.adicCompletionIntegers L)) ^ 2 :=
    (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
      eTarget 2 πTarget).2 hπTargetDeep
  have hπTargetField :
      (eTarget πTarget : W.adicCompletion L) =
        (algebraMap L (W.adicCompletion L)
          (algebraMap K L (π : K))) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (localizedCompletionEquivCompletion
              vK (RayClass.adicAbv_isNontrivial v) w
              (algebraMap vK.Completion E
                (πBase : vK.Completion))) =
        _
    rw [(localizedCompletionEquivCompletion
      vK (RayClass.adicAbv_isNontrivial v) w).commutes, hπBase]
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (AbsoluteValue.completionMap
              vK w.1 w.2
              (algebraMap K vK.Completion
                (π : K))) =
        _
    rw [AbsoluteValue.completionMap_coe,
      finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
    rfl
  let targetDVF :
      ValuationTheory.DiscreteValuationField.DVF
        (W.adicCompletion L) :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := Valued.v }
  have hπTargetValuation :
      targetDVF.valuation
          (eTarget πTarget : W.adicCompletion L) =
        WithZero.exp (-1 : ℤ) := by
    rw [hπTargetField]
    change
      Valued.v
          (algebraMap L (W.adicCompletion L)
            (algebraMap K L (π : K))) =
        WithZero.exp (-1 : ℤ)
    calc
      Valued.v
          (algebraMap L (W.adicCompletion L)
            (algebraMap K L (π : K))) =
          W.valuation L (algebraMap K L (π : K)) :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
          W (algebraMap K L (π : K))
      _ =
          (v.valuation K (π : K)) ^
            v.asIdeal.ramificationIdx' W.asIdeal := by
        rw [Ideal.ramificationIdx'_eq_ramificationIdx
          v.asIdeal W.asIdeal v.ne_bot]
        symm
        exact HeightOneSpectrum.valuation_liesOver
          L v W (π : K)
      _ = WithZero.exp (-1 : ℤ) := by
        rw [hglobal, pow_one,
          HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have hπTargetUniformizer :
      targetDVF.valuation.IsUniformizer
        (eTarget πTarget : W.adicCompletion L) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (W.valuedAdicCompletion_surjective L)]
    exact hπTargetValuation
  exact
    (targetDVF.uniformizer_not_mem_maximalIdeal_sq
      hπTargetUniformizer) hπTargetConcrete

/-- Ramification index one at the global centre prevents the image of the
completed base maximal ideal from lying in the square of the target maximal
ideal. -/
theorem chosenFinitePlace_maximalIdeal_map_not_le_sq_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    ¬ (𝓂[ChosenFinitePlaceBaseCompletion (K := K) v] :
          Ideal
            𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]).map
        (algebraMap
          𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
          𝒪[ChosenFinitePlaceLocalizedCompletion
            (K := K) (L := L) v]) ≤
      (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]) ^ 2 := by
  let πData :=
    chosenFinitePlaceCompletionIntegralUniformizer v
  intro hdeep
  apply
    chosenFinitePlace_integral_uniformizer_not_mem_maximalIdeal_sq
      (K := K) (L := L) v
      πData.integer πData.completionInteger
      πData.intValuation_eq_exp_neg_one
      πData.coe_completionInteger hglobal
  exact
    hdeep
      (Ideal.mem_map_of_mem
        (algebraMap
          𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
          𝒪[ChosenFinitePlaceLocalizedCompletion
            (K := K) (L := L) v])
        πData.completionInteger_mem_maximalIdeal)

/-- Ramification index one at the global centre gives ramification index one
for the completed maximal ideals in the multiplicity formulation. -/
theorem chosenFinitePlace_maximalIdeal_ramificationIdx'_eq_one_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    (𝓂[ChosenFinitePlaceBaseCompletion (K := K) v] :
        Ideal
          𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]).ramificationIdx'
      (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]) =
      1 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  change
    (𝓂[vK.Completion] :
        Ideal 𝒪[vK.Completion]).ramificationIdx'
      (𝓂[E] : Ideal 𝒪[E]) = 1
  let :
      IsLocalHom (algebraMap vK.Completion E) :=
    IsLocalRing.instIsLocalHomRingHomOfNontrivial
      (algebraMap vK.Completion E)
  let :
      IsLocalHom
        (algebraMap 𝒪[vK.Completion] 𝒪[E]) :=
    Valuation.HasExtension.instIsLocalHomValuationInteger
  rw [← not_ne_iff,
    Ideal.ramificationIdx'_ne_one_iff
      (IsLocalRing.map_maximalIdeal_le
        (algebraMap 𝒪[vK.Completion] 𝒪[E]))]
  exact
    chosenFinitePlace_maximalIdeal_map_not_le_sq_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v hglobal

omit [FiniteDimensional K L] in
/-- Ideal-theoretic unramifiedness gives ramification index one at the actual
centre of the chosen finite-place extension. -/
theorem finitePlaceExtensionCentre_ramificationIdx_eq_one_of_isUnramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    v.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal =
      1 := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  rw [Ideal.ramificationIdx'_eq_ramificationIdx
    v.asIdeal W.asIdeal v.ne_bot]
  let : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := hunram
  exact Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 K)

/-- Ramification index one at the actual global centre gives ramification
index one for the maximal ideals of the corresponding completed valued-field
extension. -/
theorem chosenFinitePlace_maximalIdeal_ramificationIdx_eq_one_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    (𝓂[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v] :
          Ideal
            𝒪[ChosenFinitePlaceLocalizedCompletion
              (K := K) (L := L) v]).ramificationIdx
        𝒪[ChosenFinitePlaceBaseCompletion (K := K) v] =
      1 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  change
    (𝓂[E] : Ideal 𝒪[E]).ramificationIdx
      𝒪[vK.Completion] = 1
  have hbaseBot :
      (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion]) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (IsLocalRing.maximalIdeal.isMaximal
        𝒪[vK.Completion])
      (IsDiscreteValuationRing.not_isField
        𝒪[vK.Completion])
  let :
      Module.IsTorsionFree vK.Completion E :=
    DivisionSemiring.to_moduleIsTorsionFree
  let :
      Module.IsTorsionFree
        𝒪[vK.Completion] 𝒪[E] :=
    Valuation.HasExtension.instIsTorsionFreeInteger
  let :
      (𝓂[E] : Ideal 𝒪[E]).LiesOver
        (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion]) := by
    exact
      ⟨(Valuation.HasExtension.maximalIdeal_comap_algebraMap_eq_maximalIdeal
        (ValuativeRel.valuation vK.Completion)
        (ValuativeRel.valuation E)).symm⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx
    (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion])
    (𝓂[E] : Ideal 𝒪[E]) hbaseBot]
  exact
    chosenFinitePlace_maximalIdeal_ramificationIdx'_eq_one_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v hglobal

/-- Ramification index one at the actual global centre implies
unramifiedness of the corresponding completed valued-field extension. -/
theorem chosenFinitePlaceIsUnramified_of_centre_ramificationIdx_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hglobal :
      v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal =
        1) :
    ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  change
    IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      (ChosenFinitePlaceBaseCompletion (K := K) v)
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v)
  refine
    { maximalIdeal_ramificationIdx_eq_one := ?_ }
  exact
    chosenFinitePlace_maximalIdeal_ramificationIdx_eq_one_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v hglobal

/-- Algebraic unramifiedness of the centre of the chosen extension
implies unramifiedness of the corresponding completed valued-field
extension. -/
theorem chosenFinitePlaceIsUnramified_of_isUnramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  apply
    chosenFinitePlaceIsUnramified_of_centre_ramificationIdx_eq_one
      (K := K) (L := L) v
  exact
    finitePlaceExtensionCentre_ramificationIdx_eq_one_of_isUnramifiedAt
      (K := K) (L := L) v hunram

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.CompletionToIdeal
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# From completed to ideal-theoretic unramifiedness

This file recovers ideal-theoretic unramifiedness from the actual chosen
localized completion and propagates it to every place above the base place in
a finite Galois extension.
-/

open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The actual image of the chosen global integral uniformizer in the
integer ring of the chosen localized completion. -/
noncomputable def chosenFinitePlaceTargetIntegralUniformizer
    (v : HeightOneSpectrum (𝓞 K)) :
    𝒪[ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v] :=
  algebraMap
      𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]
      𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v]
    (chosenFinitePlaceCompletionIntegralUniformizer v).completionInteger

omit [NumberField L] in
/-- In an unramified chosen localized completion, the canonical global
integral uniformizer remains a uniformizer after scalar extension. -/
theorem chosenFinitePlace_integralUniformizer_map_isUniformizer
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    (ValuativeRel.valuation
      (ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) v)).IsUniformizer
      ((chosenFinitePlaceTargetIntegralUniformizer
          (K := K) (L := L) v :
        𝒪[ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) v]) :
        ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) v) := by
  let vK := HeightOneSpectrum.adicAbv K v
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let :
      IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        vK.Completion E := by
    simpa [ChosenFinitePlaceIsUnramified] using hunram
  let πData :=
    chosenFinitePlaceCompletionIntegralUniformizer v
  let baseDVF :
      ValuationTheory.DiscreteValuationField.DVF
        vK.Completion :=
    { ValueGroup := ValuativeRel.ValueGroupWithZero vK.Completion
      valuation := ValuativeRel.valuation vK.Completion }
  have hpiBaseMaximalIdeal :
      (𝓂[vK.Completion] :
          Ideal 𝒪[vK.Completion]) =
        Ideal.span ({πData.completionInteger} :
          Set 𝒪[vK.Completion]) :=
    baseDVF.maximalIdeal_eq_span_uniformizer
      πData.completionInteger_isUniformizer
  let integerMap :
      𝒪[vK.Completion] →+* 𝒪[E] :=
    algebraMap 𝒪[vK.Completion] 𝒪[E]
  let πTarget : 𝒪[E] :=
    integerMap πData.completionInteger
  have hpiTargetMaximalIdeal :
      (𝓂[E] : Ideal 𝒪[E]) =
        Ideal.span ({πTarget} : Set 𝒪[E]) := by
    calc
      (𝓂[E] : Ideal 𝒪[E]) =
          Ideal.map
            integerMap
            (𝓂[vK.Completion] :
              Ideal 𝒪[vK.Completion]) :=
        (maximalIdeal_map_eq_maximalIdeal_of_unramifiedValuation
          vK.Completion E).symm
      _ =
          Ideal.map
            integerMap
            (Ideal.span ({πData.completionInteger} :
              Set 𝒪[vK.Completion])) := by
        exact congrArg
          (Ideal.map integerMap)
          hpiBaseMaximalIdeal
      _ = Ideal.span ({πTarget} : Set 𝒪[E]) := by
        rw [Ideal.map_span, Set.image_singleton]
  let targetDVF :
      ValuationTheory.DiscreteValuationField.DVF E :=
    { ValueGroup := ValuativeRel.ValueGroupWithZero E
      valuation := ValuativeRel.valuation E }
  change
    targetDVF.valuation.IsUniformizer
      (πTarget : E)
  exact
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := targetDVF.valuation) hpiTargetMaximalIdeal

/-- Completed unramifiedness forces ramification index one at the actual
global centre of the chosen finite-place extension. -/
theorem
    finitePlaceExtensionCentre_ramificationIdx'_eq_one_of_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    v.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal =
      1 := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let E :=
    ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) v
  let πData :=
    chosenFinitePlaceCompletionIntegralUniformizer v
  let πTarget : 𝒪[E] :=
    chosenFinitePlaceTargetIntegralUniformizer
      (K := K) (L := L) v
  let eTarget :
      𝒪[E] ≃+* W.adicCompletionIntegers L :=
    chosenFinitePlaceLocalizedIntegerRingEquiv
      (K := K) (L := L) v
  have hpiTargetConcreteIrreducible :
      Irreducible (eTarget πTarget) := by
    apply (MulEquiv.irreducible_iff eTarget.toMulEquiv).2
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    let targetIntrinsicDVF :
        ValuationTheory.DiscreteValuationField.DVF E :=
      { ValueGroup := ValuativeRel.ValueGroupWithZero E
        valuation := ValuativeRel.valuation E }
    exact
      targetIntrinsicDVF.maximalIdeal_eq_span_uniformizer
        (by
          simpa only [πTarget] using
            chosenFinitePlace_integralUniformizer_map_isUniformizer
              (K := K) (L := L) v hunram)
  let targetDVF :
      ValuationTheory.DiscreteValuationField.DVF
        (W.adicCompletion L) :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := Valued.v }
  have hpiTargetConcreteUniformizer :
      targetDVF.valuation.IsUniformizer
        ((eTarget πTarget :
          W.adicCompletionIntegers L) :
          W.adicCompletion L) :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := targetDVF.valuation)
      hpiTargetConcreteIrreducible.maximalIdeal_eq
  have hpiTargetConcreteValuation :
      targetDVF.valuation
          ((eTarget πTarget :
            W.adicCompletionIntegers L) :
            W.adicCompletion L) =
        WithZero.exp (-1 : ℤ) := by
    have h := hpiTargetConcreteUniformizer
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (W.valuedAdicCompletion_surjective L)] at h
    exact h
  have hpiTargetField :
      (eTarget πTarget : W.adicCompletion L) =
        algebraMap L (W.adicCompletion L)
          (algebraMap K L (πData.integer : K)) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (localizedCompletionEquivCompletion
              vK (RayClass.adicAbv_isNontrivial v) w
              (algebraMap vK.Completion E
                (πData.completionInteger :
                  vK.Completion))) =
        _
    rw [(localizedCompletionEquivCompletion
      vK (RayClass.adicAbv_isNontrivial v) w).commutes,
      πData.coe_completionInteger]
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (AbsoluteValue.completionMap
              vK w.1 w.2
              (algebraMap K vK.Completion
                (πData.integer : K))) =
        _
    rw [AbsoluteValue.completionMap_coe,
      finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
    rfl
  have hmapPi :
      finitePlaceExtensionAdicCompletionMap K L v w
          (algebraMap K (v.adicCompletion K)
            (πData.integer : K)) =
        (eTarget πTarget : W.adicCompletion L) := by
    rw [hpiTargetField]
    change
      finitePlaceExtensionAdicCompletionMap K L v w
          ((πData.integer : K) : v.adicCompletion K) =
        ((algebraMap K L (πData.integer : K) : L) :
          W.adicCompletion L)
    exact
      finitePlaceExtensionAdicCompletionMap_coe
        K L v w (πData.integer : K)
  have hpiConcreteValuation :
      Valued.v
          (algebraMap K (v.adicCompletion K)
            (πData.integer : K)) =
        WithZero.exp (-1 : ℤ) := by
    change
      Valued.v
          (πData.integer : v.adicCompletion K) =
        WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap,
      πData.intValuation_eq_exp_neg_one]
  let eGlobal : ℕ :=
    v.asIdeal.ramificationIdx' W.asIdeal
  have hvalued :
      WithZero.exp (-1 : ℤ) =
        WithZero.exp (-1 : ℤ) ^ eGlobal := by
    calc
      WithZero.exp (-1 : ℤ) =
          Valued.v
            (eTarget πTarget :
              W.adicCompletion L) :=
        hpiTargetConcreteValuation.symm
      _ =
          Valued.v
            (finitePlaceExtensionAdicCompletionMap
              K L v w
              (algebraMap K (v.adicCompletion K)
                (πData.integer : K))) := by
        exact congrArg
          (fun x : W.adicCompletion L => Valued.v x)
          hmapPi.symm
      _ =
          Valued.v
              (algebraMap K (v.adicCompletion K)
                (πData.integer : K)) ^
            eGlobal := by
        exact
          finitePlaceExtensionAdicCompletionMap_valued
              K L v w
              (algebraMap K (v.adicCompletion K)
                (πData.integer : K))
      _ = WithZero.exp (-1 : ℤ) ^ eGlobal := by
        exact congrArg (fun z => z ^ eGlobal)
          hpiConcreteValuation
  have hexp :
      WithZero.exp (-1 : ℤ) =
        WithZero.exp (-(eGlobal : ℤ)) := by
    calc
      WithZero.exp (-1 : ℤ) =
          WithZero.exp (-1 : ℤ) ^ eGlobal :=
        hvalued
      _ =
          WithZero.exp (eGlobal • (-1 : ℤ)) :=
        (WithZero.exp_nsmul _ _).symm
      _ =
          WithZero.exp (-(eGlobal : ℤ)) := by
        congr 1
        simp
  have hint :
      (-1 : ℤ) = -(eGlobal : ℤ) :=
    WithZero.exp_injective hexp
  have heGlobal : eGlobal = 1 := by
    have heInt : (1 : ℤ) = (eGlobal : ℤ) :=
      neg_injective hint
    exact_mod_cast heInt.symm
  exact heGlobal

/-- Unramifiedness of the actual chosen localized completion forces
ideal-theoretic unramifiedness at its global centre. -/
theorem isUnramifiedAt_of_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    Algebra.IsUnramifiedAt (𝓞 K)
      (finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v)).asIdeal := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  have hBasePrime :
      W.asIdeal.under (𝓞 K) ≠ ⊥ := by
    rw [← W.asIdeal.over_def v.asIdeal]
    exact v.ne_bot
  let : Finite ((𝓞 K) ⧸ W.asIdeal.under (𝓞 K)) :=
    Ring.HasFiniteQuotients.finiteQuotient hBasePrime
  let :
      PerfectField
        (W.asIdeal.under (𝓞 K)).ResidueField :=
    PerfectField.ofFinite
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx
    v.asIdeal W.asIdeal v.ne_bot]
  exact
    finitePlaceExtensionCentre_ramificationIdx'_eq_one_of_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v hunram

/-- In a finite Galois number-field extension, completed unramifiedness at
the chosen place implies ideal-theoretic unramifiedness at every finite place
above the same base place. -/
theorem
    isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (P : HeightOneSpectrum (𝓞 L))
    (hP : finitePlaceBelow (K := K) P = v)
    (hunram :
      ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup
        (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let : P.asIdeal.LiesOver v.asIdeal := by
    constructor
    have h := congrArg HeightOneSpectrum.asIdeal hP
    simpa only [finitePlaceBelow_asIdeal] using h.symm
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  have hChosen :
      Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal :=
    isUnramifiedAt_of_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v hunram
  have hChosenRamification :
      W.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    let : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal :=
      hChosen
    exact Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 K)
  have hRamification :
      P.asIdeal.ramificationIdx (𝓞 K) =
        W.asIdeal.ramificationIdx (𝓞 K) :=
    HilbertRamification.Dedekind.dedekindRamification_ramificationIdx_eq
      v.asIdeal P.asIdeal W.asIdeal (L ≃ₐ[K] L)
  have hWBasePrime :
      W.asIdeal.under (𝓞 K) ≠ ⊥ := by
    rw [← W.asIdeal.over_def v.asIdeal]
    exact v.ne_bot
  let : Finite ((𝓞 K) ⧸ W.asIdeal.under (𝓞 K)) :=
    Ring.HasFiniteQuotients.finiteQuotient hWBasePrime
  let :
      PerfectField
        (W.asIdeal.under (𝓞 K)).ResidueField :=
    PerfectField.ofFinite
  have hPBasePrime :
      P.asIdeal.under (𝓞 K) ≠ ⊥ := by
    rw [← P.asIdeal.over_def v.asIdeal]
    exact v.ne_bot
  let : Finite ((𝓞 K) ⧸ P.asIdeal.under (𝓞 K)) :=
    Ring.HasFiniteQuotients.finiteQuotient hPBasePrime
  let :
      PerfectField
        (P.asIdeal.under (𝓞 K)).ResidueField :=
    PerfectField.ofFinite
  apply Ideal.ramificationIdx_eq_one_iff.mp
  exact hRamification.trans hChosenRamification

end

end
