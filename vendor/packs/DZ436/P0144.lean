-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.Galois.Basic
public import DZ436.P0111
public import DZ436.P0116
public import DZ436.P0105
public import DZ436.P0101
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import DZ436.P0059
public import DZ436.P0062
public import DZ436.P0122
public import DZ436.P0139
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import DZ436.P0125
public import DZ436.P0140
public import DZ436.P0093
public import Mathlib.NumberTheory.RamificationInertia.Unramified

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.FixedFieldLattice
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Fixed fields and subgroup lattice operations

Small order-theoretic facts about fixed fields of automorphism subgroups.
They do not depend on class field theory and belong with the general Galois
infrastructure rather than a concrete reciprocity construction.
-/

namespace IntermediateField

/-- Fixed fields turn a supremum of automorphism subgroups into the
intersection of their fixed fields. -/
theorem fixedField_sup_eq_inf
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (S T : Subgroup (Gal(Ω / k))) :
    IntermediateField.fixedField (S ⊔ T) =
      IntermediateField.fixedField S ⊓ IntermediateField.fixedField T := by
  apply le_antisymm
  · exact le_inf
      (IntermediateField.fixedField_le le_sup_left)
      (IntermediateField.fixedField_le le_sup_right)
  · intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    let stabilizer : Subgroup (Gal(Ω / k)) :=
      MulAction.stabilizer (Gal(Ω / k)) x
    have hS : S ≤ stabilizer := by
      intro τ hτ
      change τ x = x
      exact (IntermediateField.mem_fixedField_iff S x).1 hx.1 τ hτ
    have hT : T ≤ stabilizer := by
      intro τ hτ
      change τ x = x
      exact (IntermediateField.mem_fixedField_iff T x).1 hx.2 τ hτ
    have hfix : σ ∈ stabilizer := (sup_le hS hT) hσ
    exact hfix

end IntermediateField

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.FiniteNormArithmetic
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
# Finite-place arithmetic of idele norms

This file relates the finite components of the ordinary idele norm to local
orders and positive prime norms. It also proves the degree formula for the
finite positive norm under scalar extension.
-/

open scoped BigOperators NNReal NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations
open Function

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

private theorem finprod_over_fibers
    {α β G : Type*} [CommMonoid G]
    (g : α → β) (f : α → G)
    (hf : HasFiniteMulSupport f) :
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
      ∏ᶠ x : α, f x := by
  classical
  let s := hf.toFinset
  have hFiber (b : β) :
      (∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ x ∈ s with g x = b, f x := by
    rw [finprod_eq_prod_of_mulSupport_subset
      (fun x : {x : α // g x = b} => f x.1)
      (s := s.subtype fun x => g x = b)]
    · simp only [Finset.prod_subtype_eq_prod_filter]
    · intro x hx
      change x ∈ s.subtype (fun x => g x = b)
      change f x.1 ≠ 1 at hx
      exact Finset.mem_subtype.mpr (hf.mem_toFinset.2 hx)
  calc
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ᶠ b : β,
          ∏ x ∈ s with g x = b, f x :=
      finprod_congr hFiber
    _ = ∏ x ∈ s, f x := by
      rw [finprod_eq_prod_of_mulSupport_subset _
        (s.mulSupport_of_fiberwise_prod_subset_image f g)]
      exact
        Finset.prod_fiberwise_of_maps_to
          (t := s.image g)
          (fun x hx => Finset.mem_image_of_mem g hx) f
    _ = ∏ᶠ x : α, f x :=
      (finprod_eq_prod f hf).symm

/-- A finite idele norm is its finitely supported product of local prime
norms raised to the corresponding local orders. -/
private theorem finiteAbsoluteNorm_eq_finprod
    (a : FiniteIdeleGroup K) :
    FiniteIdeleGroup.absoluteNorm a =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        FiniteIdeleGroup.primeNorm v ^
          (FiniteIdeleGroup.localOrder v (a v)).toAdd := by
  classical
  let e := (FiniteIdeleGroup.valuationVector a).toAdd
  have heval (v : HeightOneSpectrum (𝓞 K)) :
      e v =
        (FiniteIdeleGroup.localOrder v (a v)).toAdd := by
    simpa only [e] using
      FiniteIdeleGroup.valuationVector_apply a v
  have hsupport :
      mulSupport
          (fun v : HeightOneSpectrum (𝓞 K) =>
            FiniteIdeleGroup.primeNorm v ^ e v) ⊆
        e.support := by
    intro v hv
    by_contra hmem
    have hev : e v = 0 :=
      Finsupp.notMem_support_iff.mp hmem
    exact hv (by simp [hev])
  rw [FiniteIdeleGroup.absoluteNorm_apply]
  change
    e.prod
        (fun v n => FiniteIdeleGroup.primeNorm v ^ n) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        FiniteIdeleGroup.primeNorm v ^
          (FiniteIdeleGroup.localOrder v (a v)).toAdd
  calc
    e.prod
          (fun v n => FiniteIdeleGroup.primeNorm v ^ n) =
        ∏ v ∈ e.support,
          FiniteIdeleGroup.primeNorm v ^ e v := rfl
    _ =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          FiniteIdeleGroup.primeNorm v ^ e v :=
      (finprod_eq_prod_of_mulSupport_subset _ hsupport).symm
    _ =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          FiniteIdeleGroup.primeNorm v ^
            (FiniteIdeleGroup.localOrder v (a v)).toAdd :=
      finprod_congr fun v => by rw [heval]

omit [FiniteDimensional K L] in
/-- The positive prime norm upstairs is the inertia-degree power of the
positive prime norm below. -/
theorem primeNorm_above
    (v₀ : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀}) :
    FiniteIdeleGroup.primeNorm W.1 =
      FiniteIdeleGroup.primeNorm v₀ ^
        W.1.asIdeal.inertiaDeg (𝓞 K) := by
  let : W.1.asIdeal.LiesOver v₀.asIdeal := by
    constructor
    exact congrArg HeightOneSpectrum.asIdeal W.2.symm
  apply Units.ext
  apply NNReal.eq
  change
    (Ideal.absNorm W.1.asIdeal : ℝ) =
      (Ideal.absNorm v₀.asIdeal : ℝ) ^
        W.1.asIdeal.inertiaDeg (𝓞 K)
  exact_mod_cast
    (Ideal.absNorm_pow_inertiaDeg
      v₀.asIdeal W.1.asIdeal).symm

/-- An integer power of a commutative-group element carries a finite sum
of exponents to the corresponding finite product. -/
private theorem zpow_finset_sum
    {G : Type*} [CommGroup G]
    {ι : Type*} (g : G) (s : Finset ι) (e : ι → ℤ) :
    g ^ (∑ i ∈ s, e i) =
      ∏ i ∈ s, g ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      simp [hi, ih, zpow_add]

/-- The order of a finite component of the ordinary idele norm is the sum
of the upstairs orders weighted by their inertia degrees. -/
theorem finiteComponentOrder_norm
    (v₀ : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup L) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v₀
    letI :=
      completionTensorDecomposition_extensionFintype
        (K := K) (L := L) vK hvK
    let eAbove :=
      finitePlaceExtensionEquivAbove
        (K := K) (L := L) v₀
    letI : Fintype {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀} :=
      Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
    letI : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀},
        Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K L v₀ W).toAlgebra
    (FiniteIdeleGroup.localOrder v₀
      (finiteComponent v₀ (norm K L a))).toAdd =
      ∑ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
        (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          (FiniteIdeleGroup.localOrder W.1
            (finiteComponent W.1 a)).toAdd := by
  classical
  dsimp only
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v₀
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀} :=
    Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v₀},
      Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K L v₀ W).toAlgebra
  have hcomponent :
      finiteComponent v₀ (norm K L a) =
        ∏ W : {W : HeightOneSpectrum (𝓞 L) //
            _root_.finitePlaceBelow (K := K) W = v₀},
          LocalFieldTheory.normUnits
            (v₀.adicCompletion K) (W.1.adicCompletion L)
            (finiteComponent W.1 a) := by
    simpa only using
      finiteComponent_norm_eq_prod (K := K) (L := L) v₀ a
  rw [hcomponent]
  rw [map_prod]
  change
    (∑ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v₀},
      (FiniteIdeleGroup.localOrder v₀
        (LocalFieldTheory.normUnits
          (v₀.adicCompletion K) (W.1.adicCompletion L)
          (finiteComponent W.1 a))).toAdd) =
      ∑ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
        (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          (FiniteIdeleGroup.localOrder W.1
            (finiteComponent W.1 a)).toAdd
  apply Finset.sum_congr rfl
  intro W _
  exact
    FiniteIdeleGroup.localOrder_normUnits
      K L v₀ W (finiteComponent W.1 a)

/-- The finite positive idele norm is preserved by the ordinary idele
norm. -/
theorem finiteAbsoluteNorm_norm
    (a : IdeleGroup L) :
    FiniteIdeleGroup.absoluteNorm (norm K L a).2 =
      FiniteIdeleGroup.absoluteNorm a.2 := by
  classical
  rw [finiteAbsoluteNorm_eq_finprod
      (K := K) ((norm K L a).2),
    finiteAbsoluteNorm_eq_finprod
      (K := L) a.2]
  have hfinite :
      HasFiniteMulSupport
        (fun W : HeightOneSpectrum (𝓞 L) =>
          FiniteIdeleGroup.primeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd) := by
    refine
      ((FiniteIdeleGroup.valuationVector a.2).toAdd.support.finite_toSet).subset
        ?_
    intro W hW
    by_contra hmem
    have hzero :
      (FiniteIdeleGroup.localOrder W
          (finiteComponent W a)).toAdd = 0 := by
      change (FiniteIdeleGroup.valuationVector a.2).toAdd W = 0
      exact Finsupp.notMem_support_iff.mp hmem
    apply hW
    change FiniteIdeleGroup.primeNorm W ^
      (FiniteIdeleGroup.localOrder W (finiteComponent W a)).toAdd = 1
    rw [hzero, zpow_zero]
  calc
    (∏ᶠ v₀ : HeightOneSpectrum (𝓞 K),
        FiniteIdeleGroup.primeNorm v₀ ^
          (FiniteIdeleGroup.localOrder v₀
            (finiteComponent v₀ (norm K L a))).toAdd) =
        ∏ᶠ v₀ : HeightOneSpectrum (𝓞 K),
          ∏ᶠ W : {W : HeightOneSpectrum (𝓞 L) //
              _root_.finitePlaceBelow (K := K) W = v₀},
            FiniteIdeleGroup.primeNorm W.1 ^
              (FiniteIdeleGroup.localOrder W.1
                (finiteComponent W.1 a)).toAdd := by
      apply finprod_congr
      intro v₀
      let vK := HeightOneSpectrum.adicAbv K v₀
      let hvK : vK.IsNontrivial :=
        RayClass.adicAbv_isNontrivial v₀
      let :=
        completionTensorDecomposition_extensionFintype
          (K := K) (L := L) vK hvK
      let eAbove :=
        finitePlaceExtensionEquivAbove
          (K := K) (L := L) v₀
      let : Fintype {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀} :=
        Fintype.ofEquiv (AbsoluteValueExtension vK L) eAbove
      let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v₀},
          Algebra (v₀.adicCompletion K) (W.1.adicCompletion L) :=
        fun W =>
          (finitePlaceAdicCompletionMap
            K L v₀ W).toAlgebra
      calc
        FiniteIdeleGroup.primeNorm v₀ ^
              (FiniteIdeleGroup.localOrder v₀
                (finiteComponent v₀ (norm K L a))).toAdd =
            FiniteIdeleGroup.primeNorm v₀ ^
              (∑ W : {W : HeightOneSpectrum (𝓞 L) //
                    _root_.finitePlaceBelow (K := K) W = v₀},
                (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.1
                    (finiteComponent W.1 a)).toAdd) := by
          rw [finiteComponentOrder_norm K L v₀ a]
        _ =
            ∏ W : {W : HeightOneSpectrum (𝓞 L) //
                _root_.finitePlaceBelow (K := K) W = v₀},
              FiniteIdeleGroup.primeNorm v₀ ^
                ((W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.1
                    (finiteComponent W.1 a)).toAdd) := by
          simpa using
            zpow_finset_sum
              (FiniteIdeleGroup.primeNorm v₀)
              Finset.univ
              (fun W : {W : HeightOneSpectrum (𝓞 L) //
                  _root_.finitePlaceBelow (K := K) W = v₀} =>
                (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
                  (FiniteIdeleGroup.localOrder W.1
                    (finiteComponent W.1 a)).toAdd)
        _ =
            ∏ W : {W : HeightOneSpectrum (𝓞 L) //
                _root_.finitePlaceBelow (K := K) W = v₀},
              FiniteIdeleGroup.primeNorm W.1 ^
                (FiniteIdeleGroup.localOrder W.1
                  (finiteComponent W.1 a)).toAdd := by
          apply Finset.prod_congr rfl
          intro W _
          rw [zpow_mul, zpow_natCast,
            ← primeNorm_above (K := K) (L := L) v₀ W]
        _ =
            ∏ᶠ W : {W : HeightOneSpectrum (𝓞 L) //
                _root_.finitePlaceBelow (K := K) W = v₀},
              FiniteIdeleGroup.primeNorm W.1 ^
                (FiniteIdeleGroup.localOrder W.1
                  (finiteComponent W.1 a)).toAdd :=
          (finprod_eq_prod_of_fintype _).symm
    _ =
        ∏ᶠ W : HeightOneSpectrum (𝓞 L),
          FiniteIdeleGroup.primeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd :=
      finprod_over_fibers
        (_root_.finitePlaceBelow (K := K))
        (fun W : HeightOneSpectrum (𝓞 L) =>
          FiniteIdeleGroup.primeNorm W ^
            (FiniteIdeleGroup.localOrder W
              (finiteComponent W a)).toAdd)
        hfinite

omit [FiniteDimensional K L] in
/-- Extending a prime fractional ideal raises its positive absolute norm
to the degree of the number-field extension. -/
theorem fractionalIdealAbsoluteNorm_extension_prime
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    FractionalIdealGroup.absoluteNorm
        (FractionalIdealGroup.extension K L
          (FractionalIdealGroup.prime v₀)) =
      FractionalIdealGroup.absoluteNorm
          (FractionalIdealGroup.prime v₀) ^
        Module.finrank K L := by
  let : Algebra
      (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.liftAlgebra _ _
  have hfinrank :
      Module.finrank
          (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) =
        Module.finrank K L := by
    exact
      Algebra.finrank_eq_of_equiv_equiv
        (FractionRing.algEquiv (𝓞 K) K).toRingEquiv
        (FractionRing.algEquiv (𝓞 L) L).toRingEquiv
        (by
          ext x
          exact IsFractionRing.algEquiv_commutes
            (FractionRing.algEquiv (𝓞 K) K)
            (FractionRing.algEquiv (𝓞 L) L) x)
  have hIdeal :
      Ideal.absNorm
          (v₀.asIdeal.map
            (algebraMap (𝓞 K) (𝓞 L))) =
        Ideal.absNorm v₀.asIdeal ^ Module.finrank K L := by
    simpa only [
      ← IsFractionRing.finrank_eq
        (𝓞 K) (FractionRing (𝓞 K))
        (𝓞 L) (FractionRing (𝓞 L)),
      hfinrank] using
      (Ideal.absNorm_algebraMap
        (𝓞 K) (𝓞 L) v₀.asIdeal)
  have hFractional :
      FractionalIdeal.absNorm
          ((FractionalIdealGroup.extension K L
              (FractionalIdealGroup.prime v₀) :
                FractionalIdealGroup L) :
            FractionalIdeal (nonZeroDivisors (𝓞 L)) L) =
        FractionalIdeal.absNorm
            ((FractionalIdealGroup.prime v₀ :
                FractionalIdealGroup K) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
          Module.finrank K L := by
    have hprime :
        ((FractionalIdealGroup.prime v₀ : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (v₀.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := rfl
    rw [FractionalIdealGroup.extension_prime_val,
      FractionalIdeal.coeIdeal_absNorm, hprime,
      FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast hIdeal
  apply Units.ext
  apply NNReal.eq
  change
    ((FractionalIdeal.absNorm
        ((FractionalIdealGroup.extension K L
            (FractionalIdealGroup.prime v₀) :
              FractionalIdealGroup L) :
          FractionalIdeal (nonZeroDivisors (𝓞 L)) L) : ℚ) : ℝ) =
      ((FractionalIdeal.absNorm
          ((FractionalIdealGroup.prime v₀ :
              FractionalIdealGroup K) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) ^
        Module.finrank K L
  exact_mod_cast hFractional

omit [FiniteDimensional K L] in
/-- Extension of a nonzero fractional ideal raises its positive absolute
norm to the degree of the number-field extension. -/
private theorem fractionalIdealAbsoluteNorm_extension
    (I : FractionalIdealGroup K) :
    FractionalIdealGroup.absoluteNorm
        (FractionalIdealGroup.extension K L I) =
      FractionalIdealGroup.absoluteNorm I ^
        Module.finrank K L := by
  let left :
      FractionalIdealGroup K →* ℝ≥0ˣ :=
    (FractionalIdealGroup.absoluteNorm (K := L)).comp
      (FractionalIdealGroup.extension K L)
  let right :
      FractionalIdealGroup K →* ℝ≥0ˣ :=
    (powMonoidHom (Module.finrank K L) :
      ℝ≥0ˣ →* ℝ≥0ˣ).comp
        (FractionalIdealGroup.absoluteNorm (K := K))
  have hprime (v₀ : HeightOneSpectrum (𝓞 K)) :
      left (FractionalIdealGroup.prime v₀) =
        right (FractionalIdealGroup.prime v₀) := by
    simpa only [left, right, MonoidHom.comp_apply,
      powMonoidHom_apply] using
      fractionalIdealAbsoluteNorm_extension_prime
        (K := K) (L := L) v₀
  obtain ⟨e, rfl⟩ :=
    FractionalIdealGroup.factorization_surjective
      (K := K) I
  change
    left (FractionalIdealGroup.factorization e) =
      right (FractionalIdealGroup.factorization e)
  rw [FractionalIdealGroup.factorization,
    MonoidHom.mk'_apply, map_finsuppProd,
    map_finsuppProd]
  apply Finsupp.prod_congr
  intro v₀ _
  simpa only [FractionalIdealGroup.primePowerHom,
    MonoidHom.mk'_apply, toAdd_ofAdd, map_zpow] using
    congrArg
      (fun z : ℝ≥0ˣ => z ^ e.toAdd v₀)
      (hprime v₀)

/-- Scalar extension raises the finite positive idele norm to the degree
of the number-field extension. -/
theorem finiteAbsoluteNorm_extension
    (a : IdeleGroup K) :
    FiniteIdeleGroup.absoluteNorm
        (extension K L a).2 =
      FiniteIdeleGroup.absoluteNorm a.2 ^
        Module.finrank K L := by
  rw [FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm,
    show FiniteIdeleGroup.fractionalIdeal (extension K L a).2 =
      FractionalIdealGroup.extension K L
        (FiniteIdeleGroup.fractionalIdeal a.2) by
      change IdeleGroup.fractionalIdeal (extension K L a) =
        FractionalIdealGroup.extension K L
          (IdeleGroup.fractionalIdeal a)
      exact IdeleGroup.fractionalIdeal_extension K L a,
    fractionalIdealAbsoluteNorm_extension,
    ← FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm]

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.ExtensionBehavior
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
# Scalar-extension behavior of idele norms

Scalar extension raises the finite, archimedean, and absolute idele norms to
the degree of the number-field extension. The rational relative-idele
base-change realization is included as the endpoint used by cyclotomic
reciprocity.
-/

open scoped BigOperators Classical NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

omit [NumberField L] in
private theorem infinitePlaceCompletionMap_isometry
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    [W.1.LiesOver v₀.1] :
    Isometry
      (AbsoluteValue.Completion.map v₀.1 W.1) := by
  have hw : W.comap (algebraMap K L) = v₀ :=
    InfinitePlace.LiesOver.comap_eq W v₀
  have hwabs : AbsoluteValue.Extends v₀.1 W.1 :=
    fun x => congrArg (fun q : InfinitePlace K => q.1 x) hw
  letI : Algebra v₀.1.Completion W.1.Completion :=
    AbsoluteValue.completionAlgebra v₀.1 W.1 hwabs
  have hcomm :
      (AbsoluteValue.completionMap v₀.1 W.1 hwabs).comp
          (infinitePlaceCompletionAlgEquiv v₀).toRingEquiv.toRingHom =
        (infinitePlaceCompletionAlgEquiv W).toRingEquiv.toRingHom.comp
          (AbsoluteValue.Completion.map v₀.1 W.1) :=
    infinitePlaceCompletionAlgEquiv_algebraMap v₀ W hw
  have h :
      Isometry ((infinitePlaceCompletionAlgEquiv W).toRingEquiv.toRingHom.comp
        (AbsoluteValue.Completion.map v₀.1 W.1)) := by
    rw [← hcomm]
    exact
      (AbsoluteValue.completionMap_isometry v₀.1 W.1 hwabs).comp
        (InfinitePlace.Completion.isometryEquivCompletion v₀).isometry
  intro x y
  exact
    ((InfinitePlace.Completion.isometryEquivCompletion W).isometry _ _).symm.trans
      (h x y)

omit [NumberField L] in
/-- Mapping a unit along an infinite-place completion map preserves its
positive norm. -/
private theorem nnnormUnitHom_infinitePlaceCompletionMap
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    [W.1.LiesOver v₀.1]
    (x : v₀.Completionˣ) :
    nnnormUnitHom W.Completion
        (Units.map
          (AbsoluteValue.Completion.map v₀.1 W.1) x) =
      nnnormUnitHom v₀.Completion x := by
  apply Units.ext
  change
    ‖AbsoluteValue.Completion.map v₀.1 W.1 (x : v₀.Completion)‖₊ =
      ‖(x : v₀.Completion)‖₊
  apply NNReal.eq
  exact
    (infinitePlaceCompletionMap_isometry
      (K := K) (L := L) v₀ W).norm_map_of_map_zero
      (map_zero
        (AbsoluteValue.Completion.map v₀.1 W.1))
      (x : v₀.Completion)

/-- The fiber of restriction of infinite places is the set of places
lying over the chosen base place. -/
 noncomputable def infinitePlaceFiberEquivPlacesOver
    (v₀ : InfinitePlace K) :
    {W : InfinitePlace L //
      _root_.infinitePlaceBelow (K := K) W = v₀} ≃
      {W : InfinitePlace L // W ∈ v₀.placesOver L} where
  toFun W :=
    ⟨W.1, ⟨congrArg (fun v : InfinitePlace K => v.1) W.2⟩⟩
  invFun W :=
    ⟨W.1, by
      change W.1.comap (algebraMap K L) = v₀
      let : W.1.1.LiesOver v₀.1 := W.2
      exact InfinitePlace.LiesOver.comap_eq W.1 v₀⟩
  left_inv W := Subtype.ext rfl
  right_inv W := Subtype.ext rfl

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- The archimedean multiplicity upstairs is the base multiplicity
times the local inertia degree. -/
private theorem infinitePlace_mult_eq_base_mult_mul_inertiaDeg
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    (hW : W ∈ v₀.placesOver L) :
    W.mult = v₀.mult * v₀.inertiaDeg W := by
  let : W.1.LiesOver v₀.1 := hW
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.isReal_or_isComplex with hWReal | hWComplex
    · have hUnramified : W.IsUnramified K :=
        InfinitePlace.isUnramified_iff.mpr (Or.inl hWReal)
      rw [InfinitePlace.mult_isReal ⟨W, hWReal⟩,
        InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.inertiaDeg_eq_one
          ⟨hW, hUnramified⟩]
    · have hComapReal :
          (W.comap (algebraMap K L)).IsReal := by
        rw [InfinitePlace.LiesOver.comap_eq W v₀]
        exact hvReal
      have hRamified : W.IsRamified K :=
        InfinitePlace.isRamified_iff.mpr
          ⟨hWComplex, hComapReal⟩
      rw [InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
        InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.inertiaDeg_eq_two
          ⟨hW, hRamified⟩]
  · have hWComplex :
        W.IsComplex :=
      InfinitePlace.LiesOver.isComplex_of_isComplex_under
        W hvComplex
    have hComapComplex :
        (W.comap (algebraMap K L)).IsComplex := by
      rw [InfinitePlace.LiesOver.comap_eq W v₀]
      exact hvComplex
    have hUnramified : W.IsUnramified K :=
      InfinitePlace.isUnramified_iff.mpr
        (Or.inr hComapComplex)
    rw [InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
      InfinitePlace.mult_isComplex ⟨v₀, hvComplex⟩,
      InfinitePlace.inertiaDeg_eq_one
        ⟨hW, hUnramified⟩]

omit [FiniteDimensional K L] in
/-- The inertia degrees in a restriction fiber sum to the global
extension degree. -/
private theorem infinitePlaceFiber_inertiaDeg_sum
    (v₀ : InfinitePlace K) :
    ∑ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀},
      v₀.inertiaDeg W.1 =
        Module.finrank K L := by
  classical
  calc
    (∑ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v₀},
        v₀.inertiaDeg W.1) =
        ∑ W : {W : InfinitePlace L //
            W ∈ v₀.placesOver L},
          v₀.inertiaDeg W.1 :=
      Fintype.sum_equiv
        (infinitePlaceFiberEquivPlacesOver
          (K := K) (L := L) v₀)
        (fun W => v₀.inertiaDeg W.1)
        (fun W => v₀.inertiaDeg W.1)
        (fun _ => rfl)
    _ =
        ∑ W ∈ v₀.placesOver L,
          v₀.inertiaDeg W := by
      symm
      apply Finset.sum_subtype
      intro W
      simp
    _ = Module.finrank K L := by
      exact
        InfinitePlace.sum_inertiaDeg_eq_finrank
          K L v₀

omit [FiniteDimensional K L] in
/-- The total archimedean multiplicity in a restriction fiber is the
base multiplicity times the extension degree. -/
private theorem infinitePlaceFiber_mult_sum
    (v₀ : InfinitePlace K) :
    ∑ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀},
      W.1.mult =
        v₀.mult * Module.finrank K L := by
  classical
  calc
    (∑ W : {W : InfinitePlace L //
          _root_.infinitePlaceBelow (K := K) W = v₀},
        W.1.mult) =
        ∑ W : {W : InfinitePlace L //
            _root_.infinitePlaceBelow (K := K) W = v₀},
          v₀.mult * v₀.inertiaDeg W.1 := by
      apply Finset.sum_congr rfl
      intro W _
      exact
        infinitePlace_mult_eq_base_mult_mul_inertiaDeg
          (K := K) (L := L) v₀ W.1
          ⟨congrArg (fun v : InfinitePlace K => v.1) W.2⟩
    _ =
        v₀.mult *
          ∑ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            v₀.inertiaDeg W.1 := by
      rw [Finset.mul_sum]
    _ = v₀.mult * Module.finrank K L := by
      rw [infinitePlaceFiber_inertiaDeg_sum
        (K := K) (L := L) v₀]

/-- Scalar extension raises the archimedean idele norm to the degree of
the extension. -/
theorem archimedeanNorm_extension
    (a : IdeleGroup K) :
    InfiniteIdeleGroup.archimedeanNorm
        (extension K L a).1 =
      InfiniteIdeleGroup.archimedeanNorm a.1 ^
        Module.finrank K L := by
  classical
  have hlocal (W : InfinitePlace L) :
      nnnormUnitHom W.Completion
          (infiniteComponent W (extension K L a)) =
        nnnormUnitHom
          (_root_.infinitePlaceBelow (K := K) W).Completion
          (infiniteComponent
            (_root_.infinitePlaceBelow (K := K) W) a) := by
    let v₀ := _root_.infinitePlaceBelow (K := K) W
    let : W.1.LiesOver v₀.1 := ⟨rfl⟩
    rw [extension_infiniteComponent K L a W]
    exact
      nnnormUnitHom_infinitePlaceCompletionMap
        (K := K) (L := L) v₀ W
        (infiniteComponent v₀ a)
  rw [InfiniteIdeleGroup.archimedeanNorm_apply,
    InfiniteIdeleGroup.archimedeanNorm_apply]
  change
    (∏ W : InfinitePlace L,
        nnnormUnitHom W.Completion
          (infiniteComponent W (extension K L a)) ^ W.mult) =
      (∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a) ^ v₀.mult) ^
        Module.finrank K L
  simp_rw [hlocal]
  calc
    (∏ W : InfinitePlace L,
        nnnormUnitHom
            (_root_.infinitePlaceBelow (K := K) W).Completion
            (infiniteComponent
              (_root_.infinitePlaceBelow (K := K) W) a) ^
          W.mult) =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom
                (_root_.infinitePlaceBelow
                  (K := K) W.1).Completion
                (infiniteComponent
                  (_root_.infinitePlaceBelow
                    (K := K) W.1) a) ^
              W.1.mult :=
      (Fintype.prod_fiberwise
        (_root_.infinitePlaceBelow (K := K))
        (fun W : InfinitePlace L =>
          nnnormUnitHom
              (_root_.infinitePlaceBelow (K := K) W).Completion
              (infiniteComponent
                (_root_.infinitePlaceBelow (K := K) W) a) ^
            W.mult)).symm
    _ =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom v₀.Completion
                (infiniteComponent v₀ a) ^
              W.1.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      apply Finset.prod_congr rfl
      intro W _
      rw [W.2]
    _ =
        ∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^
            (∑ W : {W : InfinitePlace L //
                _root_.infinitePlaceBelow (K := K) W = v₀},
              W.1.mult) := by
      apply Finset.prod_congr rfl
      intro v₀ _
      exact
        Finset.prod_pow_eq_pow_sum
          Finset.univ
          (fun W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀} =>
            W.1.mult)
          (nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a))
    _ =
        ∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^
            (v₀.mult * Module.finrank K L) := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [infinitePlaceFiber_mult_sum
        (K := K) (L := L) v₀]
    _ =
        ∏ v₀ : InfinitePlace K,
          (nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^ v₀.mult) ^
            Module.finrank K L := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [pow_mul]
    _ =
        (∏ v₀ : InfinitePlace K,
          nnnormUnitHom v₀.Completion
            (infiniteComponent v₀ a) ^ v₀.mult) ^
          Module.finrank K L := by
      exact
        Finset.prod_pow
          Finset.univ
          (Module.finrank K L)
          (fun v₀ : InfinitePlace K =>
            nnnormUnitHom v₀.Completion
              (infiniteComponent v₀ a) ^ v₀.mult)

/-- Scalar extension raises the absolute idele norm to the degree of the
number-field extension. -/
theorem absoluteNorm_extension
    (a : IdeleGroup K) :
    absoluteNorm (extension K L a) =
      absoluteNorm a ^ Module.finrank K L := by
  rw [absoluteNorm_apply, absoluteNorm_apply,
    finiteAbsoluteNorm_extension,
    archimedeanNorm_extension]
  calc
    FiniteIdeleGroup.absoluteNorm a.2 ^ Module.finrank K L *
          (InfiniteIdeleGroup.archimedeanNorm a.1 ^
            Module.finrank K L)⁻¹ =
        FiniteIdeleGroup.absoluteNorm a.2 ^ Module.finrank K L *
          (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹ ^
            Module.finrank K L := by
      rw [inv_pow]
    _ =
        (FiniteIdeleGroup.absoluteNorm a.2 *
          (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹) ^
            Module.finrank K L := by
      rw [mul_pow]

/-- If the finite part of a rational idele is trivial, then its scalar
extension has absolute norm equal to the extension degree power of the
original absolute norm. -/
theorem absoluteNorm_relativeIdeleBaseChange_inclusion_of_finite_eq_one
    (a : IdeleGroup ℚ)
    (ha : a.2 = 1) :
    absoluteNorm
        (_root_.relativeIdeleBaseChangeMulEquiv
          (K := ℚ) (L := L)
          (RelativeIdeleGroup.inclusion ℚ L a)) =
      absoluteNorm a ^ Module.finrank ℚ L := by
  change
    absoluteNorm (extension ℚ L a) =
      absoluteNorm a ^ Module.finrank ℚ L
  have hfinite : (extension ℚ L a).2 = 1 := by
    apply RestrictedProduct.ext
    intro W
    change finiteComponent W (extension ℚ L a) = 1
    rw [extension_finiteComponent]
    change
      Units.map
          (finitePlaceAdicCompletionMap ℚ L
            (_root_.finitePlaceBelow (K := ℚ) W)
            ⟨W, rfl⟩).toMonoidHom
          (a.2 (_root_.finitePlaceBelow (K := ℚ) W)) =
        1
    rw [ha]
    exact map_one _
  rw [absoluteNorm_apply, absoluteNorm_apply, hfinite, ha,
    map_one, one_mul,
    archimedeanNorm_extension (K := ℚ) (L := L)]
  simpa only [map_one, one_mul] using
    (inv_pow (InfiniteIdeleGroup.archimedeanNorm a.1)
      (Module.finrank ℚ L)).symm


end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.ArchimedeanNorm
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
# Archimedean behavior of idele norms

The positive archimedean norm, and consequently the absolute idele norm, is
preserved by the ordinary norm in a finite number-field extension.
-/

open scoped BigOperators NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

private theorem nnnormUnitHom_map_ringEquiv_of_isometry
    {F E : Type*}
    [NormedField F] [NormedField E]
    (e : F ≃+* E) (he : Isometry e) (x : Fˣ) :
    nnnormUnitHom E
        (Units.mapEquiv e.toMulEquiv x) =
      nnnormUnitHom F x := by
  apply Units.ext
  apply NNReal.eq
  exact
    he.norm_map_of_map_zero (map_zero e) (x : F)

/-- The ordinary norm from `ℂ` to `ℝ` squares the positive norm. -/
private theorem nnnormUnitHom_real_normUnits_complex
    (x : ℂˣ) :
    nnnormUnitHom ℝ
        (LocalFieldTheory.normUnits ℝ ℂ x) =
      nnnormUnitHom ℂ x ^ 2 := by
  apply Units.ext
  apply NNReal.eq
  change ‖Algebra.norm ℝ (x : ℂ)‖ =
    ‖(x : ℂ)‖ ^ 2
  rw [Algebra.norm_complex_apply, Real.norm_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- At an infinite place, the positive norm of a local field norm, with
the base multiplicity, is the positive norm upstairs with the upstairs
multiplicity. -/
private theorem nnnormUnitHom_normUnits_infinitePlace
    (v₀ : InfinitePlace K)
    (W : InfinitePlace L)
    (hW : W ∈ v₀.placesOver L)
    (x : W.Completionˣ) :
    letI : W.1.LiesOver v₀.1 := hW
    nnnormUnitHom v₀.Completion
        (LocalFieldTheory.normUnits
          v₀.Completion W.Completion x) ^ v₀.mult =
      nnnormUnitHom W.Completion x ^ W.mult := by
  let : W.1.LiesOver v₀.1 := hW
  rcases v₀.isReal_or_isComplex with hvReal | hvComplex
  · rcases W.isReal_or_isComplex with hWReal | hWComplex
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hWReal
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℝ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hvReal z =
            InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hWReal ((algebraMap v₀.Completion W.Completion) z)
        apply Complex.ofReal_injective
        simpa only [
          InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply] using
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W (v := v₀)).symm
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      rw [InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.mult_isReal ⟨W, hWReal⟩,
        pow_one, pow_one]
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℝ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivRealOfIsReal
                hvReal).isometry _
        _ =
            nnnormUnitHom ℝ
              (LocalFieldTheory.normUnits ℝ ℝ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℝ
              (Units.mapEquiv eExtension.toMulEquiv x) := by
          simp [LocalFieldTheory.normUnits]
        _ = nnnormUnitHom W.Completion x :=
          nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension
            (InfinitePlace.Completion.isometryEquivRealOfIsReal
              hWReal).isometry x
    · let eBase :=
        InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
      let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
          W hvReal
      have hCompatible :
          RingHom.comp (algebraMap ℝ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        simp [eBase, eExtension]
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      rw [InfinitePlace.mult_isReal ⟨v₀, hvReal⟩,
        InfinitePlace.mult_isComplex ⟨W, hWComplex⟩,
        pow_one]
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℝ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivRealOfIsReal
                hvReal).isometry _
        _ =
            nnnormUnitHom ℝ
              (LocalFieldTheory.normUnits ℝ ℂ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℂ
                (Units.mapEquiv eExtension.toMulEquiv x) ^ 2 :=
          nnnormUnitHom_real_normUnits_complex
            (Units.mapEquiv eExtension.toMulEquiv x)
        _ = nnnormUnitHom W.Completion x ^ 2 := by
          rw [nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
              hWComplex).isometry]
  · have hWComplex :
        W.IsComplex :=
      InfinitePlace.LiesOver.isComplex_of_isComplex_under
        W hvComplex
    let eBase :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hvComplex
    have hCore
        (eExtension : W.Completion ≃+* ℂ)
        (hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion))
        (hExtensionIsometry : Isometry eExtension) :
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
          nnnormUnitHom W.Completion x := by
      have hNorm :=
        LocalClassFieldTheory.normUnits_map_ringEquiv
          eBase eExtension
          hCompatible x
      calc
        nnnormUnitHom v₀.Completion
            (LocalFieldTheory.normUnits
              v₀.Completion W.Completion x) =
            nnnormUnitHom ℂ
              (Units.mapEquiv eBase.toMulEquiv
                (LocalFieldTheory.normUnits
                  v₀.Completion W.Completion x)) := by
          symm
          exact
            nnnormUnitHom_map_ringEquiv_of_isometry
              eBase
              (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
                hvComplex).isometry _
        _ =
            nnnormUnitHom ℂ
              (LocalFieldTheory.normUnits ℂ ℂ
                (Units.mapEquiv eExtension.toMulEquiv x)) := by
          rw [hNorm]
        _ =
            nnnormUnitHom ℂ
              (Units.mapEquiv eExtension.toMulEquiv x) := by
          simp [LocalFieldTheory.normUnits]
        _ = nnnormUnitHom W.Completion x :=
          nnnormUnitHom_map_ringEquiv_of_isometry
            eExtension hExtensionIsometry x
    rw [InfinitePlace.mult_isComplex ⟨v₀, hvComplex⟩,
      InfinitePlace.mult_isComplex ⟨W, hWComplex⟩]
    congr 1
    rcases
        InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq
          W v₀ with hEmbedding | hConjugate
    · let eExtension :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex
      let :
          NumberField.ComplexEmbedding.LiesOver W.embedding v₀.embedding :=
        ⟨hEmbedding⟩
      let :
          NumberField.ComplexEmbedding.LiesOver
            (InfinitePlace.Completion.extensionEmbedding W)
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.Completion.liesOver_extensionEmbedding W v₀
      have hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        change
          InfinitePlace.Completion.extensionEmbedding v₀ z =
            InfinitePlace.Completion.extensionEmbedding W
              ((algebraMap v₀.Completion W.Completion) z)
        exact
          (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
            W (v := v₀)).symm
      exact
        hCore eExtension hCompatible
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
            hWComplex).isometry
    · let eExtension :=
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hWComplex).trans
          (starRingAut (R := ℂ))
      let :
          NumberField.ComplexEmbedding.LiesOver
            (ComplexEmbedding.conjugate W.embedding) v₀.embedding :=
        ⟨hConjugate⟩
      let :
          NumberField.ComplexEmbedding.LiesOver
            (ComplexEmbedding.conjugate
              (InfinitePlace.Completion.extensionEmbedding W))
            (InfinitePlace.Completion.extensionEmbedding v₀) :=
        InfinitePlace.Completion.liesOver_conjugate_extensionEmbedding W v₀
      have hCompatible :
          RingHom.comp (algebraMap ℂ ℂ) eBase.toRingHom =
            RingHom.comp eExtension.toRingHom
              (algebraMap v₀.Completion W.Completion) := by
        ext z
        simp [eBase, eExtension, ← ComplexEmbedding.conjugate_coe_eq]
      have hExtensionIsometry : Isometry eExtension := by
        intro y z
        change
          edist (star (InfinitePlace.Completion.extensionEmbedding W y))
              (star (InfinitePlace.Completion.extensionEmbedding W z)) =
            edist y z
        calc
          edist (star (InfinitePlace.Completion.extensionEmbedding W y))
              (star (InfinitePlace.Completion.extensionEmbedding W z)) =
              edist (InfinitePlace.Completion.extensionEmbedding W y)
                (InfinitePlace.Completion.extensionEmbedding W z) :=
            star_isometry.edist_eq _ _
          _ = edist y z :=
            (InfinitePlace.Completion.isometry_extensionEmbedding W).edist_eq _ _
      exact hCore eExtension hCompatible hExtensionIsometry

/-- The archimedean positive norm is preserved by the ordinary idele norm. -/
theorem archimedeanNorm_norm
    (a : IdeleGroup L) :
    InfiniteIdeleGroup.archimedeanNorm
        (norm K L a).1 =
      InfiniteIdeleGroup.archimedeanNorm a.1 := by
  classical
  let : ∀ (v₀ : InfinitePlace K)
      (W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v₀}),
      W.1.1.LiesOver v₀.1 :=
    fun v₀ W =>
      ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
  rw [InfiniteIdeleGroup.archimedeanNorm_apply,
    InfiniteIdeleGroup.archimedeanNorm_apply]
  change
    (∏ v₀ : InfinitePlace K,
        nnnormUnitHom v₀.Completion
          (infiniteComponent v₀ (norm K L a)) ^ v₀.mult) =
      ∏ W : InfinitePlace L,
        nnnormUnitHom W.Completion
          (infiniteComponent W a) ^ W.mult
  calc
    (∏ v₀ : InfinitePlace K,
        nnnormUnitHom v₀.Completion
          (infiniteComponent v₀ (norm K L a)) ^ v₀.mult) =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom v₀.Completion
                (LocalFieldTheory.normUnits
                  v₀.Completion W.1.Completion
                  (infiniteComponent W.1 a)) ^ v₀.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      rw [infiniteComponent_norm_eq_prod]
      let vK := v₀.1
      let hvK : vK.IsNontrivial := v₀.isNontrivial
      let :=
        AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
          (K := K) (L := L) vK hvK
      let eAbove :=
        infinitePlaceAboveEquivExtension (K := K) (L := L) v₀
      have hUniv :
          @Finset.univ
              {W : InfinitePlace L //
                _root_.infinitePlaceBelow (K := K) W = v₀}
              (Fintype.ofEquiv
                (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK L)
                eAbove.symm) =
            @Finset.univ
              {W : InfinitePlace L //
                _root_.infinitePlaceBelow (K := K) W = v₀}
              (Subtype.fintype fun W =>
                _root_.infinitePlaceBelow (K := K) W = v₀) := by
        ext W
        simp
      rw [hUniv]
      rw [map_prod, Finset.prod_pow]
    _ =
        ∏ v₀ : InfinitePlace K,
          ∏ W : {W : InfinitePlace L //
              _root_.infinitePlaceBelow (K := K) W = v₀},
            nnnormUnitHom W.1.Completion
                (infiniteComponent W.1 a) ^ W.1.mult := by
      apply Finset.prod_congr rfl
      intro v₀ _
      apply Finset.prod_congr rfl
      intro W _
      exact
        nnnormUnitHom_normUnits_infinitePlace
          (K := K) (L := L) v₀ W.1
          ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
          (infiniteComponent W.1 a)
    _ =
        ∏ W : InfinitePlace L,
          nnnormUnitHom W.Completion
            (infiniteComponent W a) ^ W.mult := by
      exact
        Fintype.prod_fiberwise
          (_root_.infinitePlaceBelow (K := K))
          (fun W : InfinitePlace L =>
            nnnormUnitHom W.Completion
              (infiniteComponent W a) ^ W.mult)

/-- The absolute idele norm is preserved by the ordinary idele norm. -/
theorem absoluteNorm_norm
    (a : IdeleGroup L) :
    absoluteNorm (norm K L a) =
      absoluteNorm a := by
  rw [absoluteNorm_apply, absoluteNorm_apply,
    finiteAbsoluteNorm_norm, archimedeanNorm_norm]


end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.IdeleClassNorm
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
# The ordinary norm on idele classes

The ordinary idele-class norm preserves the absolute norm and restricts to
the norm-one idele-class subgroups.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace IdeleClassGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

/-- The ordinary idèle-class norm preserves the absolute idèle norm. -/
theorem absoluteNorm_ideleClassNorm
    (c : IdeleClassGroup L) :
    absoluteNorm (_root_.ideleClassNorm K L c) =
      absoluteNorm c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    absoluteNorm
        (_root_.ideleClassNorm K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup L) a)) =
      absoluteNorm
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L) a)
  rw [_root_.ideleClassNorm_mk,
    absoluteNorm_mk, absoluteNorm_mk,
    IdeleGroup.absoluteNorm_norm]

/-- The ordinary idele-class norm carries norm-one idele classes to
norm-one idele classes. -/
theorem ideleClassNorm_mem_normOneSubgroup
    (c : IdeleClassGroup L)
    (hc : c ∈ normOneSubgroup (K := L)) :
    _root_.ideleClassNorm K L c ∈
      normOneSubgroup (K := K) := by
  change
    absoluteNorm (_root_.ideleClassNorm K L c) = 1
  change absoluteNorm c = 1 at hc
  rw [absoluteNorm_ideleClassNorm]
  exact hc

/-- The ordinary idele-class norm restricted to the norm-one idele-class
groups. -/
noncomputable def normOneNorm :
    normOneSubgroup (K := L) →*
      normOneSubgroup (K := K) :=
  ((_root_.ideleClassNorm K L).comp
      (normOneSubgroup (K := L)).subtype).codRestrict
    (normOneSubgroup (K := K))
    (fun c =>
      ideleClassNorm_mem_normOneSubgroup
        K L c.1 c.2)

/-- Coercing the restricted norm-one map recovers the ordinary idèle-class norm. -/
@[simp]
theorem normOneNorm_apply
    (c : normOneSubgroup (K := L)) :
    (normOneNorm K L c : IdeleClassGroup K) =
      _root_.ideleClassNorm K L c.1 :=
  rfl


end IdeleClassGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.NormOne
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
# Norms on norm-one idele groups

The ordinary idele norm restricts to a homomorphism between the actual
norm-one idele subgroups.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

/-- The ordinary idèle norm carries norm-one idèles to norm-one idèles. -/
theorem norm_mem_normOneSubgroup
    (a : IdeleGroup L)
    (ha : a ∈ normOneSubgroup (K := L)) :
    norm K L a ∈ normOneSubgroup (K := K) := by
  change absoluteNorm (norm K L a) = 1
  change absoluteNorm a = 1 at ha
  rw [absoluteNorm_norm]
  exact ha

/-- The ordinary idele norm restricted to the norm-one idele groups. -/
noncomputable def normOneNorm :
    normOneSubgroup (K := L) →*
      normOneSubgroup (K := K) :=
  ((norm K L).comp
      (normOneSubgroup (K := L)).subtype).codRestrict
    (normOneSubgroup (K := K))
    (fun a =>
      norm_mem_normOneSubgroup K L a.1 a.2)

/-- Coercing the restricted norm-one map recovers the ordinary idèle norm. -/
@[simp]
theorem normOneNorm_apply
    (a : normOneSubgroup (K := L)) :
    (normOneNorm K L a : IdeleGroup K) =
      norm K L a.1 :=
  rfl

/- The canonical map between completions at infinite places is an
isometry.  This is the metric form of the `LiesOver` condition. -/

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.All
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-! # Topological properties of idele norms -/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicNormOneCorrection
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
# Norm-one correction for the normalized cyclotomic idele value

The positive archimedean section over `ℚ` gives the source term in the
cyclotomic norm-one reduction.  After taking a positive
`[K : ℚ]`-th root of the absolute norm of an idele, scalar extension of
that section cancels the absolute norm.  Its rational cyclotomic Artin
value is trivial, so the normalized value is unchanged.
-/

open scoped NNReal NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable (K : Type) [Field K] [NumberField K]

/-- Every idele has the same normalized cyclotomic value as an actual
norm-one idele. -/
theorem
    exists_normOneIdele_same_normalizedCyclotomicZHatIdeleValue
    (a : IdeleGroup K) :
    ∃ b : IdeleGroup.normOneSubgroup (K := K),
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul (b : IdeleGroup K)) =
        normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a) := by
  let d := Module.finrank ℚ K
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  let r : ℝ≥0ˣ := IdeleGroup.absoluteNorm a
  have hrpos : 0 < (r : ℝ≥0) :=
    pos_iff_ne_zero.mpr r.ne_zero
  let s0 : ℝ≥0 := (r : ℝ≥0) ^ ((d : ℝ)⁻¹)
  have hs0pos : 0 < s0 := by
    exact NNReal.rpow_pos hrpos
  let s : ℝ≥0ˣ := Units.mk0 s0 hs0pos.ne'
  have hs_pow : s ^ d = r := by
    apply Units.ext
    change s0 ^ d = (r : ℝ≥0)
    exact NNReal.rpow_inv_natCast_pow (r : ℝ≥0) hd
  let c : IdeleGroup K :=
    relativeIdeleBaseChangeMulEquiv
      (K := ℚ) (L := K)
      (RelativeIdeleGroup.inclusion ℚ K
        (rationalPositiveArchimedeanIdele s))
  have hc_absoluteNorm :
      IdeleGroup.absoluteNorm c = r⁻¹ := by
    change
      IdeleGroup.absoluteNorm
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K)
            (RelativeIdeleGroup.inclusion ℚ K
              (rationalPositiveArchimedeanIdele s))) =
        r⁻¹
    rw [
      IdeleGroup.absoluteNorm_relativeIdeleBaseChange_inclusion_of_finite_eq_one
        (L := K) (rationalPositiveArchimedeanIdele s) rfl,
      rationalPositiveArchimedeanIdele_absoluteNorm,
      inv_pow, hs_pow]
  have hs_value :
      rationalCyclotomicZHatIdeleValue
          (rationalPositiveArchimedeanIdele s) =
        1 := by
    rw [rationalCyclotomicZHatIdeleValue_apply,
      rationalCyclotomicZHatGlobalArtin_rationalPositiveArchimedeanIdele,
      map_one]
  have hc_value :
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul c) =
        0 := by
    change
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul
            (relativeIdeleBaseChangeMulEquiv
              (K := ℚ) (L := K)
              (RelativeIdeleGroup.inclusion ℚ K
                (rationalPositiveArchimedeanIdele s)))) =
        0
    rw [normalizedCyclotomicZHatIdeleValue_baseIdeleInclusion,
      hs_value]
    simp
  refine ⟨⟨a * c, ?_⟩, ?_⟩
  · change IdeleGroup.absoluteNorm (a * c) = 1
    rw [map_mul, hc_absoluteNorm]
    simp [r]
  · change
      normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a + Additive.ofMul c) =
        normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a)
    rw [map_add, hc_value, add_zero]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicIdeleValueTopology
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
# Topology of the rational cyclotomic idele value

The rational cyclotomic idele value is constructed multiplicatively in
`CyclotomicIdeleValue`.  For descent to the additive idele class group and
for the valuation package, this file records its genuine continuous additive
form.  Its finite reductions give the open-kernel finite quotients which form
the profinite neighbourhood system used after principal-idèle vanishing has
been proved.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation

/-- The rational cyclotomic idele value in continuous additive notation. -/
noncomputable def rationalCyclotomicZHatIdeleValueContinuousAdd :
    Additive (IdeleGroup ℚ) →ₜ+ ZHat where
  __ :=
    rationalCyclotomicZHatIdeleValue.toMonoidHom.toAdditiveLeft
  continuous_toFun :=
    continuous_toAdd.comp
      (rationalCyclotomicZHatIdeleValue.continuous_toFun.comp
        continuous_toMul)

/-- Evaluation of the continuous additive rational cyclotomic value agrees
with the original multiplicative value. -/
@[simp]
theorem rationalCyclotomicZHatIdeleValueContinuousAdd_apply
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValueContinuousAdd
        (Additive.ofMul a) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue a) :=
  rfl

/-- The continuous additive rational cyclotomic value has dense image. -/
theorem rationalCyclotomicZHatIdeleValueContinuousAdd_denseRange :
    DenseRange rationalCyclotomicZHatIdeleValueContinuousAdd := by
  have hToAdd :
      Function.Surjective
        (Multiplicative.toAdd :
          Multiplicative ZHat → ZHat) :=
    fun z => ⟨Multiplicative.ofAdd z, rfl⟩
  have hToMul :
      Function.Surjective
        (Additive.toMul :
          Additive (IdeleGroup ℚ) → IdeleGroup ℚ) :=
    fun a => ⟨Additive.ofMul a, rfl⟩
  have hAfterToAdd :
      DenseRange
        (fun a : IdeleGroup ℚ =>
          Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue a)) :=
    hToAdd.denseRange.comp
      rationalCyclotomicZHatIdeleValue_denseRange
      continuous_toAdd
  change
    DenseRange
      (fun a : Additive (IdeleGroup ℚ) =>
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue
            (Additive.toMul a)))
  exact
    hAfterToAdd.comp hToMul.denseRange
      (continuous_toAdd.comp
        rationalCyclotomicZHatIdeleValue.continuous_toFun)

/-- The kernel of the continuous additive rational cyclotomic value is
closed.  This is the Hausdorffness input for its eventual quotient descent. -/
theorem rationalCyclotomicZHatIdeleValueContinuousAdd_isClosed_ker :
    IsClosed
      (((ContinuousAddMonoidHom.toAddMonoidHom
          rationalCyclotomicZHatIdeleValueContinuousAdd).ker :
        AddSubgroup (Additive (IdeleGroup ℚ))) :
        Set (Additive (IdeleGroup ℚ))) := by
  rw [show
    (((ContinuousAddMonoidHom.toAddMonoidHom
        rationalCyclotomicZHatIdeleValueContinuousAdd).ker :
      AddSubgroup (Additive (IdeleGroup ℚ))) :
      Set (Additive (IdeleGroup ℚ))) =
        rationalCyclotomicZHatIdeleValueContinuousAdd ⁻¹'
          ({0} : Set ZHat) by
    ext a
    simp]
  exact
    isClosed_singleton.preimage
      rationalCyclotomicZHatIdeleValueContinuousAdd.continuous_toFun

/-- Reduction of the rational cyclotomic idele value modulo a positive
integer, as an actual continuous additive homomorphism. -/
noncomputable def rationalCyclotomicZHatIdeleValueReduction
    (n : ℕ) (hn : 0 < n) :
    Additive (IdeleGroup ℚ) →ₜ+ ZMod n :=
  (zHatReduction n hn).comp
    rationalCyclotomicZHatIdeleValueContinuousAdd

/-- Evaluation of a finite reduction is reduction of the original
cyclotomic value. -/
@[simp]
theorem rationalCyclotomicZHatIdeleValueReduction_apply
    (n : ℕ) (hn : 0 < n) (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValueReduction n hn
        (Additive.ofMul a) =
      zHatReduction n hn
        (Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a)) :=
  rfl

/-- Every residue class modulo a positive integer occurs as a finite
reduction of the rational cyclotomic idele value. -/
theorem rationalCyclotomicZHatIdeleValueReduction_surjective
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective
      (rationalCyclotomicZHatIdeleValueReduction n hn) := by
  have hReductionSurjective :
      Function.Surjective (zHatReduction n hn) := by
    intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(a : ZHat), zHatReduction_intCast n hn a⟩
  have hDense :
      DenseRange
        (rationalCyclotomicZHatIdeleValueReduction n hn) := by
    exact
      hReductionSurjective.denseRange.comp
        rationalCyclotomicZHatIdeleValueContinuousAdd_denseRange
        (zHatReduction n hn).continuous_toFun
  intro z
  have hz :
      z ∈ closure
        (Set.range
          (rationalCyclotomicZHatIdeleValueReduction n hn)) :=
    hDense z
  rw [closure_discrete] at hz
  exact hz

/-- The finite reduction kernels are open.  They are the concrete open
congruence subgroups available for the later idele-class quotient map. -/
theorem rationalCyclotomicZHatIdeleValueReduction_isOpen_ker
    (n : ℕ) (hn : 0 < n) :
    IsOpen
      (((ContinuousAddMonoidHom.toAddMonoidHom
          (rationalCyclotomicZHatIdeleValueReduction n hn)).ker :
        AddSubgroup (Additive (IdeleGroup ℚ))) :
        Set (Additive (IdeleGroup ℚ))) := by
  rw [show
    (((ContinuousAddMonoidHom.toAddMonoidHom
        (rationalCyclotomicZHatIdeleValueReduction n hn)).ker :
      AddSubgroup (Additive (IdeleGroup ℚ))) :
      Set (Additive (IdeleGroup ℚ))) =
        rationalCyclotomicZHatIdeleValueReduction n hn ⁻¹'
          ({0} : Set (ZMod n)) by
    ext a
    simp]
  exact
    (isOpen_discrete ({0} : Set (ZMod n))).preimage
      (rationalCyclotomicZHatIdeleValueReduction n hn).continuous_toFun

variable (K : Type) [Field K] [NumberField K]

/-- The unnormalized cyclotomic norm composite, bundled with its actual
continuity.  Continuity here uses the global idele norm rather than a
quotient-level substitute. -/
noncomputable def cyclotomicZHatNormCompositeContinuous :
    Additive (IdeleGroup K) →ₜ+ ZHat where
  __ := cyclotomicZHatNormComposite K
  continuous_toFun := by
    change
      Continuous
        (fun a : Additive (IdeleGroup K) =>
          Multiplicative.toAdd
            (rationalCyclotomicZHatIdeleValue
              (IdeleGroup.norm ℚ K (Additive.toMul a))))
    exact
      continuous_toAdd.comp
        (rationalCyclotomicZHatIdeleValue.continuous_toFun.comp
          ((IdeleGroup.norm_continuous ℚ K).comp
            continuous_toMul))

/-- The continuous norm composite agrees pointwise with the underlying
unnormalized cyclotomic norm composite. -/
@[simp]
theorem cyclotomicZHatNormCompositeContinuous_apply
    (a : IdeleGroup K) :
    cyclotomicZHatNormCompositeContinuous K (Additive.ofMul a) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (IdeleGroup.norm ℚ K a)) :=
  rfl

/-- The unnormalized composite, continuously restricted to its actual
multiple subgroup `f_K ℤ̂`. -/
noncomputable def cyclotomicZHatNormCompositeInMulNatRangeContinuous :
    Additive (IdeleGroup K) →ₜ+
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range where
  __ := cyclotomicZHatNormCompositeInMulNatRange K
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (cyclotomicZHatNormCompositeContinuous K).continuous_toFun

/-- Coercing the continuous range-restricted norm composite recovers the
underlying cyclotomic norm composite. -/
@[simp]
theorem cyclotomicZHatNormCompositeInMulNatRangeContinuous_apply
    (a : Additive (IdeleGroup K)) :
    (cyclotomicZHatNormCompositeInMulNatRangeContinuous K a :
        ZHat) =
      cyclotomicZHatNormComposite K a :=
  rfl

/-- The normalized cyclotomic value on ideles as a genuine continuous
additive homomorphism. -/
noncomputable def normalizedCyclotomicZHatIdeleValueContinuous :
    Additive (IdeleGroup K) →ₜ+ ZHat :=
  (zHatDivide
      (cyclotomicZHatIntersectionDegree K)
      (cyclotomicZHatIntersectionDegree_pos K)).comp
    (cyclotomicZHatNormCompositeInMulNatRangeContinuous K)

/-- The continuous normalized cyclotomic value agrees pointwise with its
underlying additive homomorphism. -/
@[simp]
theorem normalizedCyclotomicZHatIdeleValueContinuous_apply
    (a : Additive (IdeleGroup K)) :
    normalizedCyclotomicZHatIdeleValueContinuous K a =
      normalizedCyclotomicZHatIdeleValue K a :=
  rfl

/-- The normalized cyclotomic value in continuous multiplicative notation.
This is the source homomorphism which descends through the principal-idèle
quotient once the rational principal product formula has been established. -/
noncomputable def normalizedCyclotomicZHatIdeleValueContinuousMul :
    IdeleGroup K →ₜ* Multiplicative ZHat where
  toMonoidHom :=
    AddMonoidHom.toMultiplicativeRight
      (normalizedCyclotomicZHatIdeleValueContinuous K).toAddMonoidHom
  continuous_toFun :=
    continuous_ofAdd.comp
      ((normalizedCyclotomicZHatIdeleValueContinuous K).continuous_toFun.comp
        continuous_toAdd)

/-- The multiplicative continuous normalized value is the multiplicative
form of the underlying additive normalized value. -/
@[simp]
theorem normalizedCyclotomicZHatIdeleValueContinuousMul_apply
    (a : IdeleGroup K) :
    normalizedCyclotomicZHatIdeleValueContinuousMul K a =
      Multiplicative.ofAdd
        (normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul a)) :=
  rfl

/-- The actual norm-one ideles already have dense normalized cyclotomic
value.  The source reduction uses the positive archimedean correction,
whose cyclotomic value is trivial. -/
theorem normalizedCyclotomicZHatIdeleValue_normOne_denseRange :
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := K) =>
        normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul (b : IdeleGroup K))) := by
  apply (normalizedCyclotomicZHatIdeleValue_denseRange K).mono
  rintro z ⟨a, rfl⟩
  obtain ⟨b, hb⟩ :=
    exists_normOneIdele_same_normalizedCyclotomicZHatIdeleValue
      K (Additive.toMul a)
  refine ⟨b, ?_⟩
  simpa using hb

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.TensorProduct
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Coprime tensor-product base change of a Galois extension

The roots-of-unity descent uses the following concrete fact. If finite field
extensions `M / K` and `L / K` have
coprime degrees, then `M ⊗[K] L` is a field.  If `L / K` is Galois,
the resulting extension over `M` is Galois of the same degree.

The proof constructs the field structure from linear disjointness.
For Galoisness, every automorphism of `L / K` is extended by
`id_M ⊗ σ`; these distinct automorphisms already account for the full
dimension of the tensor product.
-/

open scoped TensorProduct

noncomputable section

universe u

variable
    (K M L : Type u)
    [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L]
    [hKM : FiniteDimensional K M]
    [hKL : FiniteDimensional K L]

/-- Coprime finite field extensions are linearly disjoint, hence their
tensor product is a field. -/
theorem tensorProduct_isField_of_finrank_coprime
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    IsField (M ⊗[K] L) := by
  let Ω := AlgebraicClosure K
  let iM : M →ₐ[K] Ω := IsAlgClosed.lift
  let iL : L →ₐ[K] Ω := IsAlgClosed.lift
  let eM : M ≃ₐ[K] iM.fieldRange :=
    AlgEquiv.ofInjectiveField iM
  let eL : L ≃ₐ[K] iL.fieldRange :=
    AlgEquiv.ofInjectiveField iL
  have hdegrees :
      (Module.finrank K iM.fieldRange).Coprime
        (Module.finrank K iL.fieldRange) := by
    rw [← eM.toLinearEquiv.finrank_eq,
      ← eL.toLinearEquiv.finrank_eq]
    exact hcoprime
  have hdisjoint :
      iM.fieldRange.LinearDisjoint iL.fieldRange :=
    IntermediateField.LinearDisjoint.of_finrank_coprime
      hdegrees
  exact
    IntermediateField.LinearDisjoint.isField_of_isAlgebraic'
      hdisjoint
      (Or.inl (Algebra.IsAlgebraic.of_finite K M))

section TensorAutomorphisms

variable [hGalois : IsGalois K L]

/-- Extend a `K`-automorphism of `L` to the coprime tensor base
change, fixing the left factor `M`. -/
def tensorBaseChangeAut
    (σ : L ≃ₐ[K] L) :
    (M ⊗[K] L) ≃ₐ[M] (M ⊗[K] L) :=
  { (Algebra.TensorProduct.congr
      (AlgEquiv.refl : M ≃ₐ[K] M) σ).toRingEquiv with
    commutes' := by
      intro m
      simp [Algebra.TensorProduct.algebraMap_apply] }

omit hKM hKL hGalois in
@[simp]
theorem tensorBaseChangeAut_tmul
    (σ : L ≃ₐ[K] L)
    (m : M) (x : L) :
    tensorBaseChangeAut K M L σ (m ⊗ₜ[K] x) =
      m ⊗ₜ[K] σ x := by
  simp [tensorBaseChangeAut]

omit hKM hKL hGalois in
/-- Distinct automorphisms remain distinct after tensor base change. -/
theorem tensorBaseChangeAut_injective :
    Function.Injective (tensorBaseChangeAut K M L) := by
  intro σ τ hστ
  apply AlgEquiv.ext
  intro x
  have hx :=
    DFunLike.congr_fun hστ
      ((1 : M) ⊗ₜ[K] x)
  have htensor :
      (1 : M) ⊗ₜ[K] σ x =
        (1 : M) ⊗ₜ[K] τ x := by
    simpa using hx
  exact
    (Algebra.TensorProduct.includeRight
      (R := K) (A := M) (B := L)).injective
      htensor

/-- Galoisness survives the coprime tensor-product base change. -/
theorem tensorProduct_isGalois_of_finrank_coprime
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    letI : Field (M ⊗[K] L) :=
      (tensorProduct_isField_of_finrank_coprime
        K M L hcoprime).toField
    IsGalois M (M ⊗[K] L) := by
  let N := M ⊗[K] L
  let : Field N :=
    (tensorProduct_isField_of_finrank_coprime
      K M L hcoprime).toField
  have hfinite : FiniteDimensional M N := by
    exact Module.Finite.of_restrictScalars_finite K M N
  let : FiniteDimensional M N := hfinite
  have hlow :
      Nat.card (L ≃ₐ[K] L) ≤
        Nat.card (N ≃ₐ[M] N) :=
    Nat.card_le_card_of_injective
      (tensorBaseChangeAut K M L)
      (tensorBaseChangeAut_injective K M L)
  have hdim :
      Module.finrank M N = Module.finrank K L := by
    exact Module.finrank_baseChange
  have hlow' :
      Module.finrank M N ≤
        Nat.card (N ≃ₐ[M] N) := by
    rw [hdim, ← IsGalois.card_aut_eq_finrank K L]
    exact hlow
  have hupp :
      Nat.card (N ≃ₐ[M] N) ≤
        Module.finrank M N := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  exact
    IsGalois.of_card_aut_eq_finrank M N
      (Nat.le_antisymm hupp hlow')

end TensorAutomorphisms

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.CyclotomicPrimeBaseChange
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
# Prime cyclotomic base change

This file constructs the roots-of-unity base change for a prime-degree
extension.  If `L / K` has prime degree `p`, the
cyclotomic extension `K(μ_p) / K` has degree strictly smaller than `p`.
The two degrees are therefore coprime, and

`K(μ_p) ⊗[K] L`

is an actual field, Galois of degree `p` over `K(μ_p)`.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace KummerTheory

universe u

variable
    (K L : Type u)
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

/-- Over a characteristic-zero field, the concrete cyclotomic field
of order `m` has degree at most `φ(m)`. -/
theorem cyclotomicField_finrank_le_totient
    (F : Type*) [Field F] [CharZero F]
    (m : ℕ) (hm : 0 < m) :
    Module.finrank F (CyclotomicField m F) ≤
      Nat.totient m := by
  let : NeZero m := ⟨hm.ne'⟩
  let C := CyclotomicField m F
  let : IsCyclotomicExtension {m} F C :=
    CyclotomicField.isCyclotomicExtension m F
  let : FiniteDimensional F C :=
    IsCyclotomicExtension.finiteDimensional {m} F C
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension m F).exists_isPrimitiveRoot
      (Set.mem_singleton m) hm.ne'
  have hgen : Algebra.adjoin F ({ζ} : Set C) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have htop :
      IntermediateField.adjoin F ({ζ} : Set C) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra
      F ({ζ} : Set C) hgen
  have hroot :
      Polynomial.aeval ζ
          (Polynomial.cyclotomic m F) = 0 := by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact hζ.isRoot_cyclotomic hm
  have hdegree :
      (minpoly F ζ).natDegree ≤
        (Polynomial.cyclotomic m F).natDegree :=
    Polynomial.natDegree_le_natDegree
      (minpoly.min F ζ
        (Polynomial.cyclotomic.monic m F) hroot)
  calc
    Module.finrank F (CyclotomicField m F) =
        Module.finrank F C := rfl
    _ = Module.finrank F
          (IntermediateField.adjoin F ({ζ} : Set C)) := by
      rw [htop]
      simp
    _ = (minpoly F ζ).natDegree :=
      IntermediateField.adjoin.finrank
        (IsIntegral.of_finite F ζ)
    _ ≤ (Polynomial.cyclotomic m F).natDegree :=
      hdegree
    _ = Nat.totient m :=
      Polynomial.natDegree_cyclotomic m F

/-- The prime cyclotomic base field used for prime-degree base change. -/
abbrev PrimeCyclotomicBase (p : ℕ) :=
  CyclotomicField p K

/-- The tensor-product compositum of `L` and the prime cyclotomic
base field.  Its field structure is constructed below from coprime
degrees. -/
abbrev PrimeCyclotomicPushout (p : ℕ) :=
  PrimeCyclotomicBase K p ⊗[K] L

noncomputable instance primeCyclotomicBaseFiniteDimensional
    (p : ℕ) [NeZero p] :
    FiniteDimensional K (PrimeCyclotomicBase K p) :=
  IsCyclotomicExtension.finiteDimensional
    {p} K (PrimeCyclotomicBase K p)

noncomputable instance primeCyclotomicBaseIsGalois
    (p : ℕ) [NeZero p] :
    IsGalois K (PrimeCyclotomicBase K p) :=
  IsCyclotomicExtension.isGalois
    {p} K (PrimeCyclotomicBase K p)

noncomputable instance primeCyclotomicBaseNumberField
    (p : ℕ) [NeZero p] :
    NumberField (PrimeCyclotomicBase K p) :=
  NumberField.of_module_finite K
    (PrimeCyclotomicBase K p)

/-- Over a characteristic-zero field, the degree of `K(μ_p)` is
strictly smaller than the prime `p`. -/
theorem primeCyclotomicBase_finrank_lt
    (p : ℕ) (hp : p.Prime) :
    Module.finrank K (PrimeCyclotomicBase K p) < p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hle :
      Module.finrank K (PrimeCyclotomicBase K p) ≤
        Nat.totient p :=
    cyclotomicField_finrank_le_totient
      K p hp.pos
  rw [Nat.totient_prime hp] at hle
  exact hle.trans_lt (Nat.sub_one_lt hp.ne_zero)

omit [NumberField L] [IsGalois K L] in
/-- The cyclotomic degree is coprime to a prime-degree extension. -/
theorem primeCyclotomicBase_finrank_coprime
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    (Module.finrank K (PrimeCyclotomicBase K p)).Coprime
      (Module.finrank K L) := by
  rw [hdegree]
  exact
    (Nat.coprime_of_lt_prime
      (ne_of_gt Module.finrank_pos)
      (primeCyclotomicBase_finrank_lt
        (K := K) p hp)
      hp).symm

/-- The field structure on the prime cyclotomic pushout, obtained
from coprime degrees. -/
@[reducible]
noncomputable def primeCyclotomicPushoutField
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    Field (PrimeCyclotomicPushout K L p) :=
  (tensorProduct_isField_of_finrank_coprime
    K (PrimeCyclotomicBase K p) L
    (primeCyclotomicBase_finrank_coprime
      (K := K) (L := L) p hp hdegree)).toField

/-- The canonical left-factor algebra structure, restated after
installing the field structure on the tensor product. -/
@[reducible]
noncomputable def primeCyclotomicPushoutAlgebra
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) := by
  letI : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  exact Algebra.TensorProduct.leftAlgebra

omit [IsGalois K L] in
/-- The pushout has the expected degree over the cyclotomic base. -/
theorem primeCyclotomicPushout_finrank
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    Module.finrank
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) =
      p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  rw [Module.finrank_baseChange, hdegree]

/-- The prime cyclotomic pushout is Galois over `K(μ_p)`. -/
theorem primeCyclotomicPushout_isGalois
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    IsGalois
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  exact
    tensorProduct_isGalois_of_finrank_coprime
      K (PrimeCyclotomicBase K p) L
      (primeCyclotomicBase_finrank_coprime
        (K := K) (L := L) p hp hdegree)

omit [IsGalois K L] in
/-- The prime cyclotomic pushout is again a number field. -/
theorem primeCyclotomicPushout_numberField
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    NumberField (PrimeCyclotomicPushout K L p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  exact
    NumberField.of_module_finite
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p)

/-- The cyclotomic base contains a primitive `p`-th root of unity. -/
theorem primeCyclotomicBase_primitiveRoots_nonempty
    (p : ℕ) (hp : p.Prime) :
    (primitiveRoots p (PrimeCyclotomicBase K p)).Nonempty := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension p K).exists_isPrimitiveRoot
      (Set.mem_singleton p) hp.ne_zero
  exact ⟨ζ, (mem_primitiveRoots hp.pos).2 hζ⟩

/-- The Galois group after cyclotomic base change is cyclic of prime
order. -/
theorem primeCyclotomicPushout_isCyclic
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    letI : IsGalois
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushout_isGalois
        K L p hp hdegree
    IsCyclic
      (PrimeCyclotomicPushout K L p ≃ₐ[
        PrimeCyclotomicBase K p]
        PrimeCyclotomicPushout K L p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  let : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  let : IsGalois
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushout_isGalois
      K L p hp hdegree
  let : Fact p.Prime := ⟨hp⟩
  exact
    isCyclic_of_prime_card (p := p) (by
      rw [IsGalois.card_aut_eq_finrank,
        primeCyclotomicPushout_finrank
          K L p hp hdegree])

/-- Prime-degree Kummer coordinates for the base-changed Galois group,
in the exact one-coordinate form used by the prime-degree Kummer coordinate construction. -/
noncomputable def primeCyclotomicPushoutGalEquivPiZMod
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Field (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutField K L p hp hdegree
    letI : Algebra
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushoutAlgebra K L p hp hdegree
    letI : IsGalois
        (PrimeCyclotomicBase K p)
        (PrimeCyclotomicPushout K L p) :=
      primeCyclotomicPushout_isGalois
        K L p hp hdegree
    (PrimeCyclotomicPushout K L p ≃ₐ[
        PrimeCyclotomicBase K p]
        PrimeCyclotomicPushout K L p) ≃*
      (Fin 1 → Multiplicative (ZMod p)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Field (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutField K L p hp hdegree
  letI : Algebra
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushoutAlgebra K L p hp hdegree
  letI : IsGalois
      (PrimeCyclotomicBase K p)
      (PrimeCyclotomicPushout K L p) :=
    primeCyclotomicPushout_isGalois
      K L p hp hdegree
  let G :=
    PrimeCyclotomicPushout K L p ≃ₐ[
      PrimeCyclotomicBase K p]
      PrimeCyclotomicPushout K L p
  letI : IsCyclic G :=
    primeCyclotomicPushout_isCyclic
      K L p hp hdegree
  have hcardG : Nat.card G = p := by
    dsimp only [G]
    rw [IsGalois.card_aut_eq_finrank,
      primeCyclotomicPushout_finrank
        K L p hp hdegree]
  exact
    (hcardG ▸ (zmodCyclicMulEquiv
      (inferInstance : IsCyclic G)).symm).trans
      (MulEquiv.piUnique
        (fun _ : Fin 1 => Multiplicative (ZMod p))).symm

end KummerTheory

end

end

-- Begin source: ClassFieldTheory.KummerTheory.Concrete.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Concrete Kummer theory

Root characters, radical quotients, finite and infinite generation, the local
unramified unit criterion, and the perfect Kummer pairing for actual field
extensions.
-/

end

-- Begin source: ClassFieldTheory.KummerTheory.All
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Kummer theory

Public root for the reusable Kummer-theory layer used by abstract class formations.
-/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteUnramifiedTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite-prime unramifiedness in towers of number fields

This file records the tower properties of being unramified at every
finite prime.  The transitivity and intermediate-field arguments are
proved from multiplicativity of ramification indices.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

attribute [local instance] Ideal.Quotient.field

universe u v w

/-- A number-field extension is unramified at finite places when every
height-one prime of the top ring of integers is unramified over the
base ring of integers. -/
def IsUnramifiedAtFinitePlaces
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 L),
    Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal

namespace IsUnramifiedAtFinitePlaces

/-- The identity extension is unramified at every finite place. -/
theorem refl
    (K : Type u) [Field K] [NumberField K] :
    IsUnramifiedAtFinitePlaces K K := by
  intro P
  change Algebra.FormallyUnramified (𝓞 K) (Localization P.asIdeal.primeCompl)
  infer_instance

variable
    {k : Type u} {K : Type v} {F : Type w}
    [Field k] [NumberField k]
    [Field K] [NumberField K]
    [Field F] [NumberField F]
    [Algebra k K] [Algebra k F] [Algebra K F]
    [IsScalarTower k K F]

/-- Finite-prime unramifiedness is transitive in a tower of number
fields. -/
theorem trans
    (hkK : IsUnramifiedAtFinitePlaces k K)
    (hKF : IsUnramifiedAtFinitePlaces K F) :
    IsUnramifiedAtFinitePlaces k F := by
  intro P
  let p : HeightOneSpectrum (𝓞 K) :=
    finitePlaceBelow (K := K) P
  let hPp : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let : Module.Finite (𝓞 k) (𝓞 K) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := K)
  let : Module.Finite (𝓞 K) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := K) (L := F)
  let : Module.Finite (𝓞 k) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := F)
  let hkKp :
      Algebra.IsUnramifiedAt (𝓞 k) p.asIdeal :=
    hkK p
  let hKFP :
      Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal :=
    hKF P
  have hLower :
      p.asIdeal.ramificationIdx (𝓞 k) = 1 :=
    Ideal.ramificationIdx_eq_one p.asIdeal (𝓞 k)
  have hUpper :
      P.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    Ideal.ramificationIdx_eq_one P.asIdeal (𝓞 K)
  have hTower :
      P.asIdeal.ramificationIdx (𝓞 k) =
        p.asIdeal.ramificationIdx (𝓞 k) *
          P.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower
      (R := 𝓞 k) p.asIdeal P.asIdeal
  have hTop :
      P.asIdeal.ramificationIdx (𝓞 k) = 1 := by
    rw [hTower, hLower, hUpper, one_mul]
  have hBasePrime :
      P.asIdeal.under (𝓞 k) ≠ ⊥ := by
    simpa only [finitePlaceBelow_asIdeal] using
      (finitePlaceBelow (K := k) P).ne_bot
  let : Finite ((𝓞 k) ⧸ P.asIdeal.under (𝓞 k)) :=
    Ring.HasFiniteQuotients.finiteQuotient hBasePrime
  let :
      PerfectField (P.asIdeal.under (𝓞 k)).ResidueField :=
    PerfectField.ofFinite
  exact
    (Ideal.ramificationIdx_eq_one_iff
      (R := 𝓞 k) (S := 𝓞 F) (q := P.asIdeal)).1 hTop

/-- If the top of a number-field tower is unramified over the bottom,
then it is unramified over the intermediate field. -/
theorem top
    (hkF : IsUnramifiedAtFinitePlaces k F) :
    IsUnramifiedAtFinitePlaces K F := by
  intro P
  let :
      Algebra.IsUnramifiedAt (𝓞 k) P.asIdeal :=
    hkF P
  exact
    Algebra.IsUnramifiedAt.of_restrictScalars
      (𝓞 k) P.asIdeal

/-- If the top of a number-field tower is unramified over the bottom,
then the intermediate field is unramified over the bottom. -/
theorem bot
    (hkF : IsUnramifiedAtFinitePlaces k F) :
    IsUnramifiedAtFinitePlaces k K := by
  intro p
  let : Module.Finite (𝓞 k) (𝓞 K) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := K)
  let : Module.Finite (𝓞 K) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := K) (L := F)
  let : Module.Finite (𝓞 k) (𝓞 F) :=
    HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
      (K := k) (L := F)
  obtain ⟨⟨P, hPprime, hPp⟩⟩ :=
    p.asIdeal.nonempty_primesOver (S := 𝓞 F)
  let : P.IsPrime := hPprime
  let : P.LiesOver p.asIdeal := hPp
  have hPne : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P
  let P' : HeightOneSpectrum (𝓞 F) :=
    { asIdeal := P
      isPrime := hPprime
      ne_bot := hPne }
  let :
      Algebra.IsUnramifiedAt (𝓞 k) P :=
    hkF P'
  have hTop :
      P.ramificationIdx (𝓞 k) = 1 :=
    Ideal.ramificationIdx_eq_one P (𝓞 k)
  have hTower :
      P.ramificationIdx (𝓞 k) =
        p.asIdeal.ramificationIdx (𝓞 k) *
          P.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower
      (R := 𝓞 k) p.asIdeal P
  have hLower :
      p.asIdeal.ramificationIdx (𝓞 k) = 1 :=
    (mul_eq_one.mp (hTower.symm.trans hTop)).1
  have hBasePrime :
      p.asIdeal.under (𝓞 k) ≠ ⊥ := by
    simpa only [finitePlaceBelow_asIdeal] using
      (finitePlaceBelow (K := k) p).ne_bot
  let : Finite ((𝓞 k) ⧸ p.asIdeal.under (𝓞 k)) :=
    Ring.HasFiniteQuotients.finiteQuotient hBasePrime
  let :
      PerfectField (p.asIdeal.under (𝓞 k)).ResidueField :=
    PerfectField.ofFinite
  exact
    (Ideal.ramificationIdx_eq_one_iff
      (R := 𝓞 k) (S := 𝓞 K) (q := p.asIdeal)).1 hLower

end IsUnramifiedAtFinitePlaces

end

end
