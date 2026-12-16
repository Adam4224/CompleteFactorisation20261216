-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0111
public import DZ436.P0130
public import DZ436.P0142
public import DZ436.P0145
public import DZ436.P0062
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormProperties
public import GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.Cardinality
public import GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.TateComparison
public import DZ436.P0042
public import DZ436.P0049
public import DZ436.P0134
public import DZ436.P0157
public import DZ436.P0173
public import DZ436.P0178
public import DZ436.P0177
public import DZ436.P0155

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.NormQuotient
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
# Ideles in the ordinary idele-class norm quotient

This file supplies the useful composite from ideles to the quotient
of `C_K` by the range of the ordinary norm `C_L → C_K`, used by the
global norm-residue-symbol constructions.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

local instance normQuotientIdeleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The composite from ideles to the canonical class norm quotient
`C_K / N_{L/K} C_L`. -/
def globalNormClassFromIdele :
    IdeleGroup K →*
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range :=
  (QuotientGroup.mk'
      (_root_.ideleClassNorm K L).range).comp
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K))

omit [FiniteDimensional K L] in
/-- The map from ideles to the class norm quotient factors through
`C_K`, so it kills every principal idele. -/
@[simp]
theorem globalNormClassFromIdele_principalIdele
    (x : Kˣ) :
    globalNormClassFromIdele K L
        (IdeleGroup.principalIdele K x) = 1 := by
  rw [globalNormClassFromIdele, MonoidHom.comp_apply]
  have hclass :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x) = 1 :=
    (QuotientGroup.eq_one_iff
      (IdeleGroup.principalIdele K x)).2 ⟨x, rfl⟩
  rw [hclass, map_one]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteLocalFamily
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
# Finite local families of ideles

A finite family of local elements, extended by `1`, is the product of its
one-place ideles.  Applying the global norm-quotient map gives the finite
product identity.  The quotient map itself factors through idele classes
and therefore kills principal ideles.
-/

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K : Type*} [Field K] [NumberField K]

/-- A finite local family is the product of its one-place ideles. -/
theorem prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    (∏ v : ↥S, finitePlaceIdele v.1 (a v)) =
      IdeleGroup.ideleOfFiniteLocalFamily S a := by
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (∏ v : ↥S, finitePlaceIdele v.1 (a v)) =
        IdeleGroup.infiniteComponent w
          (IdeleGroup.ideleOfFiniteLocalFamily S a)
    rw [map_prod]
    have hfactor :
        ∀ v : ↥S,
          IdeleGroup.infiniteComponent w
              (finitePlaceIdele v.1 (a v)) = 1 := by
      intro v
      exact finitePlaceIdele_infiniteComponent v.1 w (a v)
    have hright :
        IdeleGroup.infiniteComponent w
            (IdeleGroup.ideleOfFiniteLocalFamily S a) = 1 :=
      rfl
    rw [hright]
    simp_rw [hfactor]
    simp
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (∏ v : ↥S, finitePlaceIdele v.1 (a v)) =
        (IdeleGroup.ideleOfFiniteLocalFamily S a).2 w
    rw [map_prod]
    by_cases hw : w ∈ S
    · let vw : ↥S := ⟨w, hw⟩
      rw [Finset.prod_eq_single vw]
      · calc
          IdeleGroup.finiteComponent w
              (finitePlaceIdele vw.1 (a vw)) =
              a vw := by
                simpa [vw] using
                  finitePlaceIdele_finiteComponent_same
                    w (a vw)
          _ = (IdeleGroup.ideleOfFiniteLocalFamily S a).2 w :=
            (IdeleGroup.finiteIdeleOfFinset_apply_mem
              S a vw).symm
      · intro b _ hbw
        apply finitePlaceIdele_finiteComponent_of_ne
        intro h
        apply hbw
        apply Subtype.ext
        exact h.symm
      · intro hvw
        exact (hvw (Finset.mem_univ vw)).elim
    · calc
        ∏ v : ↥S,
            IdeleGroup.finiteComponent w
              (finitePlaceIdele v.1 (a v)) =
            1 := by
              apply Finset.prod_eq_one
              intro v _
              apply finitePlaceIdele_finiteComponent_of_ne
              intro h
              apply hw
              rw [h]
              exact v.2
        _ = (IdeleGroup.ideleOfFiniteLocalFamily S a).2 w :=
          (IdeleGroup.finiteIdeleOfFinset_apply_notMem
            S a w hw).symm

/-- Applying any multiplicative global symbol to a finite local family
gives the product of the one-place symbols. -/
theorem map_ideleOfFiniteLocalFamily_eq_prod_local
    {A : Type*} [CommGroup A]
    (f : IdeleGroup K →* A)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    f (IdeleGroup.ideleOfFiniteLocalFamily S a) =
      ∏ v : ↥S, f (finitePlaceIdele v.1 (a v)) := by
  rw [← map_prod,
    prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily]

section NormQuotient

variable
    (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

local instance finiteLocalFamilyIdeleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance finiteLocalFamilyIdeleClassGroupCommGroup :
    CommGroup (IdeleClassGroup K) :=
  open scoped IsMulCommutative in
  inferInstance

omit [FiniteDimensional K L] in
/-- The finite-support product formula for the global
norm-quotient symbol. -/
theorem globalNormClass_finiteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    globalNormClassFromIdele K L
        (IdeleGroup.ideleOfFiniteLocalFamily S a) =
      ∏ v : ↥S,
        globalNormClassFromIdele K L
          (finitePlaceIdele v.1 (a v)) :=
  map_ideleOfFiniteLocalFamily_eq_prod_local
    (globalNormClassFromIdele K L) S a

end NormQuotient

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.HasseNormPrinciple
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
# The Hasse norm principle: the concrete local-global map

This file proves the Hasse norm principle on the actual idele and field norm
maps.  The local condition is expressed canonically:
at a place `v` it is the image of the determinant norm on
`K_v ⊗[K] L`.  At finite places this is the chosen completion norm
subgroup by
`_root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup`.

The resulting homomorphism

`Kˣ / N(Lˣ) ⟶ I_K / I_K,loc-norm`

is the concrete diagonal local-norm map.  Its injectivity is exactly the
Hasse norm principle.  The global-to-local inclusion and this equivalence
are independent of the global class-field axiom; the reverse inclusion
follows from degree-minus-one Tate-cohomology vanishing.
-/

open scoped NumberField TensorProduct
open NumberField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

open CategoryTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand

private theorem mulExact_transport_mulEquiv
    {A B C B' C' : Type*}
    [Monoid A] [Monoid B] [Monoid C] [Monoid B'] [Monoid C']
    (f : A →* B) (g : B →* C)
    (eB : B ≃* B') (eC : C ≃* C')
    (h : Function.MulExact f g) :
    Function.MulExact
      (eB.toMonoidHom.comp f)
      (eC.toMonoidHom.comp (g.comp eB.symm.toMonoidHom)) := by
  intro y
  show
    eC (g (eB.symm y)) = 1 ↔
      ∃ x, eB (f x) = y
  constructor
  · intro hy
    have hy' : g (eB.symm y) = 1 :=
      eC.map_eq_one_iff.mp hy
    obtain ⟨x, hx⟩ := (h (eB.symm y)).mp hy'
    refine ⟨x, ?_⟩
    simpa only [eB.apply_symm_apply] using congrArg eB hx
  · rintro ⟨x, hx⟩
    apply eC.map_eq_one_iff.mpr
    apply (h (eB.symm y)).mpr
    refine ⟨x, ?_⟩
    apply eB.injective
    simpa only [eB.apply_symm_apply] using hx

 noncomputable def tateH0FixedCycle
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    (tateComplex (Rep.ofMulDistribMulAction G A)).cycles 0 := by
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let eS : (tateComplex M).sc' (-1) 0 1 ≅ S :=
    ShortComplex.isoMk
      (by exact groupHomology.chainsIso₀ M)
      (groupCohomology.cochainsIso₀ M)
      (groupCohomology.cochainsIso₁ M)
      (by
        show
          (groupHomology.chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
            M.tateNorm ≫ (groupCohomology.cochainsIso₀ M).hom
        rw [Rep.tateNorm]
        simp)
      (groupCohomology.comp_d₀₁_eq M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  exact
    ((tateComplex M).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).inv
      ((ShortComplex.cyclesMapIso eS).inv
        (S.moduleCatCyclesIso.inv x))

private theorem tateH0FixedCycle_iCycles
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    let M := Rep.ofMulDistribMulAction G A
    (tateComplex M).iCycles 0 (tateH0FixedCycle a) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1) := by
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let eS : (tateComplex M).sc' (-1) 0 1 ≅ S :=
    ShortComplex.isoMk
      (by exact groupHomology.chainsIso₀ M)
      (groupCohomology.cochainsIso₀ M)
      (groupCohomology.cochainsIso₁ M)
      (by
        show
          (groupHomology.chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
            M.tateNorm ≫ (groupCohomology.cochainsIso₀ M).hom
        rw [Rep.tateNorm]
        simp)
      (groupCohomology.comp_d₀₁_eq M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  show
    (((((tateComplex M).cyclesIsoSc'
            (-1) 0 1 (by simp) (by simp)).inv ≫
          (tateComplex M).iCycles 0).hom
      ((ShortComplex.cyclesMapIso eS).inv
        (S.moduleCatCyclesIso.inv x)))) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1)
  rw [HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  show
    (((ShortComplex.cyclesMap eS.inv ≫
          ((tateComplex M).sc' (-1) 0 1).iCycles).hom
      (S.moduleCatCyclesIso.inv x))) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1)
  rw [ShortComplex.cyclesMap_i]
  show
    (((S.moduleCatCyclesIso.inv ≫ S.iCycles ≫ eS.inv.τ₂).hom x)) =
      (groupCohomology.cochainsIso₀ M).inv
        (by
          show Additive A
          exact Additive.ofMul a.1)
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
  show
    (groupCohomology.cochainsIso₀
        (Rep.ofMulDistribMulAction G A)).inv (Additive.ofMul a.1) =
      (groupCohomology.cochainsIso₀
        (Rep.ofMulDistribMulAction G A)).inv (Additive.ofMul a.1)
  rfl

private theorem tateH0FixedCycle_map
    {G A B : Type}
    [Group G] [Fintype G] [CommGroup A] [CommGroup B]
    [MulDistribMulAction G A] [MulDistribMulAction G B]
    (f : A →* B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a)
    (a : fixedSubgroup G A) :
    let φ := equivariantRepHom f hf
    let b : fixedSubgroup G B :=
      ⟨f a, fun g ↦ by rw [← hf g a, a.2 g]⟩
    HomologicalComplex.cyclesMap (tateComplex.map φ) 0
        (tateH0FixedCycle a) =
      tateH0FixedCycle b := by
  let MA := Rep.ofMulDistribMulAction G A
  let MB := Rep.ofMulDistribMulAction G B
  let φ := equivariantRepHom f hf
  let b : fixedSubgroup G B :=
    ⟨f a, fun g ↦ by rw [← hf g a, a.2 g]⟩
  apply
    (ModuleCat.mono_iff_injective ((tateComplex MB).iCycles 0)).1
      inferInstance
  show
    (((HomologicalComplex.cyclesMap (tateComplex.map φ) 0 ≫
          (tateComplex MB).iCycles 0).hom
        (tateH0FixedCycle a))) =
      (tateComplex MB).iCycles 0 (tateH0FixedCycle b)
  rw [HomologicalComplex.cyclesMap_i]
  simp only [ModuleCat.comp_apply]
  rw [tateH0FixedCycle_iCycles a, tateH0FixedCycle_iCycles b]
  apply
    (ModuleCat.mono_iff_injective
      (groupCohomology.cochainsIso₀ MB).hom).1 inferInstance
  show
    (((groupCohomology.cochainsMap (.id G) φ).f 0 ≫
          (groupCohomology.cochainsIso₀ MB).hom).hom
        ((groupCohomology.cochainsIso₀ MA).inv
          (by
            show Additive A
            exact Additive.ofMul a.1))) =
      (groupCohomology.cochainsIso₀ MB).hom
        ((groupCohomology.cochainsIso₀ MB).inv
          (Additive.ofMul b.1))
  rw [groupCohomology.cochainsMap_f_0_comp_cochainsIso₀]
  rfl

private theorem isoZeroBoundary_fixedCycle
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    let M := Rep.ofMulDistribMulAction G A
    let S : ShortComplex (ModuleCat ℤ) :=
      ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
        (Rep.norm_comp_d_eq_zero M)
    (TateCohomology.isoZeroBoundary M).hom
        ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
      S.homologyπ
        (S.moduleCatCyclesIso.inv
          (by
            show LinearMap.ker
              (groupCohomology.d₀₁
                (Rep.ofMulDistribMulAction G A)).hom
            exact ⟨Additive.ofMul a.1, by
              rw [groupCohomology.d₀₁_ker_eq_invariants]
              intro g
              apply Additive.ofMul.injective
              exact a.2 g⟩)) := by
  dsimp only
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let eSc :
      (tateComplex M).sc 0 ≅ (tateComplex M).sc' (-1) 0 1 :=
    (tateComplex M).isoSc' (-1) 0 1 (by simp) (by simp)
  let eS : (tateComplex M).sc' (-1) 0 1 ≅ S :=
    ShortComplex.isoMk
      (by exact groupHomology.chainsIso₀ M)
      (groupCohomology.cochainsIso₀ M)
      (groupCohomology.cochainsIso₁ M)
      (by
        show
          (groupHomology.chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
            M.tateNorm ≫ (groupCohomology.cochainsIso₀ M).hom
        rw [Rep.tateNorm]
        simp)
      (groupCohomology.comp_d₀₁_eq M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  let y : S.cycles := S.moduleCatCyclesIso.inv x
  have hcycle :
      ShortComplex.cyclesMap eS.hom
          (((tateComplex M).cyclesIsoSc'
            (-1) 0 1 (by simp) (by simp)).hom
            (tateH0FixedCycle a)) =
        y := by
    rw [show
      tateH0FixedCycle a =
        ((tateComplex M).cyclesIsoSc'
          (-1) 0 1 (by simp) (by simp)).inv
          ((ShortComplex.cyclesMapIso eS).inv y) by
      rfl]
    show
      (ShortComplex.cyclesMapIso eS).hom
          (((tateComplex M).cyclesIsoSc'
              (-1) 0 1 (by simp) (by simp)).hom
            (((tateComplex M).cyclesIsoSc'
                (-1) 0 1 (by simp) (by simp)).inv
              ((ShortComplex.cyclesMapIso eS).inv y))) =
        y
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have hIso :
      (TateCohomology.isoZeroBoundary M).hom =
        ((tateComplex M).homologyIsoSc'
            (-1) 0 1 (by simp) (by simp)).hom ≫
          ShortComplex.homologyMap eS.hom := by
    show
      ShortComplex.homologyMap ((eSc ≪≫ eS).hom) =
        ShortComplex.homologyMap eSc.hom ≫
          ShortComplex.homologyMap eS.hom
    rw [Iso.trans_hom, ShortComplex.homologyMap_comp]
  rw [hIso]
  show
    ((((tateComplex M).homologyπ 0 ≫
        ((tateComplex M).homologyIsoSc'
          (-1) 0 1 (by simp) (by simp)).hom) ≫
      ShortComplex.homologyMap eS.hom).hom
        (tateH0FixedCycle a)) =
    S.homologyπ y
  rw [HomologicalComplex.π_homologyIsoSc'_hom]
  rw [Category.assoc, ShortComplex.homologyπ_naturality]
  simp only [ModuleCat.comp_apply]
  exact congrArg (fun z : S.cycles ↦ S.homologyπ z) hcycle

private theorem tateH0IsoHerbrandH0_fixedCycle
    {G A : Type}
    [Group G] [Fintype G] [CommGroup A]
    [MulDistribMulAction G A]
    (a : fixedSubgroup G A) :
    (tateH0IsoHerbrandH0 (G := G) (A := A)).hom
        ((tateComplex (Rep.ofMulDistribMulAction G A)).homologyπ 0
          (tateH0FixedCycle a)) =
      Additive.ofMul (HerbrandH0.mk a) := by
  let M := Rep.ofMulDistribMulAction G A
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk M.norm.asHom.toModuleCatHom (groupCohomology.d₀₁ M)
      (Rep.norm_comp_d_eq_zero M)
  let x : S.moduleCatLeftHomologyData.K := by
    show LinearMap.ker
      (groupCohomology.d₀₁ (Rep.ofMulDistribMulAction G A)).hom
    exact ⟨Additive.ofMul a.1, by
      rw [groupCohomology.d₀₁_ker_eq_invariants]
      intro g
      apply Additive.ofMul.injective
      exact a.2 g⟩
  let y : S.cycles := S.moduleCatCyclesIso.inv x
  have hz :
      (TateCohomology.isoZeroBoundary M).hom
          ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
        S.homologyπ y := by
    exact isoZeroBoundary_fixedCycle a
  show
    (tateH0IsoHerbrandH0 (G := G) (A := A)).hom
        (show tateCohomology M 0 from
          (tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
      Additive.ofMul (HerbrandH0.mk a)
  have hy :
      S.moduleCatHomologyIso.hom (S.homologyπ y) =
        S.moduleCatLeftHomologyData.π x := by
    rw [ShortComplex.π_moduleCatCyclesIso_hom_apply]
    rw [show y = S.moduleCatCyclesIso.inv x by rfl,
      Iso.inv_hom_id_apply]
    rfl
  have hPresentation :
      ∃ eQ : S.moduleCatLeftHomologyData.H ≅
          ModuleCat.of ℤ (Additive (HerbrandH0 G A)),
        tateH0IsoHerbrandH0 (G := G) (A := A) =
            TateCohomology.isoZeroBoundary M ≪≫
              S.moduleCatHomologyIso ≪≫ eQ ∧
          eQ.hom (S.moduleCatLeftHomologyData.π x) =
            Additive.ofMul (HerbrandH0.mk a) := by
    exact ⟨_, rfl, rfl⟩
  obtain ⟨eQ, hIso, hQ⟩ := hPresentation
  calc
    (tateH0IsoHerbrandH0 (G := G) (A := A)).hom
        ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) =
      (TateCohomology.isoZeroBoundary M ≪≫
        S.moduleCatHomologyIso ≪≫ eQ).hom
          ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)) :=
      congrArg
        (fun e ↦ e.hom
          ((tateComplex M).homologyπ 0 (tateH0FixedCycle a))) hIso
    _ = eQ.hom
        (S.moduleCatHomologyIso.hom
          ((TateCohomology.isoZeroBoundary M).hom
            ((tateComplex M).homologyπ 0 (tateH0FixedCycle a)))) := rfl
    _ = eQ.hom (S.moduleCatHomologyIso.hom (S.homologyπ y)) :=
      congrArg (fun z ↦ eQ.hom (S.moduleCatHomologyIso.hom z)) hz
    _ = eQ.hom (S.moduleCatLeftHomologyData.π x) :=
      congrArg (fun z ↦ eQ.hom z) hy
    _ = Additive.ofMul (HerbrandH0.mk a) := hQ

/-- Ideles whose component at every infinite place lies in the image of
the determinant norm on the corresponding archimedean local tensor
algebra. -/
def allInfinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
  [FiniteDimensional K L] :
    Subgroup (IdeleGroup K) :=
  ⨅ v : InfinitePlace K,
    (Units.map
      (Algebra.norm v.Completion :
        (v.Completion ⊗[K] L) →* v.Completion)).range.comap
      (IdeleGroup.infiniteComponent v)

/-- The simultaneous determinant-norm condition at every finite and
infinite place. -/
def allPlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subgroup (IdeleGroup K) :=
  allFinitePlaceLocalNormCondition (K := K) (L := L) ⊓
    allInfinitePlaceLocalNormCondition (K := K) (L := L)

/-- Every global relative-idele norm is a local determinant norm at every
place. -/
theorem relativeIdeleNorm_range_le_allPlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (RelativeIdeleGroup.norm K L).range ≤
      allPlaceLocalNormCondition (K := K) (L := L) := by
  intro a ha
  refine ⟨relativeIdeleNorm_range_le_allFinitePlaceLocalNormCondition
      (K := K) (L := L) ha, ?_⟩
  rcases ha with ⟨b, rfl⟩
  rw [allInfinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  exact
    ⟨RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v b,
      (RelativeIdeleGroup.infiniteComponent_norm
        (K := K) (L := L) v b).symm⟩

/-- An idele is a relative-idele norm exactly when every one of its
finite and infinite components is a determinant norm.  The nontrivial
reverse inclusion uses the restricted-product preimage construction:
integral local preimages are chosen at almost every finite place. -/
theorem relativeIdeleNorm_range_eq_allPlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (RelativeIdeleGroup.norm K L).range =
      allPlaceLocalNormCondition (K := K) (L := L) := by
  apply le_antisymm
  · exact
      relativeIdeleNorm_range_le_allPlaceLocalNormCondition
        (K := K) (L := L)
  · intro a ha
    apply
      (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms
        (K := K) (L := L) a).2
    constructor
    · intro v
      have hv :
          IdeleGroup.infiniteComponent v a ∈
            (Units.map
              (Algebra.norm v.Completion :
                (v.Completion ⊗[K] L) →* v.Completion)).range := by
        exact
          Subgroup.mem_iInf.mp
            (show
              a ∈ allInfinitePlaceLocalNormCondition
                (K := K) (L := L) from ha.2) v
      simpa [_root_.infiniteTensorNormSubgroup,
        _root_.infiniteTensorDetNorm] using hv
    · intro v
      have hv :
          IdeleGroup.finiteComponent v a ∈
            _root_.chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v := by
        exact
          Subgroup.mem_iInf.mp
            (show
              a ∈ allFinitePlaceLocalNormCondition
                (K := K) (L := L) from ha.1) v
      rw [
        _root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
      exact hv

/-- The actual global field-norm subgroup `N_{L/K}(Lˣ)` of `Kˣ`. -/
def globalFieldNormSubgroup
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Subgroup Kˣ :=
  (Units.map
    (Algebra.norm K : L →* K)).range

/-- Base-field units that are determinant norms at every completion. -/
def everywhereLocalFieldNormSubgroup
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subgroup Kˣ :=
  (allPlaceLocalNormCondition (K := K) (L := L)).comap
    (IdeleGroup.principalIdele K)

/-- A global field norm is a local norm at every place.  This is the
unconditional direction of the Hasse norm principle. -/
theorem globalFieldNormSubgroup_le_everywhereLocalFieldNormSubgroup
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    globalFieldNormSubgroup K L ≤
      everywhereLocalFieldNormSubgroup K L := by
  rintro x ⟨y, rfl⟩
  show
    IdeleGroup.principalIdele K
        (Units.map
          (Algebra.norm K : L →* K) y) ∈
      allPlaceLocalNormCondition (K := K) (L := L)
  rw [← RelativeIdeleGroup.norm_principalIdele K L y]
  exact
    relativeIdeleNorm_range_le_allPlaceLocalNormCondition
      (K := K) (L := L) ⟨_, rfl⟩

/-- The map
`H⁰(G, P_L) → H⁰(G, I_L)` induced by the actual inclusion of principal
relative ideles. -/
noncomputable def principalIdeleHerbrandH0Map
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) →*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) := by
  letI :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let f :=
    equivariantRepHom
      (RelativeIdeleGroup.principalSubgroup K L).subtype
      (RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  let eI :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  exact eI.toMonoidHom.comp <|
    ((tateCohomologyFunctor 0).map f).hom.toAddMonoidHom.toMultiplicative.comp
      eP.symm.toMonoidHom

private theorem principalIdeleHerbrandH0Map_mk
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    ∀ a : fixedSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L),
      principalIdeleHerbrandH0Map K L (HerbrandH0.mk a) =
        HerbrandH0.mk
          (⟨(RelativeIdeleGroup.principalSubgroup K L).subtype a,
            fun σ ↦ by
              rw [← RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
                K L σ a, a.2 σ]⟩ :
            fixedSubgroup (L ≃ₐ[K] L) (RelativeIdeleGroup K L)) := by
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  intro a
  let aI :
      fixedSubgroup (L ≃ₐ[K] L) (RelativeIdeleGroup K L) :=
    ⟨(RelativeIdeleGroup.principalSubgroup K L).subtype a, fun σ ↦ by
      rw [← RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
        K L σ a, a.2 σ]⟩
  let f :=
    equivariantRepHom
      (RelativeIdeleGroup.principalSubgroup K L).subtype
      (RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv.toAddEquiv
  let eI :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup K L)).toLinearEquiv.toAddEquiv
  let cP :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) 0 :=
    (tateComplex
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.principalSubgroup K L))).homologyπ 0
      (tateH0FixedCycle a)
  let cI :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) 0 :=
    (tateComplex
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup K L))).homologyπ 0
      (tateH0FixedCycle aI)
  have hP :
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L)).hom cP =
        (Additive.ofMul (HerbrandH0.mk a) :
          Additive
            (HerbrandH0 (L ≃ₐ[K] L)
              (RelativeIdeleGroup.principalSubgroup K L))) := by
    dsimp only [cP]
    exact tateH0IsoHerbrandH0_fixedCycle a
  have hI :
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L)).hom cI =
        (Additive.ofMul (HerbrandH0.mk aI) :
          Additive (HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup K L))) := by
    dsimp only [cI]
    exact tateH0IsoHerbrandH0_fixedCycle aI
  have hPe :
      eP cP =
        (Additive.ofMul (HerbrandH0.mk a) :
          Additive
            (HerbrandH0 (L ≃ₐ[K] L)
              (RelativeIdeleGroup.principalSubgroup K L))) := by
    show
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L)).hom cP = _
    exact hP
  have hIe :
      eI cI =
        (Additive.ofMul (HerbrandH0.mk aI) :
          Additive (HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup K L))) := by
    show
      (tateH0IsoHerbrandH0
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L)).hom cI = _
    exact hI
  have hc :
      ((tateCohomologyFunctor 0).map f).hom cP = cI := by
    dsimp only [cP, cI]
    show
      ((((tateComplex
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.principalSubgroup K L))).homologyπ 0) ≫
          HomologicalComplex.homologyMap (tateComplex.map f) 0).hom
        (tateH0FixedCycle a)) =
        (tateComplex
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup K L))).homologyπ 0
          (tateH0FixedCycle aI)
    rw [HomologicalComplex.homologyπ_naturality]
    simp only [ModuleCat.comp_apply]
    exact congrArg
      (fun z ↦
        (tateComplex
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup K L))).homologyπ 0 z)
      (by
        simpa only [f, aI] using
          tateH0FixedCycle_map
            (G := L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L).subtype
            (RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
              K L)
            a)
  have hadd :
    eI
        (((tateCohomologyFunctor 0).map f).hom
          (eP.symm
            (Additive.ofMul (HerbrandH0.mk a) :
              Additive
                (HerbrandH0 (L ≃ₐ[K] L)
                  (RelativeIdeleGroup.principalSubgroup K L))))) =
      (Additive.ofMul (HerbrandH0.mk aI) :
        Additive (HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup K L))) := by
    rw [← hPe, eP.symm_apply_apply, ← hIe]
    exact congrArg eI hc
  show
    Additive.toMul
        (eI (((tateCohomologyFunctor 0).map f).hom
          (eP.symm
            (Additive.ofMul (HerbrandH0.mk a) :
              Additive
                (HerbrandH0 (L ≃ₐ[K] L)
                  (RelativeIdeleGroup.principalSubgroup K L)))))) =
      HerbrandH0.mk aI
  exact congrArg Additive.toMul hadd

section IdeleClassConnecting

attribute [local instance]
  RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction
  RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction
  RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction

/-- The low-degree connecting homomorphism
`H⁻¹(G, C_L) → H⁰(G, P_L)` attached to
`1 → P_L → I_L → C_L → 1`. -/
noncomputable def ideleClassToPrincipalConnecting
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)) →*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) := by
  let q :
      RelativeIdeleGroup K L →*
        RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L)
  have hqEquivariant :
      ∀ (τ : L ≃ₐ[K] L) (a : RelativeIdeleGroup K L),
        q (τ • a) = τ • q a :=
    RelativeIdeleGroup.Cohomology.ideleClassQuotientMap_equivariant K L
  have hqExact :
      ∀ a : RelativeIdeleGroup K L,
        q a = 1 ↔
          ∃ p : RelativeIdeleGroup.principalSubgroup K L,
            (RelativeIdeleGroup.principalSubgroup K L).subtype p = a :=
    RelativeIdeleGroup.Cohomology.principalIdele_ideleClass_exact K L
  have hqSurjective : Function.Surjective q :=
    QuotientGroup.mk'_surjective
      (RelativeIdeleGroup.principalSubgroup K L)
  let S :=
    equivariantShortComplex
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
  have hS : S.ShortExact :=
    equivariantShortComplex_shortExact
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
      (hinj := (RelativeIdeleGroup.principalSubgroup K L).subtype_injective)
      (hsurj := hqSurjective)
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  exact eP.toMonoidHom.comp <|
    (TateCohomology.δ hS (-1)).hom.toAddMonoidHom.toMultiplicative

/-- Exactness of the concrete low-degree sequence: the image of
`H⁻¹(G,C_L)` is precisely the kernel of
`H⁰(G,P_L) → H⁰(G,I_L)`. -/
theorem ideleClassToPrincipalConnecting_range_eq_ker
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    MonoidHom.range (ideleClassToPrincipalConnecting K L) =
      MonoidHom.ker (principalIdeleHerbrandH0Map K L) := by
  let q :
      RelativeIdeleGroup K L →*
        RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L)
  have hqEquivariant :
      ∀ (τ : L ≃ₐ[K] L) (a : RelativeIdeleGroup K L),
        q (τ • a) = τ • q a :=
    RelativeIdeleGroup.Cohomology.ideleClassQuotientMap_equivariant K L
  have hqExact :
      ∀ a : RelativeIdeleGroup K L,
        q a = 1 ↔
          ∃ p : RelativeIdeleGroup.principalSubgroup K L,
            (RelativeIdeleGroup.principalSubgroup K L).subtype p = a :=
    RelativeIdeleGroup.Cohomology.principalIdele_ideleClass_exact K L
  have hqSurjective : Function.Surjective q :=
    QuotientGroup.mk'_surjective
      (RelativeIdeleGroup.principalSubgroup K L)
  let S :=
    equivariantShortComplex
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
  have hS : S.ShortExact :=
    equivariantShortComplex_shortExact
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)
      (B := RelativeIdeleGroup K L)
      (C := RelativeIdeleGroup.ClassGroup K L)
      (i := (RelativeIdeleGroup.principalSubgroup K L).subtype)
      (j := q)
      (hi := RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant K L)
      (hj := hqEquivariant)
      (hker := hqExact)
      (hinj := (RelativeIdeleGroup.principalSubgroup K L).subtype_injective)
      (hsurj := hqSurjective)
  let δm :=
    (TateCohomology.δ hS (-1)).hom.toAddMonoidHom.toMultiplicative
  let fm :=
    ((tateCohomologyFunctor 0).map S.f).hom.toAddMonoidHom.toMultiplicative
  let eP :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.principalSubgroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  let eI :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup K L)).toLinearEquiv
      |>.toAddEquiv.toMultiplicative
  let connecting := eP.toMonoidHom.comp δm
  let principal :=
    eI.toMonoidHom.comp (fm.comp eP.symm.toMonoidHom)
  have hbase : Function.MulExact δm fm := by
    apply
      CyclicCohomology.ProfiniteCohomology.Herbrand.mulExact_of_moduleCat_shortComplex_exact
    · simpa using TateCohomology.exact₁ hS (-1)
  have htarget : Function.MulExact connecting principal := by
    exact
      mulExact_transport_mulEquiv δm fm eP eI hbase
  show MonoidHom.range connecting = MonoidHom.ker principal
  exact htarget.monoidHom_ker_eq.symm

end IdeleClassConnecting

/-- Degree-zero Tate cohomology of the actual field-unit action is the
concrete global norm quotient `Kˣ / N_{L/K}(Lˣ)`. -/
noncomputable def fieldUnitsHerbrandH0EquivGlobalNormQuotient
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L) Lˣ ≃*
      Kˣ ⧸ globalFieldNormSubgroup K L := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let eTate :
      (CyclicCohomology.unitsInvariantSubmodule K L ⧸
        CyclicCohomology.unitsTateH0NormSubmodule K L) ≃+
        tateCohomology
          (Rep.ofAlgebraAutOnUnits K L) 0 :=
    (CyclicCohomology.tateUnitsH0IsoInvariantsQuotient
      K L).symm.toLinearEquiv.toAddEquiv
  let e₀ :=
    (LocalClassFieldTheory.herbrandH0MulEquivInvariantsNormQuotient
      K L).trans eTate.toMultiplicative
  let e₁ :
      tateCohomology
          (Rep.ofAlgebraAutOnUnits K L) 0 ≃+
        Additive (LocalFieldTheory.NormQuotient K L) :=
    (CyclicCohomology.H0TateUnitsIsoNormQuotient
      K L).toLinearEquiv.toAddEquiv
  exact
    e₀.trans <|
      e₁.toMultiplicative.trans <|
        (MulEquiv.multiplicativeAdditive
          (LocalFieldTheory.NormQuotient K L)).trans <|
            LocalFieldTheory.normQuotientEquivOfSubgroupEq
              K L (globalFieldNormSubgroup K L) rfl

/-- The map on degree-zero Tate cohomology induced by the actual diagonal
embedding `Lˣ → I_L`. -/
noncomputable def fieldUnitsToRelativeIdeleHerbrandH0
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L) Lˣ →*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  exact
    (principalIdeleHerbrandH0Map K L).comp
      (fieldUnitsHerbrandH0EquivPrincipalIdeles
        K L).toMonoidHom

/-- A base-field unit, regarded as a Galois-fixed unit of the extension
field. -/
noncomputable def baseFieldUnitAsFixedUnit
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (x : Kˣ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    fixedSubgroup (L ≃ₐ[K] L) Lˣ := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  refine
    ⟨Units.map (algebraMap K L) x, ?_⟩
  intro σ
  apply Units.ext
  simp

/-- If the principal idele of a base-field unit is an actual relative
idele norm, its field-unit Tate class maps trivially to relative-idele
Tate cohomology. -/
theorem fieldUnitsHerbrandH0_map_baseFieldUnit_eq_one_of_mem_norm
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (x : Kˣ)
    (hx :
      IdeleGroup.principalIdele K x ∈
        (RelativeIdeleGroup.norm K L).range) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    fieldUnitsToRelativeIdeleHerbrandH0 K L
        (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)) = 1 := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let aP :
      fixedSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) :=
    CyclicCohomology.fixedSubgroupEquivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L)
      (baseFieldUnitAsFixedUnit K L x)
  let aI :
      fixedSubgroup (L ≃ₐ[K] L) (RelativeIdeleGroup K L) :=
    ⟨(RelativeIdeleGroup.principalSubgroup K L).subtype aP, fun σ ↦ by
      rw [← RelativeIdeleGroup.Cohomology.principalIdeleSubtype_equivariant
        K L σ aP, aP.2 σ]⟩
  have hmk : HerbrandH0.mk aI = 1 := by
    apply (HerbrandH0.mk_eq_one_iff aI).2
    obtain ⟨z, hz⟩ := hx
    refine ⟨z, ?_⟩
    show
      tateNorm (L ≃ₐ[K] L) (RelativeIdeleGroup K L) z =
        (aI : RelativeIdeleGroup K L)
    dsimp only [aP,
      aI,
      CyclicCohomology.fixedSubgroupEquivariantMulEquiv,
      fieldUnitsEquivPrincipalIdeles]
    rw [RelativeIdeleGroup.Cohomology.relativeIdele_tateNorm_eq_inclusion_norm,
      hz, RelativeIdeleGroup.inclusion_principalIdele]
    rfl
  have hmap :
      fieldUnitsToRelativeIdeleHerbrandH0 K L
          (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)) =
        HerbrandH0.mk aI := by
    have hfield :
        fieldUnitsHerbrandH0EquivPrincipalIdeles K L
            (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)) =
          HerbrandH0.mk aP := by
      simpa only [fieldUnitsHerbrandH0EquivPrincipalIdeles, aP] using
        CyclicCohomology.herbrandH0EquivariantMulEquiv_mk
          (fieldUnitsEquivPrincipalIdeles K L)
          (fieldUnitsEquivPrincipalIdeles_smul K L)
          (baseFieldUnitAsFixedUnit K L x)
    show
      principalIdeleHerbrandH0Map K L
          (fieldUnitsHerbrandH0EquivPrincipalIdeles K L
            (HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x))) =
        HerbrandH0.mk aI
    rw [hfield]
    simpa only [aI] using
      principalIdeleHerbrandH0Map_mk K L aP
  exact hmap.trans hmk

/-- The connecting map in the low-degree sequence, with its target
transported from principal ideles back to the actual field-unit
cohomology. -/
noncomputable def ideleClassToFieldUnitsConnecting
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)) →*
      HerbrandH0 (L ≃ₐ[K] L) Lˣ := by
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  letI :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  exact
    (fieldUnitsHerbrandH0EquivPrincipalIdeles
      K L).symm.toMonoidHom.comp
        (ideleClassToPrincipalConnecting K L)

/-- Exactness after replacing `H⁰(G,P_L)` by the canonically equivalent
field-unit cohomology `H⁰(G,Lˣ)`. -/
theorem ideleClassToFieldUnitsConnecting_range_eq_ker
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    MonoidHom.range
        (ideleClassToFieldUnitsConnecting K L) =
      MonoidHom.ker
        (fieldUnitsToRelativeIdeleHerbrandH0 K L) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let e :=
    fieldUnitsHerbrandH0EquivPrincipalIdeles K L
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    show
      principalIdeleHerbrandH0Map K L
          (e (e.symm
            (ideleClassToPrincipalConnecting K L c))) = 1
    rw [e.apply_symm_apply]
    exact
      (ideleClassToPrincipalConnecting_range_eq_ker
        K L).le
        ⟨c, rfl⟩
  · intro hq
    change
      principalIdeleHerbrandH0Map K L (e q) = 1 at hq
    have heq :
        e q ∈
          MonoidHom.range
            (ideleClassToPrincipalConnecting K L) := by
      rw [ideleClassToPrincipalConnecting_range_eq_ker K L]
      exact hq
    obtain ⟨c, hc⟩ := heq
    refine ⟨c, ?_⟩
    show e.symm
        (ideleClassToPrincipalConnecting K L c) = q
    rw [hc, e.symm_apply_apply]

/-- Vanishing of `H⁻¹(G,C_L)` makes the diagonal map from field-unit
cohomology to idele cohomology injective. -/
theorem fieldUnitsToRelativeIdeleHerbrandH0_injective_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    Function.Injective
      (fieldUnitsToRelativeIdeleHerbrandH0 K L) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [← ideleClassToFieldUnitsConnecting_range_eq_ker K L]
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c = 1 := Subsingleton.elim c 1
    subst c
    simp
  · intro hq
    have hqOne : q = 1 := Subgroup.mem_bot.mp hq
    subst q
    exact ⟨1, map_one _⟩

/-- Vanishing of `H⁻¹(G,C_L)` gives the reverse inclusion in the Hasse norm
principle through the concrete low-degree sequence. -/
theorem everywhereLocalFieldNormSubgroup_le_global_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    everywhereLocalFieldNormSubgroup K L ≤
      globalFieldNormSubgroup K L := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  intro x hx
  have hxNorm :
      IdeleGroup.principalIdele K x ∈
        (RelativeIdeleGroup.norm K L).range := by
    rw [
      relativeIdeleNorm_range_eq_allPlaceLocalNormCondition
        (K := K) (L := L)]
    exact hx
  let q : HerbrandH0 (L ≃ₐ[K] L) Lˣ :=
    HerbrandH0.mk (baseFieldUnitAsFixedUnit K L x)
  have hqMap :
      fieldUnitsToRelativeIdeleHerbrandH0 K L q = 1 :=
    fieldUnitsHerbrandH0_map_baseFieldUnit_eq_one_of_mem_norm
      K L x hxNorm
  have hq : q = 1 := by
    apply
      fieldUnitsToRelativeIdeleHerbrandH0_injective_of_subsingleton
        K L
    simpa using hqMap
  have hxTate :
      (baseFieldUnitAsFixedUnit K L x : Lˣ) ∈
        tateNormSubgroup (L ≃ₐ[K] L) Lˣ :=
    (HerbrandH0.mk_eq_one_iff
      (baseFieldUnitAsFixedUnit K L x)).1 hq
  obtain ⟨y, hy⟩ := hxTate
  refine ⟨y, ?_⟩
  apply Units.ext
  apply FaithfulSMul.algebraMap_injective K L
  show
    algebraMap K L
        ((Units.map (Algebra.norm K : L →* K) y : Kˣ) : K) =
      algebraMap K L (x : K)
  have hUnits :
      Units.map (algebraMap K L).toMonoidHom
          (Units.map (Algebra.norm K : L →* K) y) =
        Units.map (algebraMap K L).toMonoidHom x := by
    calc
      Units.map (algebraMap K L).toMonoidHom
          (Units.map (Algebra.norm K : L →* K) y) =
          ∏ τ : L ≃ₐ[K] L,
            Units.map τ.toRingEquiv.toMonoidHom y :=
        RelativeIdeleGroup.fieldNormUnits_eq_prod_conjugates K L y
      _ = tateNorm (L ≃ₐ[K] L) Lˣ y := rfl
      _ = (baseFieldUnitAsFixedUnit K L x : Lˣ) := hy
      _ = Units.map (algebraMap K L).toMonoidHom x := rfl
  exact congrArg Units.val hUnits

/-- The concrete diagonal local-norm map.  Its source is the global norm
quotient, while its target kills precisely those ideles satisfying every
local norm condition. -/
noncomputable def hasseNormDiagonal
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Kˣ ⧸ globalFieldNormSubgroup K L →*
      IdeleGroup K ⧸ allPlaceLocalNormCondition (K := K) (L := L) :=
  QuotientGroup.map
    (globalFieldNormSubgroup K L)
    (allPlaceLocalNormCondition (K := K) (L := L))
    (IdeleGroup.principalIdele K)
    globalFieldNormSubgroup_le_everywhereLocalFieldNormSubgroup

/-- The Hasse norm diagonal sends the class of a field unit to the class
of its principal idele. -/
@[simp]
theorem hasseNormDiagonal_mk
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (x : Kˣ) :
    hasseNormDiagonal K L
        (QuotientGroup.mk' (globalFieldNormSubgroup K L) x) =
      QuotientGroup.mk'
        (allPlaceLocalNormCondition (K := K) (L := L))
        (IdeleGroup.principalIdele K x) :=
  rfl

/-- Injectivity of the concrete diagonal is exactly the missing
local-to-global inclusion. -/
theorem hasseNormDiagonal_injective_iff
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Function.Injective (hasseNormDiagonal K L) ↔
      everywhereLocalFieldNormSubgroup K L ≤
        globalFieldNormSubgroup K L := by
  constructor
  · intro hinj x hx
    have hdiag :
        hasseNormDiagonal K L
            (QuotientGroup.mk'
              (globalFieldNormSubgroup K L) x) =
          hasseNormDiagonal K L 1 := by
      rw [map_one, hasseNormDiagonal_mk]
      exact
        (QuotientGroup.eq_one_iff
          (IdeleGroup.principalIdele K x)).2 hx
    have hq :
        QuotientGroup.mk' (globalFieldNormSubgroup K L) x = 1 :=
      hinj hdiag
    exact (QuotientGroup.eq_one_iff x).1 hq
  · intro hlocal
    rw [← MonoidHom.ker_eq_bot_iff]
    apply le_antisymm
    · intro q hq
      refine QuotientGroup.induction_on q ?_ hq
      intro x hx
      have hxlocal :
          x ∈ everywhereLocalFieldNormSubgroup K L := by
        exact
          (QuotientGroup.eq_one_iff
            (IdeleGroup.principalIdele K x)).1 hx
      show
        QuotientGroup.mk'
            (globalFieldNormSubgroup K L) x = 1
      exact (QuotientGroup.eq_one_iff x).2 (hlocal hxlocal)
    · exact bot_le

/-- Equivalent subgroup formulation of the Hasse norm principle. -/
theorem hasseNormDiagonal_injective_iff_subgroup_eq
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Function.Injective (hasseNormDiagonal K L) ↔
      globalFieldNormSubgroup K L =
        everywhereLocalFieldNormSubgroup K L := by
  rw [hasseNormDiagonal_injective_iff]
  exact
    ⟨fun h => le_antisymm
        globalFieldNormSubgroup_le_everywhereLocalFieldNormSubgroup h,
      fun h => h ▸ le_rfl⟩

/-- Degree-minus-one Tate-cohomology vanishing makes the concrete diagonal
local-norm map injective. -/
theorem hasseNormDiagonal_injective_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    Function.Injective (hasseNormDiagonal K L) :=
  hasseNormDiagonal_injective_iff.mpr
    (everywhereLocalFieldNormSubgroup_le_global_of_subsingleton
      K L)

/-- Hasse's norm theorem as equality of the actual global norm subgroup
and the subgroup of elements that are norms at every place. -/
theorem hasseNormPrinciple_of_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Subsingleton
      (letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)))] :
    globalFieldNormSubgroup K L =
      everywhereLocalFieldNormSubgroup K L :=
  (hasseNormDiagonal_injective_iff_subgroup_eq.mp
    (hasseNormDiagonal_injective_of_subsingleton K L))

/-- For a finite cyclic extension, the concrete diagonal from the global
field-norm quotient to the simultaneous local norm quotient is injective.
The cyclic idele-class calculation supplies the required degree-minus-one
Tate-cohomology vanishing. -/
theorem hasseNormDiagonal_injective_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    Function.Injective (hasseNormDiagonal K L) := by
  obtain ⟨sigma, hsigma⟩ :=
    IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let :
      Subsingleton
        (Multiplicative
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) (-1))) :=
    ideleClass_tateHMinusOne_subsingleton_cyclic
      K L sigma hsigma
  exact hasseNormDiagonal_injective_of_subsingleton K L

/-- Hasse's norm theorem for a finite cyclic extension: an element of
`Kˣ` is a global norm from `L` exactly when it is a norm at every place. -/
theorem hasseNormPrinciple_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    globalFieldNormSubgroup K L =
      everywhereLocalFieldNormSubgroup K L :=
  hasseNormDiagonal_injective_iff_subgroup_eq.mp
    (hasseNormDiagonal_injective_cyclic K L)

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinFiniteSupportApproximation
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
# Finite-support reduction for the global Artin map

For a finite abelian extension `L / K`, only finitely many finite local
Artin factors of an idele are nontrivial.  Keeping precisely those finite
components, together with every infinite component, gives an idele with
finite one-place support.  The quotient of the original idele by this
approximation is an actual relative-idele norm: outside the retained
finite set this follows from the local Artin kernel theorem, and at the
retained and infinite places it follows because the quotient component is
one.

Consequently both the preliminary global Artin map and the canonical
idele-class norm quotient may be evaluated on this finite-support
approximation.
-/

open scoped NumberField TensorProduct Classical BigOperators
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

/-- Supply the canonical commutativity used by the finite-support norm quotient. -/
 theorem artinFiniteSupportIdeleClassIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] artinFiniteSupportIdeleClassIsMulCommutative

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The finite places at which the local Artin factor of `a` is
nontrivial. -/
noncomputable def globalArtinFiniteSupport
    (a : IdeleGroup K) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (finitePlaceArtinFactors_hasFiniteMulSupport
    (K := K) (L := L) a).toFinset

/-- Membership in the finite Artin support is equivalent to nontriviality of
the corresponding chosen local Artin factor. -/
@[simp]
theorem mem_globalArtinFiniteSupport_iff
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ globalArtinFiniteSupport (K := K) (L := L) a ↔
      chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v a) ≠ 1 := by
  unfold globalArtinFiniteSupport
  exact
    (finitePlaceArtinFactors_hasFiniteMulSupport
      (K := K) (L := L) a).mem_toFinset

/-- The finite-support Artin approximation of an idele.  It is the
product of the one-place ideles carrying all infinite components and the
one-place ideles carrying exactly the finite components with nontrivial
local Artin factor. -/
noncomputable def artinFiniteSupportApproximation
    (a : IdeleGroup K) :
    IdeleGroup K :=
  (∏ v : InfinitePlace K,
    infinitePlaceIdele v
      (IdeleGroup.infiniteComponent v a)) *
  ∏ v : ↥(globalArtinFiniteSupport
      (K := K) (L := L) a),
    finitePlaceIdele v.1
      (IdeleGroup.finiteComponent v.1 a)

/-- The finite-support Artin approximation retains every infinite
component. -/
@[simp]
theorem artinFiniteSupportApproximation_infiniteComponent
    (a : IdeleGroup K)
    (w : InfinitePlace K) :
    IdeleGroup.infiniteComponent w
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      IdeleGroup.infiniteComponent w a := by
  classical
  rw [artinFiniteSupportApproximation,
    prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily,
    map_mul, map_prod]
  change
    (∏ v : InfinitePlace K,
      IdeleGroup.infiniteComponent w
        (infinitePlaceIdele v
          (IdeleGroup.infiniteComponent v a))) * 1 =
      IdeleGroup.infiniteComponent w a
  rw [mul_one, Finset.prod_eq_single w]
  · exact
      infinitePlaceIdele_infiniteComponent_same w
        (IdeleGroup.infiniteComponent w a)
  · intro v _ hvw
    apply
      infinitePlaceIdele_infiniteComponent_of_ne v w
        (IdeleGroup.infiniteComponent v a)
    intro hwv
    exact hvw hwv.symm
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

/-- At a finite place, the approximation is the original component
exactly on the finite Artin support and is one elsewhere. -/
theorem artinFiniteSupportApproximation_finiteComponent
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup.finiteComponent v
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      if v ∈ globalArtinFiniteSupport
          (K := K) (L := L) a then
        IdeleGroup.finiteComponent v a
      else 1 := by
  classical
  rw [artinFiniteSupportApproximation,
    prod_finitePlaceIdele_eq_ideleOfFiniteLocalFamily]
  have hinfinite :
      IdeleGroup.finiteComponent v
          (∏ w : InfinitePlace K,
            infinitePlaceIdele w
              (IdeleGroup.infiniteComponent w a)) =
        1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro w _
    exact
      infinitePlaceIdele_finiteComponent w v
        (IdeleGroup.infiniteComponent w a)
  rw [map_mul, hinfinite, one_mul]
  change
    IdeleGroup.finiteIdeleOfFinset
        (globalArtinFiniteSupport
          (K := K) (L := L) a)
        (fun w =>
          IdeleGroup.finiteComponent w.1 a) v =
      if v ∈ globalArtinFiniteSupport
          (K := K) (L := L) a then
        IdeleGroup.finiteComponent v a
      else 1
  by_cases hv :
      v ∈ globalArtinFiniteSupport
        (K := K) (L := L) a
  · rw [ite_eq_left hv]
    exact
      IdeleGroup.finiteIdeleOfFinset_apply_mem
        (globalArtinFiniteSupport
          (K := K) (L := L) a)
        (fun w =>
          IdeleGroup.finiteComponent w.1 a)
        ⟨v, hv⟩
  · rw [ite_eq_right hv]
    exact
      IdeleGroup.finiteIdeleOfFinset_apply_notMem
        (globalArtinFiniteSupport
          (K := K) (L := L) a)
        (fun w =>
          IdeleGroup.finiteComponent w.1 a)
        v hv

/-- At a place in the Artin support, the finite-support approximation keeps
the original finite component. -/
@[simp]
theorem artinFiniteSupportApproximation_finiteComponent_of_mem
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∈ globalArtinFiniteSupport
        (K := K) (L := L) a) :
    IdeleGroup.finiteComponent v
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      IdeleGroup.finiteComponent v a := by
  rw [artinFiniteSupportApproximation_finiteComponent,
    ite_eq_left hv]

/-- Away from the Artin support, the finite-support approximation has trivial
finite component. -/
@[simp]
theorem artinFiniteSupportApproximation_finiteComponent_of_notMem
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉ globalArtinFiniteSupport
        (K := K) (L := L) a) :
    IdeleGroup.finiteComponent v
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) =
      1 := by
  rw [artinFiniteSupportApproximation_finiteComponent,
    ite_eq_right hv]

/-- The quotient of an idele by its finite-support Artin approximation
is an actual relative-idele norm. -/
theorem
    artinFiniteSupportApproximation_remainder_mem_relativeIdeleNorm_range
    (a : IdeleGroup K) :
    a * (artinFiniteSupportApproximation
        (K := K) (L := L) a)⁻¹ ∈
      (RelativeIdeleGroup.norm K L).range := by
  rw [
    _root_.GlobalClassFieldTheory.ClassFieldAxiom.relativeIdeleNorm_range_eq_allPlaceLocalNormCondition]
  constructor
  · rw [_root_.GlobalClassFieldTheory.ClassFieldAxiom.allFinitePlaceLocalNormCondition]
    apply Subgroup.mem_iInf.mpr
    intro v
    change
      IdeleGroup.finiteComponent v
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) ∈
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v
    by_cases hv :
        v ∈ globalArtinFiniteSupport
          (K := K) (L := L) a
    · rw [map_mul, map_inv,
        artinFiniteSupportApproximation_finiteComponent_of_mem
          (K := K) (L := L) a v hv,
        mul_inv_cancel]
      exact Subgroup.one_mem _
    · have hArtin :
          chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (IdeleGroup.finiteComponent v a) =
            1 := by
        by_contra hne
        exact hv
          ((mem_globalArtinFiniteSupport_iff
            (K := K) (L := L) a v).2 hne)
      have hLocalNorm :
          IdeleGroup.finiteComponent v a ∈
            _root_.chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v := by
        rw [← chosenFinitePlaceArtinMonoidHom_ker
          (K := K) (L := L) v]
        exact MonoidHom.mem_ker.mpr hArtin
      simpa only [map_mul, map_inv,
        artinFiniteSupportApproximation_finiteComponent_of_notMem
          (K := K) (L := L) a v hv,
        inv_one, mul_one] using hLocalNorm
  · rw [_root_.GlobalClassFieldTheory.ClassFieldAxiom.allInfinitePlaceLocalNormCondition]
    apply Subgroup.mem_iInf.mpr
    intro v
    change
      IdeleGroup.infiniteComponent v
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) ∈
        (Units.map
          (Algebra.norm v.Completion :
            (v.Completion ⊗[K] L) →* v.Completion)).range
    rw [map_mul, map_inv,
      artinFiniteSupportApproximation_infiniteComponent,
      mul_inv_cancel]
    exact Subgroup.one_mem _

omit [IsAbelianGalois K L] in
/-- The canonical idele-class norm quotient kills every actual
relative-idele norm. -/
@[simp]
theorem globalNormClassFromIdele_relativeIdeleNorm_eq_one
    (z : RelativeIdeleGroup K L) :
    globalNormClassFromIdele K L
        (RelativeIdeleGroup.norm K L z) =
      1 := by
  change
    QuotientGroup.mk'
        (_root_.ideleClassNorm K L).range
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (RelativeIdeleGroup.norm K L z)) =
      1
  apply (QuotientGroup.eq_one_iff _).2
  refine
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z), ?_⟩
  rw [_root_.ideleClassNorm_mk,
    IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv]

/-- The global Artin value of an idele is already determined by its
finite-support Artin approximation. -/
theorem globalArtinMonoidHom_eq_artinFiniteSupportApproximation
    (a : IdeleGroup K) :
    globalArtinMonoidHom (K := K) (L := L) a =
      globalArtinMonoidHom (K := K) (L := L)
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) := by
  obtain ⟨z, hz⟩ :=
    artinFiniteSupportApproximation_remainder_mem_relativeIdeleNorm_range
      (K := K) (L := L) a
  have hquotient :
      globalArtinMonoidHom (K := K) (L := L)
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) =
        1 := by
    rw [← hz]
    exact
      globalArtinMonoidHom_relativeIdeleNorm_eq_one
        (K := K) (L := L) z
  have hmul :
      globalArtinMonoidHom (K := K) (L := L) a *
          (globalArtinMonoidHom (K := K) (L := L)
            (artinFiniteSupportApproximation
              (K := K) (L := L) a))⁻¹ =
        1 := by
    simpa only [map_mul, map_inv] using hquotient
  exact mul_inv_eq_one.mp hmul

/-- The norm class of an idele is already determined by its
finite-support Artin approximation. -/
theorem globalNormClassFromIdele_eq_artinFiniteSupportApproximation
    (a : IdeleGroup K) :
    globalNormClassFromIdele K L a =
      globalNormClassFromIdele K L
        (artinFiniteSupportApproximation
          (K := K) (L := L) a) := by
  obtain ⟨z, hz⟩ :=
    artinFiniteSupportApproximation_remainder_mem_relativeIdeleNorm_range
      (K := K) (L := L) a
  have hquotient :
      globalNormClassFromIdele K L
          (a * (artinFiniteSupportApproximation
            (K := K) (L := L) a)⁻¹) =
        1 := by
    rw [← hz]
    exact
      globalNormClassFromIdele_relativeIdeleNorm_eq_one
        (K := K) (L := L) z
  have hmul :
      globalNormClassFromIdele K L a *
          (globalNormClassFromIdele K L
            (artinFiniteSupportApproximation
              (K := K) (L := L) a))⁻¹ =
        1 := by
    simpa only [map_mul, map_inv] using hquotient
  exact mul_inv_eq_one.mp hmul

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility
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
# Compatibility of the global Artin map with global reciprocity

For a finite abelian extension of number fields, the preliminary global
Artin map is the product of the chosen local Artin maps.  The finite-place
and infinite-place compatibility theorems identify every one-place factor
with the canonical global norm-residue map.

Only finitely many finite local Artin factors of an idele are nontrivial.
The finite-support approximation theorem replaces an arbitrary idele by
the product of those one-place ideles modulo an actual relative-idele norm.
It follows that the preliminary global Artin map is exactly the pullback
of the canonical norm-residue map along `I_K → C_K`.

In particular, the local product is trivial on every principal idele.
The global Artin map therefore descends to the idele class group, where
it is the canonical surjective reciprocity homomorphism and has the
genuine idele-class norm range as its kernel.
-/

open scoped NumberField Classical BigOperators IsMulCommutative
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- Pulling the canonical global norm-residue homomorphism back from
idele classes to ideles gives exactly the product of the chosen local
Artin homomorphisms. -/
theorem
    globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin :
    (globalNormResidueMonoidHom K L).comp
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)) =
      globalArtinMonoidHom (K := K) (L := L) := by
  apply MonoidHom.ext
  intro a
  let a₀ :=
    artinFiniteSupportApproximation
      (K := K) (L := L) a
  have hnormApprox :
      globalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a) =
        globalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a₀) := by
    rw [globalNormResidueMonoidHom_apply,
      globalNormResidueMonoidHom_apply]
    change
      Additive.toMul
          (globalNormResidueEquiv K L
            (Additive.ofMul
              (globalNormClassFromIdele K L a))) =
        Additive.toMul
          (globalNormResidueEquiv K L
            (Additive.ofMul
              (globalNormClassFromIdele K L a₀)))
    exact
      congrArg
        (fun q =>
          Additive.toMul
            (globalNormResidueEquiv K L
              (Additive.ofMul q)))
        (by
          simpa only [a₀] using
            (globalNormClassFromIdele_eq_artinFiniteSupportApproximation
              (K := K) (L := L) a))
  calc
    globalNormResidueMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
        globalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a₀) :=
      hnormApprox
    _ =
        globalArtinMonoidHom
          (K := K) (L := L) a₀ := by
      dsimp only [a₀]
      rw [artinFiniteSupportApproximation]
      simp only [map_mul, map_prod]
      apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro v _
        change
          globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v
                (IdeleGroup.infiniteComponent v a)) =
            globalArtinMonoidHom
              (K := K) (L := L)
              (infinitePlaceIdele v
                (IdeleGroup.infiniteComponent v a))
        rw [globalArtinMonoidHom_infinitePlaceIdele]
        exact
          DFunLike.congr_fun
            (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
              (K := K) (L := L) v)
            (IdeleGroup.infiniteComponent v a)
      · apply Finset.prod_congr rfl
        intro v _
        change
          globalNormResidueMonoidHom K L
              (IdeleGroup.finitePlaceIdeleClass v.1
                (IdeleGroup.finiteComponent v.1 a)) =
            globalArtinMonoidHom
              (K := K) (L := L)
              (finitePlaceIdele v.1
                (IdeleGroup.finiteComponent v.1 a))
        rw [globalArtinMonoidHom_finitePlaceIdele]
        exact
          DFunLike.congr_fun
            (globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
              (K := K) (L := L) v.1)
            (IdeleGroup.finiteComponent v.1 a)
    _ =
        globalArtinMonoidHom
          (K := K) (L := L) a :=
      (globalArtinMonoidHom_eq_artinFiniteSupportApproximation
        (K := K) (L := L) a).symm

/-- The chosen local Artin product is trivial on every principal
idele.  This is the global Artin product formula with the arithmetic
Frobenius normalization used by the local maps. -/
@[simp]
theorem globalArtinMonoidHom_principalIdele
    (x : Kˣ) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.principalIdele K x) =
      1 := by
  rw [← DFunLike.congr_fun
    (globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
      (K := K) (L := L))
    (IdeleGroup.principalIdele K x)]
  change
    globalNormResidueMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x)) =
      1
  have hclass :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x) =
        1 :=
    (QuotientGroup.eq_one_iff
      (IdeleGroup.principalIdele K x)).2
      ⟨x, rfl⟩
  rw [hclass, map_one]

/-- Expanded form of the global product formula: the product of all
chosen infinite local symbols and the finite-support product of all
chosen finite local symbols of a principal idele is one. -/
theorem chosenLocalArtin_product_principalIdele
    (x : Kˣ) :
    (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (IdeleGroup.principalIdele K x))) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v
            (IdeleGroup.principalIdele K x)) =
      1 := by
  rw [← globalArtinMonoidHom_apply]
  exact
    globalArtinMonoidHom_principalIdele
      (K := K) (L := L) x

/-- The genuine idele-class Artin homomorphism obtained by descending
the local-product global Artin map through the principal ideles. -/
noncomputable def globalIdeleClassArtinMonoidHom :
    IdeleClassGroup K →* (L ≃ₐ[K] L) :=
  QuotientGroup.lift
    (IdeleGroup.principalSubgroup K)
    (globalArtinMonoidHom (K := K) (L := L))
    (by
      intro a ha
      change
        globalArtinMonoidHom (K := K) (L := L) a = 1
      rcases ha with ⟨x, rfl⟩
      exact
        globalArtinMonoidHom_principalIdele
          (K := K) (L := L) x)

/-- Evaluation of the descended Artin homomorphism on an idele
representative recovers the chosen-local-factor product. -/
@[simp]
theorem globalIdeleClassArtinMonoidHom_mk
    (a : IdeleGroup K) :
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      globalArtinMonoidHom (K := K) (L := L) a := by
  rw [globalIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

/-- The descended global Artin homomorphism is continuous for the
ordinary quotient topology on the idele class group. -/
theorem globalIdeleClassArtinMonoidHom_continuous :
    Continuous
      (globalIdeleClassArtinMonoidHom
        (K := K) (L := L)) := by
  refine
    (QuotientGroup.isQuotientMap_mk
      (G := IdeleGroup K)
      (N := IdeleGroup.principalSubgroup K)).continuous_iff.2 ?_
  convert
    (globalArtinMonoidHom_continuous
      (K := K) (L := L)) using 1
  funext a
  exact globalIdeleClassArtinMonoidHom_mk
    (K := K) (L := L) a

/-- The descended global Artin map, retaining its ordinary topological
group structure. -/
noncomputable def globalIdeleClassArtinContinuousMonoidHom :
    IdeleClassGroup K →ₜ* (L ≃ₐ[K] L) where
  toMonoidHom :=
    globalIdeleClassArtinMonoidHom
      (K := K) (L := L)
  continuous_toFun :=
    globalIdeleClassArtinMonoidHom_continuous
      (K := K) (L := L)

/-- The descended local-product Artin homomorphism is the canonical
global norm-residue homomorphism. -/
theorem
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom :
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L) =
      globalNormResidueMonoidHom K L := by
  apply MonoidHom.ext
  intro c
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      globalNormResidueMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)
  rw [globalIdeleClassArtinMonoidHom_mk]
  exact
    (DFunLike.congr_fun
      (globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
        (K := K) (L := L)) a).symm

/-- The independently descended continuous local-product Artin map is
the canonical topological global norm-residue map. -/
theorem
    globalIdeleClassArtinContinuousMonoidHom_eq_globalNormResidueContinuousMonoidHom :
    globalIdeleClassArtinContinuousMonoidHom
        (K := K) (L := L) =
      globalNormResidueContinuousMonoidHom K L := by
  apply ContinuousMonoidHom.ext
  intro c
  change
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L) c =
      globalNormResidueMonoidHom K L c
  exact
    DFunLike.congr_fun
      (globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom
        (K := K) (L := L)) c

/-- The descended global Artin homomorphism is surjective. -/
theorem globalIdeleClassArtinMonoidHom_surjective :
    Function.Surjective
      (globalIdeleClassArtinMonoidHom
        (K := K) (L := L)) := by
  rw [
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom]
  exact globalNormResidueMonoidHom_surjective K L

/-- The kernel of the descended global Artin homomorphism is exactly
the genuine idele-class norm range. -/
@[simp]
theorem globalIdeleClassArtinMonoidHom_ker :
    (globalIdeleClassArtinMonoidHom
      (K := K) (L := L)).ker =
      (_root_.ideleClassNorm K L).range := by
  rw [
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom,
    globalNormResidueMonoidHom_ker]

/-- An idele class has trivial global Artin symbol exactly when it is
the norm of an idele class from the extension. -/
@[simp]
theorem globalIdeleClassArtinMonoidHom_eq_one_iff
    (c : IdeleClassGroup K) :
    globalIdeleClassArtinMonoidHom
        (K := K) (L := L) c = 1 ↔
      c ∈ (_root_.ideleClassNorm K L).range := by
  rw [
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom,
    globalNormResidueMonoidHom_eq_one_iff]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ArithmeticNormalization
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
# Arithmetic normalization of global reciprocity

The valuation used by the local class-formation implementation is the
logarithm of the multiplicative absolute value.  Consequently its
distinguished element of value `1` is the inverse of a DVR uniformizer.
The resulting field-facing reciprocity map sends a usual uniformizer to
geometric Frobenius.

The arithmetic global norm-residue symbol uses the opposite
normalization: a DVR uniformizer maps to arithmetic Frobenius and a
ramified cyclotomic unit `u` acts by `u⁻¹`.  For an abelian target the two
normalizations differ by the canonical inversion automorphism.  This file
records that normalization explicitly, including its topology and its
local-global compatibility.  Thus no sign convention is hidden in an
unbundled equality.
-/

open scoped IsMulCommutative NumberField
open NumberField IsDedekindDomain
open IdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

 theorem arithmeticNormIdeleClassIsMulCommutative
    (K : Type) [Field K] [NumberField K] :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] arithmeticNormIdeleClassIsMulCommutative

/-- Inversion as a topological multiplicative automorphism of a
commutative topological group. -/
def commutativeGroupInversionContinuousMulEquiv
    (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    G ≃ₜ* G :=
  { MulEquiv.inv G with
    continuous_toFun := continuous_inv
    continuous_invFun := continuous_inv }

section FiniteGalois

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Reuse the quotient topology chosen by topological global reciprocity. -/
local instance
    arithmeticGlobalNormResidueAbelianization_galoisAbelianizationTopology :
    TopologicalSpace (Group.Abelianization (Gal(L / K))) :=
  topologicalGlobalNormResidueAbelianization_galoisAbelianizationTopology
    K L

/-- The quotient topology above carries the quotient topological-group
structure. -/
local instance
    arithmeticGlobalNormResidueAbelianization_galoisAbelianizationIsTopologicalGroup :
    IsTopologicalGroup (Group.Abelianization (Gal(L / K))) := by
  change
    IsTopologicalGroup
      (Gal(L / K) ⧸ commutator (Gal(L / K)))
  infer_instance

/-- The global norm-residue homomorphism with arithmetic
Frobenius normalization, for an arbitrary finite Galois extension. -/
noncomputable def arithmeticGlobalNormResidueAbelianizationMonoidHom :
    IdeleClassGroup K →*
      Group.Abelianization (Gal(L / K)) :=
  (MulEquiv.inv
      (Group.Abelianization (Gal(L / K)))).toMonoidHom.comp
    (globalNormResidueAbelianizationMonoidHom K L)

/-- Arithmetic normalization evaluates by inverting the geometric
norm-residue symbol. -/
@[simp]
theorem arithmeticGlobalNormResidueAbelianizationMonoidHom_apply
    (c : IdeleClassGroup K) :
    arithmeticGlobalNormResidueAbelianizationMonoidHom K L c =
      (globalNormResidueAbelianizationMonoidHom K L c)⁻¹ := by
  rfl

/-- Arithmetic normalization does not change the genuine norm kernel. -/
@[simp]
theorem arithmeticGlobalNormResidueAbelianizationMonoidHom_ker :
    (arithmeticGlobalNormResidueAbelianizationMonoidHom K L).ker =
      (_root_.ideleClassNorm K L).range := by
  ext c
  simp only [MonoidHom.mem_ker,
    arithmeticGlobalNormResidueAbelianizationMonoidHom_apply,
    inv_eq_one]
  exact globalNormResidueAbelianizationMonoidHom_eq_one_iff K L c

/-- The arithmetic global norm-residue homomorphism is surjective. -/
theorem arithmeticGlobalNormResidueAbelianizationMonoidHom_surjective :
    Function.Surjective
      (arithmeticGlobalNormResidueAbelianizationMonoidHom K L) :=
  (MulEquiv.inv
      (Group.Abelianization (Gal(L / K)))).surjective.comp
    (globalNormResidueAbelianizationMonoidHom_surjective K L)

/-- The arithmetic finite-Galois norm-residue isomorphism, with the
native idèle-class quotient topology and the finite Krull quotient
topology on the Galois abelianization. -/
noncomputable def
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃ₜ*
      Group.Abelianization (Gal(L / K)) :=
  (globalNormResidueAbelianizationContinuousMulEquiv K L).trans
    (commutativeGroupInversionContinuousMulEquiv
      (Group.Abelianization (Gal(L / K))))

/-- The arithmetic abelianized norm-residue equivalence is pointwise the
inverse of the geometric equivalence. -/
@[simp]
theorem
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv_apply
    (q :
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv K L q =
      (globalNormResidueAbelianizationContinuousMulEquiv K L q)⁻¹ := by
  calc
    arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv K L q =
        commutativeGroupInversionContinuousMulEquiv
          (Group.Abelianization (Gal(L / K)))
          (globalNormResidueAbelianizationContinuousMulEquiv K L q) :=
      ContinuousMulEquiv.trans_apply
        (globalNormResidueAbelianizationContinuousMulEquiv K L)
        (commutativeGroupInversionContinuousMulEquiv
          (Group.Abelianization (Gal(L / K)))) q
    _ = (globalNormResidueAbelianizationContinuousMulEquiv K L q)⁻¹ :=
      rfl

/-- The canonical reciprocity isomorphism
`Gal(L/K)ᵃᵇ ≃ₜ* C_K / N_{L/K}(C_L)`, in the direction stated in the
global reciprocity theorem. -/
noncomputable def
    arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv :
    Group.Abelianization (Gal(L / K)) ≃ₜ*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv
    K L).symm

/-- The inverse of arithmetic reciprocity is literally the arithmetic
global norm-residue symbol on every idèle class. -/
@[simp]
theorem
    arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv_symm_mk
    (c : IdeleClassGroup K) :
    (arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv
        K L).symm
      (QuotientGroup.mk'
        (_root_.ideleClassNorm K L).range c) =
      arithmeticGlobalNormResidueAbelianizationMonoidHom K L c := by
  let q :=
    QuotientGroup.mk'
      (_root_.ideleClassNorm K L).range c
  calc
    (arithmeticGlobalReciprocityAbelianizationContinuousMulEquiv
        K L).symm q =
        arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv
          K L q :=
      DFunLike.congr_fun
        (ContinuousMulEquiv.symm_symm
          (arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv
            K L)) q
    _ = (globalNormResidueAbelianizationContinuousMulEquiv K L q)⁻¹ :=
      arithmeticGlobalNormResidueAbelianizationContinuousMulEquiv_apply
        K L q
    _ = (globalNormResidueAbelianizationMonoidHom K L c)⁻¹ := by
      rw [globalNormResidueAbelianizationContinuousMulEquiv_apply,
        globalNormResidueAbelianizationMonoidHom_apply]
    _ = arithmeticGlobalNormResidueAbelianizationMonoidHom K L c :=
      (arithmeticGlobalNormResidueAbelianizationMonoidHom_apply
        K L c).symm

end FiniteGalois

section FiniteAbelian

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The global norm-residue homomorphism in arithmetic Frobenius
normalization for a finite abelian extension. -/
noncomputable def arithmeticGlobalNormResidueMonoidHom :
    IdeleClassGroup K →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (globalNormResidueMonoidHom K L)

/-- Arithmetic normalization evaluates by inverting the geometric global
norm-residue symbol. -/
@[simp]
theorem arithmeticGlobalNormResidueMonoidHom_apply
    (c : IdeleClassGroup K) :
    arithmeticGlobalNormResidueMonoidHom K L c =
      (globalNormResidueMonoidHom K L c)⁻¹ := by
  rfl

/-- Arithmetic normalization leaves the global norm kernel unchanged. -/
@[simp]
theorem arithmeticGlobalNormResidueMonoidHom_ker :
    (arithmeticGlobalNormResidueMonoidHom K L).ker =
      (_root_.ideleClassNorm K L).range := by
  ext c
  simp only [MonoidHom.mem_ker,
    arithmeticGlobalNormResidueMonoidHom_apply, inv_eq_one]
  exact globalNormResidueMonoidHom_eq_one_iff K L c

/-- The arithmetic global norm-residue homomorphism is surjective. -/
theorem arithmeticGlobalNormResidueMonoidHom_surjective :
    Function.Surjective
      (arithmeticGlobalNormResidueMonoidHom K L) :=
  (MulEquiv.inv (Gal(L / K))).surjective.comp
    (globalNormResidueMonoidHom_surjective K L)

/-- The arithmetic global norm-residue map is continuous for the
ordinary idèle-class topology and the finite Krull topology. -/
theorem arithmeticGlobalNormResidueMonoidHom_continuous :
    Continuous (arithmeticGlobalNormResidueMonoidHom K L) := by
  exact continuous_inv.comp
    (globalNormResidueMonoidHom_continuous K L)

/-- Arithmetic global norm-residue as a homeomorphic multiplicative
equivalence of the native norm quotient with the finite Krull Galois
group. -/
noncomputable def arithmeticGlobalNormResidueContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃ₜ*
      Gal(L / K) :=
  (globalNormResidueContinuousMulEquiv K L).trans
    (commutativeGroupInversionContinuousMulEquiv
      (Gal(L / K)))

/-- The arithmetic norm-residue equivalence is pointwise the inverse of the
geometric equivalence. -/
@[simp]
theorem arithmeticGlobalNormResidueContinuousMulEquiv_apply
    (q :
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :
    arithmeticGlobalNormResidueContinuousMulEquiv K L q =
      (globalNormResidueContinuousMulEquiv K L q)⁻¹ := by
  rfl

/-- The canonical arithmetic reciprocity isomorphism in the direction
`Gal(L/K) ≃ₜ* C_K / N_{L/K}(C_L)`. -/
noncomputable def arithmeticGlobalReciprocityContinuousMulEquiv :
    Gal(L / K) ≃ₜ*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (arithmeticGlobalNormResidueContinuousMulEquiv K L).symm

/-- Applying inverse arithmetic reciprocity to a quotient representative
recovers the arithmetic norm-residue symbol. -/
@[simp]
theorem arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk
    (c : IdeleClassGroup K) :
    (arithmeticGlobalReciprocityContinuousMulEquiv K L).symm
      (QuotientGroup.mk'
        (_root_.ideleClassNorm K L).range c) =
      arithmeticGlobalNormResidueMonoidHom K L c := by
  rfl

/-- Arithmetic reciprocity sends the arithmetic norm-residue symbol of an
idèle class to its literal representative in the norm quotient. -/
@[simp]
theorem arithmeticGlobalReciprocityContinuousMulEquiv_globalNormResidue
    (c : IdeleClassGroup K) :
    arithmeticGlobalReciprocityContinuousMulEquiv K L
        (arithmeticGlobalNormResidueMonoidHom K L c) =
      QuotientGroup.mk'
        (_root_.ideleClassNorm K L).range c := by
  let e := arithmeticGlobalReciprocityContinuousMulEquiv K L
  calc
    e (arithmeticGlobalNormResidueMonoidHom K L c) =
        e
          (e.symm
            (QuotientGroup.mk'
              (_root_.ideleClassNorm K L).range c)) :=
      congrArg e
        (arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk
          K L c).symm
    _ = QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range c :=
      e.apply_symm_apply _

/-- The chosen finite-place Artin homomorphism in arithmetic
normalization.  A usual local uniformizer therefore maps to arithmetic
Frobenius. -/
noncomputable def arithmeticChosenFinitePlaceArtinMonoidHom
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (chosenFinitePlaceArtinMonoidHom
      (K := K) (L := L) v)

omit [NumberField L] in
/-- Arithmetic finite-place Artin symbols are inverses of the geometric
chosen local symbols. -/
@[simp]
theorem arithmeticChosenFinitePlaceArtinMonoidHom_apply
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    arithmeticChosenFinitePlaceArtinMonoidHom K L v x =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹ := by
  rfl

/-- Finite-place local-global compatibility in arithmetic
normalization. -/
theorem
    arithmeticGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass
    (v : HeightOneSpectrum (𝓞 K)) :
    (arithmeticGlobalNormResidueMonoidHom K L).comp
        (IdeleGroup.finitePlaceIdeleClass v) =
      arithmeticChosenFinitePlaceArtinMonoidHom K L v := by
  apply MonoidHom.ext
  intro x
  change
    (globalNormResidueMonoidHom K L
      (IdeleGroup.finitePlaceIdeleClass v x))⁻¹ =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹
  simpa only [MonoidHom.comp_apply] using
    congrArg (fun σ : Gal(L / K) => σ⁻¹)
      (DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
          (K := K) (L := L) v) x)

/-- The chosen infinite-place Artin homomorphism in arithmetic
normalization. -/
noncomputable def arithmeticChosenInfinitePlaceArtinMonoidHom
    (v : InfinitePlace K) :
    v.Completionˣ →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v)

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- Arithmetic infinite-place Artin symbols are inverses of the geometric
chosen local symbols. -/
@[simp]
theorem arithmeticChosenInfinitePlaceArtinMonoidHom_apply
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    arithmeticChosenInfinitePlaceArtinMonoidHom K L v x =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹ := by
  rfl

/-- Infinite-place local-global compatibility in arithmetic
normalization. -/
theorem
    arithmeticGlobalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
    (v : InfinitePlace K) :
    (arithmeticGlobalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v) =
      arithmeticChosenInfinitePlaceArtinMonoidHom K L v := by
  apply MonoidHom.ext
  intro x
  change
    (globalNormResidueMonoidHom K L
      (IdeleGroup.infinitePlaceIdeleClass v x))⁻¹ =
      (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x)⁻¹
  simpa only [MonoidHom.comp_apply] using
    congrArg (fun σ : Gal(L / K) => σ⁻¹)
      (DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
          (K := K) (L := L) v) x)

/-- The idèle-level global Artin product in arithmetic normalization. -/
noncomputable def arithmeticGlobalArtinMonoidHom :
    IdeleGroup K →* Gal(L / K) :=
  (MulEquiv.inv (Gal(L / K))).toMonoidHom.comp
    (globalArtinMonoidHom (K := K) (L := L))

omit [FiniteDimensional K L] in
/-- The arithmetic global Artin symbol is the inverse of the geometric global
Artin symbol. -/
@[simp]
theorem arithmeticGlobalArtinMonoidHom_apply
    (a : IdeleGroup K) :
    arithmeticGlobalArtinMonoidHom K L a =
      (globalArtinMonoidHom (K := K) (L := L) a)⁻¹ := by
  rfl

/-- The arithmetic global Artin symbol of a finite one-place idèle is
literally the arithmetic chosen local Artin symbol. -/
@[simp]
theorem arithmeticGlobalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    arithmeticGlobalArtinMonoidHom K L
        (finitePlaceIdele v x) =
      arithmeticChosenFinitePlaceArtinMonoidHom K L v x := by
  rw [arithmeticGlobalArtinMonoidHom_apply,
    globalArtinMonoidHom_finitePlaceIdele,
    arithmeticChosenFinitePlaceArtinMonoidHom_apply]

omit [FiniteDimensional K L] in
/-- The arithmetic global Artin symbol of an infinite one-place idèle
is literally the arithmetic chosen local Artin symbol. -/
@[simp]
theorem arithmeticGlobalArtinMonoidHom_infinitePlaceIdele
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    arithmeticGlobalArtinMonoidHom K L
        (infinitePlaceIdele v x) =
      arithmeticChosenInfinitePlaceArtinMonoidHom K L v x := by
  rw [arithmeticGlobalArtinMonoidHom_apply,
    globalArtinMonoidHom_infinitePlaceIdele,
    arithmeticChosenInfinitePlaceArtinMonoidHom_apply]

/-- Arithmetic global Artin kills every principal idèle. -/
@[simp]
theorem arithmeticGlobalArtinMonoidHom_principalIdele
    (x : Kˣ) :
    arithmeticGlobalArtinMonoidHom K L
        (IdeleGroup.principalIdele K x) =
      1 := by
  rw [arithmeticGlobalArtinMonoidHom_apply,
    globalArtinMonoidHom_principalIdele, inv_one]

/-- Descending the arithmetic local-product Artin map through principal
idèles gives the arithmetic global norm-residue homomorphism literally. -/
theorem
    arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin :
    (arithmeticGlobalNormResidueMonoidHom K L).comp
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)) =
      arithmeticGlobalArtinMonoidHom K L := by
  apply MonoidHom.ext
  intro a
  change
    (globalNormResidueMonoidHom K L
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a))⁻¹ =
      (globalArtinMonoidHom (K := K) (L := L) a)⁻¹
  simpa only [MonoidHom.comp_apply] using
    congrArg (fun σ : Gal(L / K) => σ⁻¹)
      (DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
          (K := K) (L := L)) a)

end FiniteAbelian

end Reciprocity
end GlobalClassFieldTheory

end

end
