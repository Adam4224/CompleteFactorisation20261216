-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0059
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import DZ436.P0004
public import DZ436.P0061
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0064
public import GaloisCohomology.Cyclic.TateComparison
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import DZ436.P0038
public import DZ436.P0063
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.RingTheory.Complex
public import DZ436.P0049
public import DZ436.P0041

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicallyClosed
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace LocalClassFieldTheory

/-!
# Residues of algebraically closed valued fields

The residue field of a valuation ring in an algebraically closed field is
algebraically closed.  This is the missing source needed to apply the
intrinsic finite-field degree map to the residue of an algebraic closure of a
local field.
-/

noncomputable section

universe u

variable {Omega : Type u} [Field Omega] [IsAlgClosed Omega]

/-- The residue field of a valuation subring of an algebraically closed field
is algebraically closed.  A monic irreducible residue polynomial is lifted
monically to the valuation ring.  A root in the ambient algebraically closed
field is integral, hence lies back in the valuation ring and can be reduced. -/
theorem valuationSubring_residueField_isAlgClosed
    (A : ValuationSubring Omega) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro p hpmonic hpirreducible
  have hlifts : p ∈ Polynomial.lifts (IsLocalRing.residue A) := by
    rw [Polynomial.mem_lifts]
    exact (Polynomial.map_surjective
      (IsLocalRing.residue A) IsLocalRing.residue_surjective) p
  obtain ⟨q, hqmap, hqdegree, hqmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlifts hpmonic
  have hqmapSubtypeDegree :
      (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective A.subtype_injective q]
    rw [hqdegree]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hpirreducible)
  obtain ⟨x, hxroot⟩ :=
    IsAlgClosed.exists_root (q.map A.subtype) hqmapSubtypeDegree
  have hxIntegral : IsIntegral A x := by
    refine ⟨q, hqmonic, ?_⟩
    change Polynomial.eval₂ A.subtype x q = 0
    simpa [Polynomial.eval_map] using hxroot
  have hxA : x ∈ A := by
    let hAIntegers : A.valuation.Integers A :=
      { hom_inj := A.subtype_injective
        map_le_one := fun a =>
          (A.valuation_le_one_iff (a : Omega)).mpr a.property
        exists_of_le_one := fun {r} hr =>
          ⟨⟨r, (A.valuation_le_one_iff r).mp hr⟩, rfl⟩ }
    have hxValuation : A.valuation x ≤ 1 :=
      (hAIntegers.isIntegral_iff_v_le_one).mp hxIntegral
    exact (A.valuation_le_one_iff x).mp hxValuation
  let xA : A := ⟨x, hxA⟩
  have hxrootEval₂ : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [← Polynomial.eval_map]
    exact hxroot
  have hxrootA : q.eval xA = 0 := by
    apply A.subtype_injective
    rw [← Polynomial.eval₂_at_apply A.subtype xA]
    simpa [xA] using hxrootEval₂
  refine ⟨IsLocalRing.residue A xA, ?_⟩
  rw [← hqmap]
  simp [Polynomial.eval_map, hxrootA]

/-! ## Residues under a purely inseparable ambient extension -/

section PurelyInseparableComap

variable {F Omega : Type u} [Field F] [Field Omega] [Algebra F Omega]

/-- The inclusion from the pullback of a valuation ring to the ambient
valuation ring. -/
def valuationSubringComapMap (A : ValuationSubring Omega) :
    A.comap (algebraMap F Omega) →+* A where
  toFun x := ⟨algebraMap F Omega x, x.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- Pullback along a field embedding gives a local map of valuation rings. -/
theorem valuationSubringComapMap_isLocalHom (A : ValuationSubring Omega) :
    IsLocalHom (valuationSubringComapMap (F := F) A) := by
  constructor
  intro x hx
  obtain ⟨u, hu⟩ := hx
  have hx0 : (x : F) ≠ 0 := by
    intro hzero
    have hmapZero : valuationSubringComapMap (F := F) A x = 0 := by
      apply Subtype.ext
      simp [valuationSubringComapMap, hzero]
    exact Units.ne_zero u (hu.trans hmapZero)
  let xinv : A.comap (algebraMap F Omega) :=
    ⟨(x : F)⁻¹, by
      change algebraMap F Omega ((x : F)⁻¹) ∈ A
      rw [map_inv₀]
      have hu' : algebraMap F Omega (x : F) = ((u : A) : Omega) := by
        have h := congrArg Subtype.val hu
        exact h.symm
      rw [hu']
      have hinv : (((u : A) : Omega))⁻¹ = (((u⁻¹ : Aˣ) : A) : Omega) := by
        have hprod :
            ((u : A) : Omega) * (((u⁻¹ : Aˣ) : A) : Omega) = 1 := by
          have hprodA : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.val_inv
          exact congrArg A.subtype hprodA
        exact (eq_inv_of_mul_eq_one_right hprod).symm
      rw [hinv]
      exact (u⁻¹ : Aˣ).val.property⟩
  let xu : (A.comap (algebraMap F Omega))ˣ :=
    { val := x
      inv := xinv
      val_inv := by apply Subtype.ext; simp [xinv, hx0]
      inv_val := by apply Subtype.ext; simp [xinv, hx0] }
  exact ⟨xu, rfl⟩

/-- The residue-field embedding induced by pullback of a valuation ring. -/
noncomputable def valuationSubringComapResidueMap
    (A : ValuationSubring Omega) :
    IsLocalRing.ResidueField (A.comap (algebraMap F Omega)) →+*
      IsLocalRing.ResidueField A := by
  letI : IsLocalHom (valuationSubringComapMap (F := F) A) :=
    valuationSubringComapMap_isLocalHom (F := F) A
  exact IsLocalRing.ResidueField.map (valuationSubringComapMap (F := F) A)

/-- States the theorem `valuationSubringComapResidueMap_residue`. -/
@[simp] theorem valuationSubringComapResidueMap_residue
    (A : ValuationSubring Omega)
    (x : A.comap (algebraMap F Omega)) :
    valuationSubringComapResidueMap (F := F) A
        (IsLocalRing.residue (A.comap (algebraMap F Omega)) x) =
      IsLocalRing.residue A (valuationSubringComapMap (F := F) A x) :=
  rfl

/-- A purely inseparable extension remains purely inseparable after passing
to the residue fields of a valuation ring and its pullback.  In positive
characteristic this is the same Frobenius-power argument; in characteristic
zero the ambient purely inseparable extension is already trivial. -/
theorem valuationSubring_comap_residueField_isPurelyInseparable
    [IsPurelyInseparable F Omega] (A : ValuationSubring Omega) :
    letI : Algebra
        (IsLocalRing.ResidueField (A.comap (algebraMap F Omega)))
        (IsLocalRing.ResidueField A) :=
      (valuationSubringComapResidueMap (F := F) A).toAlgebra
    IsPurelyInseparable
      (IsLocalRing.ResidueField (A.comap (algebraMap F Omega)))
      (IsLocalRing.ResidueField A) := by
  let B := A.comap (algebraMap F Omega)
  let barI := valuationSubringComapResidueMap (F := F) A
  let : Algebra (IsLocalRing.ResidueField B)
      (IsLocalRing.ResidueField A) := barI.toAlgebra
  obtain ⟨q, hqF⟩ := ExpChar.exists F
  let : ExpChar F q := hqF
  cases hqF with
  | zero =>
      let : Algebra.IsSeparable F Omega := inferInstance
      rw [isPurelyInseparable_iff_pow_mem
        (IsLocalRing.ResidueField B)
        (ringExpChar (IsLocalRing.ResidueField B))]
      intro y
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨z, hz⟩ :=
        IsPurelyInseparable.surjective_algebraMap_of_isSeparable F Omega
          (a : Omega)
      let zB : B := ⟨z, by
        change algebraMap F Omega z ∈ A
        rw [hz]
        exact a.property⟩
      refine ⟨0, IsLocalRing.residue B zB, ?_⟩
      simp only [pow_zero, pow_one]
      change barI (IsLocalRing.residue B zB) = IsLocalRing.residue A a
      dsimp only [barI, B]
      rw [valuationSubringComapResidueMap_residue]
      apply congrArg (IsLocalRing.residue A)
      apply Subtype.ext
      exact hz
  | prime hq =>
      let : CharP Omega q :=
        charP_of_injective_algebraMap (algebraMap F Omega).injective q
      let : CharP A q := A.subtype.charP A.subtype_injective q
      let : CharP (IsLocalRing.ResidueField A) q :=
        CharP.of_ringHom_of_ne_zero (IsLocalRing.residue A) q hq.ne_zero
      let : CharP (IsLocalRing.ResidueField B) q :=
        barI.charP barI.injective q
      let : ExpChar (IsLocalRing.ResidueField B) q := ExpChar.prime hq
      rw [isPurelyInseparable_iff_pow_mem
        (IsLocalRing.ResidueField B) q]
      intro y
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem F q (a : Omega)
      let zB : B := ⟨z, by
        change algebraMap F Omega z ∈ A
        rw [hz]
        exact pow_mem a.property _⟩
      refine ⟨n, IsLocalRing.residue B zB, ?_⟩
      change barI (IsLocalRing.residue B zB) =
        (IsLocalRing.residue A a) ^ q ^ n
      dsimp only [barI, B]
      rw [valuationSubringComapResidueMap_residue]
      rw [← map_pow]
      apply congrArg (IsLocalRing.residue A)
      apply Subtype.ext
      exact hz

end PurelyInseparableComap

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueDatum
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace LocalClassFieldTheory
open RamificationTheory

open ClassFormation

/-!
# Finite local reciprocity: the residue datum and its finite indices

The arithmetic-Frobenius degree on an algebraic closure of a finite field is
packaged as the initial datum of the abstract class-formation framework.  For every finite residue
subextension, the image of its fixing subgroup is proved to be exactly
`n ℤ̂`; consequently the abstract residue degree is the ordinary field
degree.  This is the finite-coordinate comparison needed in the local-field
specialization.
-/

noncomputable section

variable (k Omega : Type)
  [Field k] [Fintype k] [Field Omega] [Algebra k Omega]
  [Algebra.IsAlgebraic k Omega] [IsAlgClosed Omega]

/-- The abstract class-formation datum supplied by arithmetic Frobenius on the actual
residue algebraic closure. -/
noncomputable def residueDatumIn : DegreeData (Omega ≃ₐ[k] Omega) where
  degree := residueAbsoluteDegreeIn k Omega
  degree_surjective := (residueAbsoluteFrobeniusEquivIn k Omega).symm.surjective

omit [Fintype k] [Algebra.IsAlgebraic k Omega] [IsAlgClosed Omega] in
private theorem mem_fixingSubgroup_iff_restrictNormalHom_eq_one
    (E : FiniteGaloisIntermediateField k Omega)
    (sigma : Omega ≃ₐ[k] Omega) :
    sigma ∈ E.toIntermediateField.fixingSubgroup ↔
      AlgEquiv.restrictNormalHom E sigma = 1 := by
  constructor
  · intro hsigma
    rw [IntermediateField.mem_fixingSubgroup_iff] at hsigma
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change ((AlgEquiv.restrictNormalHom E sigma x : E) : Omega) = (x : Omega)
    rw [AlgEquiv.restrictNormalHom_apply]
    exact hsigma x x.property
  · intro hsigma
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let y : E := ⟨x, hx⟩
    have hy := congrArg (fun tau : E ≃ₐ[k] E => tau y) hsigma
    have hyval := congrArg Subtype.val hy
    rw [AlgEquiv.restrictNormalHom_apply] at hyval
    simpa [y] using hyval

/-- The degree image of the subgroup fixing a finite residue extension of
degree `n` is exactly `n ℤ̂`. -/
theorem residueDatumIn_fieldImage_closedFixingSubgroup
    (E : FiniteGaloisIntermediateField k Omega) :
    (residueDatumIn k Omega).fieldImage
        (closedFixingSubgroup k Omega E) =
      (zHatMulNat (Module.finrank k E)).toAddMonoidHom.range.toSubgroup := by
  ext z
  let : Finite E := Module.finite_of_finite k
  constructor
  · rintro ⟨sigma, rfl⟩
    change (residueAbsoluteDegreeIn k Omega sigma.1).toAdd ∈
      (zHatMulNat (Module.finrank k E)).toAddMonoidHom.range
    rw [zHatMulNat_range_eq_ker_reduction
      (Module.finrank k E) Module.finrank_pos]
    change zHatReduction (Module.finrank k E) Module.finrank_pos
      (residueAbsoluteDegreeIn k Omega sigma.1).toAdd = 0
    have hrestrict : AlgEquiv.restrictNormalHom E sigma.1 = 1 :=
      (mem_fixingSubgroup_iff_restrictNormalHom_eq_one
        k Omega E sigma.1).1 sigma.2
    have hcoordinate :=
      finiteResidueFrobeniusExponentEquiv_symm_restrict_in
        k Omega sigma.1 E
    rw [hrestrict, map_one] at hcoordinate
    exact congrArg Multiplicative.toAdd hcoordinate |>.symm
  · intro hz
    change z.toAdd ∈
      (zHatMulNat (Module.finrank k E)).toAddMonoidHom.range at hz
    rw [zHatMulNat_range_eq_ker_reduction
      (Module.finrank k E) Module.finrank_pos] at hz
    refine ⟨⟨residueAbsoluteFrobenius k Omega z, ?_⟩, ?_⟩
    · apply (mem_fixingSubgroup_iff_restrictNormalHom_eq_one
        k Omega E (residueAbsoluteFrobenius k Omega z)).2
      rw [restrictNormalHom_residueAbsoluteFrobenius]
      change finiteResidueFrobeniusFromZHat k E z = 1
      rw [finiteResidueFrobeniusFromZHat_apply]
      change finiteResidueFrobeniusExponentHom k E
        (Multiplicative.ofAdd
          (zHatReduction (Module.finrank k E) Module.finrank_pos z.toAdd)) = 1
      rw [show zHatReduction (Module.finrank k E) Module.finrank_pos z.toAdd = 0
        from hz]
      simp
    · exact (residueAbsoluteFrobeniusEquivIn k Omega).symm_apply_apply z

/-- Internal finite-coordinate calculation: the degree image of the fixing
subgroup has natural index equal to the ordinary residue-field degree.  Public
residue-degree APIs use `Cardinal` or a finite residue-field bundle. -/
theorem Internal.residueDatumIn_fieldImage_index_closedFixingSubgroup
    (E : FiniteGaloisIntermediateField k Omega) :
    ((residueDatumIn k Omega).fieldImage
        (closedFixingSubgroup k Omega E)).index = Module.finrank k E := by
  rw [residueDatumIn_fieldImage_closedFixingSubgroup k Omega E,
    AddSubgroup.index_toSubgroup]
  exact zHatMulNat_range_index (Module.finrank k E) Module.finrank_pos

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.LocalClassFieldAxiom
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace LocalClassFieldTheory
open CyclicCohomology ClassFormation

open LocalFieldTheory

/-!
# The local multiplicative group satisfies the class-field axiom

For a finite cyclic abstract tower `L / K / k`, the closed subgroups are
replaced by their concrete fixed fields.  The lower fixed field is finite
over the local ground field and the upper fixed field is finite Galois over
it.  The finite-tower form of the local class-field-axiom theorem therefore
applies.  The fixed unit representation and cyclic Tate-complex comparisons
then transport its two cardinality statements back to the abstract
class-field-axiom predicate.
-/

noncomputable section

open CategoryTheory

/-- **The local class-field-axiom theorem, abstract class-field-axiom form.**

For any Galois ambient field over a nonarchimedean local field, its ambient
unit representation satisfies the abstract class-field-axiom predicate.
The predicate ranges only over towers whose lower field is finite over the
distinguished base, in the fixed-separable-closure model. -/
private theorem galoisAmbientUnits_satisfiesClassFieldAxiom
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    SatisfiesClassFieldAxiom (galoisAmbientUnitsRep k Ω) := by
  rintro ⟨K, hKfinite⟩
  rintro ⟨L, hLK, hnormal, hfinite, g, hg⟩
  let := hKfinite
  let := hnormal
  let := hfinite
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  let : Fintype Q := Fintype.ofFinite Q
  let F := abstractFixedField k Ω K
  let E := abstractRelativeFixedField k Ω hLK
  let : FiniteDimensional k F :=
    abstractFixedField_finiteDimensional k Ω K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKfinite hfinite
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois k Ω K L hLK hnormal
  let eQ : Q ≃* Gal(E / F) :=
    abstractExtensionQuotientEquivGaloisGroup k Ω K L hLK hnormal
  let g' : Gal(E / F) := eQ g
  have hg' : ∀ σ : Gal(E / F), σ ∈ Subgroup.zpowers g' :=
    map_cyclicGenerator eQ g hg
  have hUnitsTateCard := finiteTowerUnits_tate_card_of_generator k F E g' hg'

  let : IsCyclic Q := CyclicCohomology.isCyclic_of_generator g hg
  let : CommGroup Q := IsCyclic.commGroup
  let : IsCyclic (Gal(E / F)) :=
    CyclicCohomology.isCyclic_of_generator g' hg'
  let : CommGroup (Gal(E / F)) := IsCyclic.commGroup
  let M := extensionFixedRepresentation
    (galoisAmbientUnitsRep k Ω) K L hLK hnormal
  let U := Rep.ofAlgebraAutOnUnits F E
  let eM : M ≅
      Rep.res eQ.toMonoidHom U :=
    abstractExtensionFixedRepresentationIsoUnitsRes
      k Ω K L hLK hnormal
  let eH0 :
      (Rep.FiniteCyclicGroup.normHomCompSub M g).homology ≅
        (Rep.FiniteCyclicGroup.normHomCompSub U g').homology :=
    (normHomCompSubHomologyIsoOfRepIso eM g) ≪≫
      normHomCompSubHomologyResEquivIso eQ U g
  let eHm1 :
      (Rep.FiniteCyclicGroup.subCompNormHom M g).homology ≅
        (Rep.FiniteCyclicGroup.subCompNormHom U g').homology :=
    (subCompNormHomHomologyIsoOfRepIso eM g) ≪≫
      subCompNormHomHomologyResEquivIso eQ U g
  let eTateH0 :
      tateCohomology M 0 ≅ tateCohomology U 0 :=
    TateCohomology.isoFiniteCyclicZero M g hg ≪≫ eH0 ≪≫
      (TateCohomology.isoFiniteCyclicZero U g' hg').symm
  let eTateHm1 :
      tateCohomology M (-1) ≅ tateCohomology U (-1) :=
    TateCohomology.isoFiniteCyclicNegOne M g hg ≪≫ eHm1 ≪≫
      (TateCohomology.isoFiniteCyclicNegOne U g' hg').symm
  let : Finite (tateCohomology U 0) :=
    hUnitsTateCard.finiteH0
  have hUTateMinusOneZero :
      Limits.IsZero (tateCohomology U (-1)) :=
    hilbert90_unitsTateHminusOne_isZero F E g' hg'
  let : Subsingleton (tateCohomology U (-1)) :=
    ModuleCat.subsingleton_of_isZero hUTateMinusOneZero
  let : Finite (tateCohomology U (-1)) := by infer_instance
  let : Finite (tateCohomology M 0) :=
    Finite.of_equiv (tateCohomology U 0) eTateH0.symm.toLinearEquiv.toEquiv
  let : Finite (tateCohomology M (-1)) :=
    Finite.of_equiv (tateCohomology U (-1)) eTateHm1.symm.toLinearEquiv.toEquiv
  have hH0actual :
      Nat.card (tateCohomology U 0) =
        Module.finrank F E :=
    hUnitsTateCard.cardH0
  have hHm1actual :
      Nat.card (tateCohomology U (-1)) = 1 :=
    hUnitsTateCard.cardHminusOne
  refine
    { finiteTateHZero := by
        change Finite (tateCohomology M 0)
        infer_instance
      finiteTateHMinusOne := by
        change Finite (tateCohomology M (-1))
        infer_instance
      tateHZero_card := ?_
      tateHMinusOne_card := ?_ }
  · change Nat.card
      (tateCohomology M 0) =
        ((DegreeData.FiniteAbstractExtension.ofInclusion L K hLK).degree : ℕ)
    calc
      Nat.card (tateCohomology M 0) =
          Nat.card (tateCohomology U 0) :=
        Nat.card_congr eTateH0.toLinearEquiv.toEquiv
      _ = Module.finrank F E := hH0actual
      _ = ((DegreeData.FiniteAbstractExtension.ofInclusion L K hLK).degree : ℕ) :=
        (finiteAbstractExtension_degree_eq_finrank
          k Ω K L hLK hnormal hKfinite hfinite).symm
  · change Nat.card
      (tateCohomology M (-1)) = 1
    calc
      Nat.card (tateCohomology M (-1)) =
          Nat.card (tateCohomology U (-1)) :=
        Nat.card_congr eTateHm1.toLinearEquiv.toEquiv
      _ = 1 := hHm1actual

/-- The coefficient module A = (kˢᵉᵖ)ˣ satisfies the abstract
class-field axiom.  This is the separable-closure specialization used for local
reciprocity. -/
theorem separableClosureUnits_isClassFormation
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep k (SeparableClosure k)) :=
  galoisAmbientUnits_satisfiesClassFieldAxiom k (SeparableClosure k)

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldRelativeNorm
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Relative norms on actual fixed fields

This file identifies the class-formation relative norm on ambient fixed units
with the ordinary field norm between two concrete fixed fields.  The
intermediate extension need not be normal: relative left cosets are
identified with field embeddings into the common separably closed ambient
field, and both norms are then the same product of conjugates.
-/

noncomputable section

open scoped BigOperators

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
  [IsGalois k Ω] [IsSepClosed Ω]

noncomputable local instance finiteSeparableAlgHomFintypeRelative
    {F E T : Type} [Field F] [Field E] [Field T]
    [Algebra F E] [Algebra F T]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    Fintype (E →ₐ[F] T) :=
  PowerBasis.AlgHom.fintype (Field.powerBasisOfFiniteOfSeparable F E)

/-- A left coset of the abstract fixing subgroup restricts to an embedding
of the upper concrete fixed field into the common ambient field. -/
def abstractFixedFieldCosetToAlgHom
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) →
      (abstractRelativeFixedField k Ω hLK →ₐ[
        abstractFixedField k Ω K] Ω) := fun q =>
  Quotient.liftOn' q
    (fun σ => (abstractSubgroupEquivGaloisGroup k Ω K σ).toAlgHom.comp
      (abstractRelativeFixedField k Ω hLK).val)
    (by
      intro σ τ hστ
      have hmem : σ⁻¹ * τ ∈ extensionSubgroup K L hLK :=
        QuotientGroup.leftRel_apply.mp hστ
      let η : L.toSubgroup := ⟨(σ⁻¹ * τ).1, hmem⟩
      have hτ : τ = σ * Subgroup.inclusion hLK η := by
        apply Subtype.ext
        change τ.1 = σ.1 * η.1
        simp [η]
      apply AlgHom.ext
      intro x
      have hηfix : η.1 (x : Ω) = (x : Ω) :=
        (IntermediateField.mem_fixedField_iff L.toSubgroup
          (x : Ω)).1 x.property η.1 η.2
      change σ.1 (x : Ω) = τ.1 (x : Ω)
      calc
        σ.1 (x : Ω) = σ.1 (η.1 (x : Ω)) :=
          congrArg σ.1 hηfix.symm
        _ = (σ.1 * η.1) (x : Ω) := rfl
        _ = τ.1 (x : Ω) := by
          have hτ' := congrArg Subtype.val hτ
          change τ.1 = σ.1 * η.1 at hτ'
          rw [hτ'])

omit [IsSepClosed Ω] in
/-- States the theorem `abstractFixedFieldCosetToAlgHom_mk`. -/
@[simp]
theorem abstractFixedFieldCosetToAlgHom_mk
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup) (σ : K.toSubgroup) :
    abstractFixedFieldCosetToAlgHom k Ω K L hLK
        (QuotientGroup.mk σ) =
      (abstractSubgroupEquivGaloisGroup k Ω K σ).toAlgHom.comp
        (abstractRelativeFixedField k Ω hLK).val :=
  rfl

 theorem abstractFixedFieldCosetToAlgHom_surjective
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK)] :
    Function.Surjective
      (abstractFixedFieldCosetToAlgHom k Ω K L hLK) := by
  intro f
  let : Algebra.IsSeparable (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) :=
    Algebra.isSeparable_tower_bot_of_isSeparable
      (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) Ω
  let : Algebra.IsSeparable (abstractRelativeFixedField k Ω hLK) Ω :=
    Algebra.isSeparable_tower_top_of_isSeparable
      (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) Ω
  obtain ⟨φ, hφ⟩ :=
    (IsSepClosed.surjective_domRestrict_of_isSeparable
      (K := abstractFixedField k Ω K)
      (L := abstractRelativeFixedField k Ω hLK)
      (M := Ω) (E := Ω)) f
  let σReal : Gal(Ω / abstractFixedField k Ω K) :=
    AlgEquiv.ofBijective φ
      (Normal.toIsAlgebraic.algHom_bijective₂
        φ (AlgHom.id (abstractFixedField k Ω K) Ω)).1
  let σ : K.toSubgroup :=
    (abstractSubgroupEquivGaloisGroup k Ω K).symm σReal
  refine ⟨QuotientGroup.mk σ, ?_⟩
  apply AlgHom.ext
  intro x
  have hx := congrArg
    (fun ψ : abstractRelativeFixedField k Ω hLK →ₐ[
      abstractFixedField k Ω K] Ω => ψ x) hφ
  change σReal (x : Ω) = f x
  change φ (x : Ω) = f x at hx
  exact hx

omit [IsSepClosed Ω] in
 theorem abstractFixedFieldCosetToAlgHom_injective
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    Function.Injective
      (abstractFixedFieldCosetToAlgHom k Ω K L hLK) := by
  intro q r hqr
  rw [← Quotient.out_eq q, ← Quotient.out_eq r] at hqr ⊢
  apply Quotient.sound'
  apply QuotientGroup.leftRel_apply.mpr
  apply (mem_extensionSubgroup_iff K L hLK
    ((Quotient.out q)⁻¹ * Quotient.out r)).2
  have hfix : (Quotient.out q).1⁻¹ * (Quotient.out r).1 ∈
      (abstractFixedField k Ω L).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let y : abstractRelativeFixedField k Ω hLK := ⟨x, hx⟩
    have hy := congrArg
      (fun ψ : abstractRelativeFixedField k Ω hLK →ₐ[
        abstractFixedField k Ω K] Ω => ψ y) hqr
    change (Quotient.out q).1 (y : Ω) =
      (Quotient.out r).1 (y : Ω) at hy
    change (Quotient.out q).1⁻¹ ((Quotient.out r).1 x) = x
    rw [← hy]
    simp [y]
  rw [InfiniteGalois.fixingSubgroup_fixedField L] at hfix
  change (Quotient.out q).1⁻¹ * (Quotient.out r).1 ∈ L.toSubgroup
  exact hfix

/-- Abstract relative left cosets are precisely the embeddings of the upper
concrete fixed field into the ambient separably closed field. -/
def abstractFixedFieldCosetEquivAlgHom
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK)] :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃
      (abstractRelativeFixedField k Ω hLK →ₐ[
        abstractFixedField k Ω K] Ω) :=
  Equiv.ofBijective (abstractFixedFieldCosetToAlgHom k Ω K L hLK)
    ⟨abstractFixedFieldCosetToAlgHom_injective k Ω K L hLK,
      abstractFixedFieldCosetToAlgHom_surjective k Ω K L hLK⟩

omit [IsSepClosed Ω] in
/-- States the theorem `relativeCosetAction_abstractFixedFieldUnit_val`. -/
theorem relativeCosetAction_abstractFixedFieldUnit_val
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (x : (abstractRelativeFixedField k Ω hLK)ˣ)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    ((Additive.toMul
      (relativeCosetAction (galoisAmbientUnitsRep k Ω)
        K L hLK
        (abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K L hLK (Additive.ofMul x)) q) : Ωˣ) : Ω) =
      abstractFixedFieldCosetToAlgHom k Ω K L hLK q
        (x : abstractRelativeFixedField k Ω hLK) := by
  refine Quotient.inductionOn' q ?_
  intro σ
  rfl

/-- The class-formation relative norm on fixed coefficients is the ordinary
field norm between the two concrete fixed fields, without a normality
assumption on the intermediate extension. -/
theorem relativeNorm_abstractFixedFieldUnit_eq_normUnits
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField Gal(Ω / k)).toSubgroup ⧸
        extensionSubgroup (baseField Gal(Ω / k)) K
          (le_baseField K))]
    (x : (abstractRelativeFixedField k Ω hLK)ˣ) :
    relativeNorm (galoisAmbientUnitsRep k Ω) K L hLK
        (abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K L hLK (Additive.ofMul x)) =
      abstractFixedFieldUnitsEquivGaloisFixed k Ω K
        (Additive.ofMul
          (normUnits (abstractFixedField k Ω K)
            (abstractRelativeFixedField k Ω hLK) x)) := by
  let : FiniteDimensional (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKabsolute hfinite
  let : Algebra.IsSeparable (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) :=
    Algebra.isSeparable_tower_bot_of_isSeparable
      (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) Ω
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  let := Fintype.ofFinite Q
  change
    ((Additive.toMul
      (relativeNormValue (galoisAmbientUnitsRep k Ω)
        K L hLK
        (abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K L hLK (Additive.ofMul x))) : Ωˣ) : Ω) = _
  rw [relativeNormValue]
  change
    (↑(Additive.toMul (∑ q : Q,
      relativeCosetAction (galoisAmbientUnitsRep k Ω)
        K L hLK
        (abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K L hLK (Additive.ofMul x)) q) : Ωˣ) : Ω) = _

  change (Units.coeHom Ω) (∏ q : Q,
    Additive.toMul
      (relativeCosetAction (galoisAmbientUnitsRep k Ω)
        K L hLK
        (abstractRelativeFixedFieldUnitsEquivGaloisFixed
          k Ω K L hLK (Additive.ofMul x)) q)) = _
  rw [map_prod]
  change
    (∏ q : Q,
      ((Additive.toMul
        (relativeCosetAction (galoisAmbientUnitsRep k Ω)
          K L hLK
          (abstractRelativeFixedFieldUnitsEquivGaloisFixed
            k Ω K L hLK (Additive.ofMul x)) q) : Ωˣ) : Ω)) = _
  calc
    _ = ∏ σ : abstractRelativeFixedField k Ω hLK →ₐ[
        abstractFixedField k Ω K] Ω,
        σ (x : abstractRelativeFixedField k Ω hLK) := by
      exact Fintype.prod_equiv
        (abstractFixedFieldCosetEquivAlgHom k Ω K L hLK)
        (fun q : Q =>
          ((Additive.toMul
            (relativeCosetAction (galoisAmbientUnitsRep k Ω)
              K L hLK
              (abstractRelativeFixedFieldUnitsEquivGaloisFixed
                k Ω K L hLK (Additive.ofMul x)) q) : Ωˣ) : Ω))
        (fun σ : abstractRelativeFixedField k Ω hLK →ₐ[
          abstractFixedField k Ω K] Ω =>
            σ (x : abstractRelativeFixedField k Ω hLK))
        (relativeCosetAction_abstractFixedFieldUnit_val
          k Ω K L hLK x)
    _ = algebraMap (abstractFixedField k Ω K) Ω
        (Algebra.norm (abstractFixedField k Ω K)
          (x : abstractRelativeFixedField k Ω hLK)) :=
      (algebraMap_norm_eq_prod_embeddings_of_isSepClosed
        (abstractFixedField k Ω K) Ω
        (abstractRelativeFixedField k Ω hLK)
        (x : abstractRelativeFixedField k Ω hLK)).symm

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ArchimedeanNormQuotient
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The real/complex norm quotient

At a ramified infinite place the local extension is `ℂ/ℝ`.  Its norm
subgroup consists exactly of the positive real units, so the sign map
identifies the norm quotient with `ℤˣ`, a group of order two.
-/

open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

noncomputable section

namespace LocalClassFieldTheory

universe u v w z

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open NumberField
open scoped Classical NumberField.LiesOver

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- An infinite place above another one, written in the absolute-value
extension format used by the algebraic-localization API. -/
def infinitePlaceAbsoluteValueExtension
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    AbsoluteValueExtension v.1 L :=
  ⟨w.1, fun x =>
    congrArg
      (fun q : InfinitePlace K => q.1 x) hw⟩

/-- The underlying absolute-value completion of a real infinite place
is the real numbers. -/
def absoluteCompletionRingEquivReal
    (v : InfinitePlace K) (hv : v.IsReal) :
    v.1.Completion ≃+* ℝ :=
  (InfinitePlace.Completion.equiv v).symm.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

/-- The underlying absolute-value completion of a complex infinite
place is the complex numbers. -/
def absoluteCompletionRingEquivComplex
    (v : InfinitePlace K) (hv : v.IsComplex) :
    v.1.Completion ≃+* ℂ :=
  (InfinitePlace.Completion.equiv v).symm.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

omit [NumberField K] [NumberField L] [FiniteDimensional K L]
    [IsGalois K L] in
/-- For an infinite place, the absolute-value decomposition
group is the ordinary Galois stabilizer of that place. -/
theorem absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer
    (w : InfinitePlace L) :
    absoluteValueDecompositionGroup K w.1 =
      MulAction.stabilizer (L ≃ₐ[K] L) w := by
  ext σ
  constructor
  · intro hσ
    have hσi :
        σ⁻¹ ∈ absoluteValueDecompositionGroup K w.1 :=
      (absoluteValueDecompositionGroup K w.1).inv_mem hσ
    rw [mem_absoluteValueDecompositionGroup_iff_equivalent,
      LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv] at hσi
    rw [MulAction.mem_stabilizer_iff]
    apply
      (InfinitePlace.eq_iff_isEquiv
        (w := σ • w) (v := w)).2
    exact hσi
  · intro hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    have hσi :
        σ⁻¹ ∈ absoluteValueDecompositionGroup K w.1 := by
      rw [mem_absoluteValueDecompositionGroup_iff_equivalent,
        LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv]
      exact
        (InfinitePlace.eq_iff_isEquiv
          (w := σ • w) (v := w)).1 hσ
    simpa using
      (absoluteValueDecompositionGroup K w.1).inv_mem hσi

/-- Field norms commute with compatible changes of both the base and
extension fields. -/
theorem normUnits_map_ringEquiv
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L))
    (x : Lˣ) :
    Units.mapEquiv eK.toMulEquiv (normUnits K L x) =
      normUnits K' L'
        (Units.mapEquiv eL.toMulEquiv x) := by
  apply Units.ext
  change
    eK (Algebra.norm K (x : L)) =
      Algebra.norm K' (eL (x : L))
  rw [Algebra.norm_eq_of_equiv_equiv eK eL he]
  exact eK.apply_symm_apply _

/-- Compatibility of a square of ring equivalences is symmetric. -/
theorem ringEquiv_compat_symm
    {K : Type u} {L : Type v} {K' : Type w} {L' : Type z}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    RingHom.comp (algebraMap K L) eK.symm =
      RingHom.comp eL.symm (algebraMap K' L') := by
  ext x
  apply eL.injective
  have hx := DFunLike.congr_fun he (eK.symm x)
  simpa using hx.symm

/-- A compatible pair of field equivalences induces a map of norm
quotients. -/
def normQuotientMapOfRingEquiv
    {K L K' L' : Type}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    NormQuotient K L →* NormQuotient K' L' :=
  normQuotientLift
    ((normClass K' L').comp
      (Units.mapEquiv eK.toMulEquiv).toMonoidHom)
    (by
      rintro x ⟨y, rfl⟩
      rw [MonoidHom.mem_ker]
      change
        normClass K' L'
          (Units.mapEquiv eK.toMulEquiv
            (normUnits K L y)) = 1
      rw [normUnits_map_ringEquiv eK eL he]
      exact mk_normUnits_eq_one K' L'
        (Units.mapEquiv eL.toMulEquiv y))

/-- Transporting a norm class through compatible field equivalences agrees
with transporting its representative unit. -/
@[simp]
theorem normQuotientMapOfRingEquiv_normClass
    {K L K' L' : Type}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L))
    (x : Kˣ) :
    normQuotientMapOfRingEquiv eK eL he
        (normClass K L x) =
      normClass K' L'
        (Units.mapEquiv eK.toMulEquiv x) :=
  normQuotientLift_normClass _ _ x

/-- Norm quotients are invariant under compatible equivalences of the
base and extension fields. -/
def normQuotientEquivOfRingEquiv
    {K L K' L' : Type}
    [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he :
      RingHom.comp (algebraMap K' L') eK =
        RingHom.comp eL (algebraMap K L)) :
    NormQuotient K L ≃* NormQuotient K' L' where
  toFun := normQuotientMapOfRingEquiv eK eL he
  invFun :=
    normQuotientMapOfRingEquiv eK.symm eL.symm
      (ringEquiv_compat_symm eK eL he)
  left_inv q := by
    refine NormQuotient.inductionOn
      (motive := fun q =>
        normQuotientMapOfRingEquiv eK.symm eL.symm
            (ringEquiv_compat_symm eK eL he)
            (normQuotientMapOfRingEquiv eK eL he q) =
          q)
      q ?_
    intro x
    rw [normQuotientMapOfRingEquiv_normClass,
      normQuotientMapOfRingEquiv_normClass]
    congr 1
    exact (Units.mapEquiv eK.toMulEquiv).symm_apply_apply x
  right_inv q := by
    refine NormQuotient.inductionOn
      (motive := fun q =>
        normQuotientMapOfRingEquiv eK eL he
            (normQuotientMapOfRingEquiv eK.symm eL.symm
              (ringEquiv_compat_symm eK eL he) q) =
          q)
      q ?_
    intro x
    rw [normQuotientMapOfRingEquiv_normClass,
      normQuotientMapOfRingEquiv_normClass]
    congr 1
    exact (Units.mapEquiv eK.toMulEquiv).apply_symm_apply x
  map_mul' := fun x y =>
    map_mul (normQuotientMapOfRingEquiv eK eL he) x y

/-- A one-element acting group has trivial degree-zero Herbrand
cohomology. -/
theorem herbrandH0_card_eq_one_of_group_card_eq_one
    {G A : Type*}
    [Group G] [Fintype G]
    [CommGroup A] [MulDistribMulAction G A]
    (hG : Nat.card G = 1) :
    Nat.card (HerbrandH0 G A) = 1 := by
  let : Subsingleton G :=
    (Nat.card_eq_one_iff_unique.mp hG).1
  let : Subsingleton (HerbrandH0 G A) :=
    herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
      (G := G) (A := A) (by
        intro a ha
        refine ⟨a, ?_⟩
        rw [tateNormHom_apply]
        unfold tateNorm
        classical
        have huniv : (Finset.univ : Finset G) = {1} := by
          ext g
          simp [Subsingleton.elim g 1]
        rw [huniv]
        simp)
  exact Nat.card_unique

/-- At a complex place above a real place, the completion norm quotient
is the concrete quotient for `ℂ/ℝ`. -/
def infiniteCompletionNormQuotientEquivRealComplex
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hwc : w.IsComplex) :
    letI : w.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
    NormQuotient v.Completion w.Completion ≃*
      NormQuotient ℝ ℂ := by
  letI : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  letI :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding w)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      w hv
  exact
    normQuotientEquivOfRingEquiv
      (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
      (by ext; simp)

/-- The algebraic localization used in the local cohomology block is
canonically the whole absolute-value completion, also at an infinite
place. -/
def localizedCompletionNormQuotientEquivAbsoluteCompletions
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI : Algebra v.1.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 w.1
        (infinitePlaceAbsoluteValueExtension v w hw).2
    NormQuotient v.1.Completion
        (LocalizedCompletion v.1 u) ≃*
      NormQuotient v.1.Completion w.1.Completion := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  letI hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  letI : SMul K u.1.Completion := hL.toSMul
  letI : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  letI : Algebra v.1.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 w.1
      (infinitePlaceAbsoluteValueExtension v w hw).2
  let eLAlg :
      LocalizedCompletion v.1 u ≃ₐ[v.1.Completion]
        w.1.Completion :=
    localizedCompletionEquivCompletion
      v.1 v.isNontrivial u
  let eL : LocalizedCompletion v.1 u ≃+* w.1.Completion :=
    eLAlg.toRingEquiv
  exact
    normQuotientEquivOfRingEquiv
      (RingEquiv.refl v.1.Completion) eL
      (by
        ext x
        exact eLAlg.commutes x)

/-- Written using the underlying absolute-value completions, the norm
quotient at a complex place above a real place is again the concrete
quotient for `ℂ/ℝ`. -/
def absoluteCompletionNormQuotientEquivRealComplex
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hv : v.IsReal) (hwc : w.IsComplex) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI : Algebra v.1.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 w.1
        (infinitePlaceAbsoluteValueExtension v w hw).2
    NormQuotient v.1.Completion w.1.Completion ≃*
      NormQuotient ℝ ℂ := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  letI hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  letI : SMul K u.1.Completion := hL.toSMul
  letI : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  letI : Algebra v.1.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 w.1
      (infinitePlaceAbsoluteValueExtension v w hw).2
  letI : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  have hEmbedding :
      w.embedding.comp (algebraMap K L) =
        v.embedding :=
    (InfinitePlace.LiesOver.embedding_liesOver_of_isReal
      w hv).over
  have hCompletionEmbedding (x : v.1.Completion) :
      InfinitePlace.Completion.extensionEmbedding w
        (AbsoluteValue.completionMap v.1 w.1 u.2 x) =
      InfinitePlace.Completion.extensionEmbedding v x := by
    refine AbsoluteValue.Completion.induction_on x ?_ ?_
    · exact isClosed_eq
        ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
          (AbsoluteValue.completionMap_isometry v.1 w.1 u.2).continuous)
        (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous
    · intro y
      have hy : (y : v.1.Completion) = algebraMap K v.1.Completion (WithAbs.equiv v.1 y) := by
        rw [← AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.toCompletion_apply,
          RingEquiv.symm_apply_apply]
      have hmap : AbsoluteValue.completionMap v.1 w.1 u.2 (y : v.1.Completion) =
          AbsoluteValue.toCompletion w.1 (algebraMap K L (WithAbs.equiv v.1 y)) :=
        (congrArg (AbsoluteValue.completionMap v.1 w.1 u.2) hy).trans
          (AbsoluteValue.completionMap_coe v.1 w.1 u.2 (WithAbs.equiv v.1 y))
      calc
        _ = w.embedding (algebraMap K L (WithAbs.equiv v.1 y)) := by
          rw [hmap, AbsoluteValue.toCompletion_apply,
            InfinitePlace.Completion.extensionEmbedding_coe, RingEquiv.apply_symm_apply]
        _ = v.embedding (WithAbs.equiv v.1 y) :=
          DFunLike.congr_fun hEmbedding (WithAbs.equiv v.1 y)
        _ = _ := (InfinitePlace.Completion.extensionEmbedding_coe v y).symm
  exact
    normQuotientEquivOfRingEquiv
      (absoluteCompletionRingEquivReal v hv)
      (absoluteCompletionRingEquivComplex w hwc)
      (by
        ext x
        exact
          (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv
            ((InfinitePlace.Completion.equiv v).symm x)).trans
            (hCompletionEmbedding x).symm)

/-- The sign of a nonzero real number, regarded as an integral unit. -/
def realUnitsSign : ℝˣ →* ℤˣ :=
  Units.map
    ((SignType.castHom (α := ℤ)).comp
      (signHom (α := ℝ)))

/-- Coercing `realUnitsSign x` to an integer recovers the usual sign of
the underlying nonzero real number. -/
@[simp]
theorem realUnitsSign_coe (x : ℝˣ) :
    ((realUnitsSign x : ℤˣ) : ℤ) =
      (SignType.sign (x : ℝ) : ℤ) :=
  rfl

/-- Both integral signs occur. -/
theorem realUnitsSign_surjective :
    Function.Surjective realUnitsSign := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, by simp [realUnitsSign]⟩
  · exact ⟨-1, by
      apply Units.ext
      simp [realUnitsSign]⟩

/-- A nonzero real unit has trivial sign precisely when it is positive. -/
@[simp]
theorem mem_realUnitsSign_ker_iff (x : ℝˣ) :
    x ∈ realUnitsSign.ker ↔ 0 < (x : ℝ) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have hxv := congrArg Units.val hx
    have hs : SignType.sign (x : ℝ) = 1 := by
      cases hsign : SignType.sign (x : ℝ) <;>
        simp [realUnitsSign_coe, hsign] at hxv ⊢
    exact sign_eq_one_iff.mp hs
  · intro hx
    apply Units.ext
    simp [realUnitsSign, sign_pos hx]

/-- The sign homomorphism is continuous for the native topology on
real units and the discrete topology on `ℤˣ`. -/
@[fun_prop]
theorem realUnitsSign_continuous :
    Continuous realUnitsSign := by
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def, map_one]
  intro V hV
  have hposOpen :
      IsOpen {x : ℝˣ | 0 < (x : ℝ)} :=
    isOpen_Ioi.preimage Units.continuous_val
  have hposOne :
      (1 : ℝˣ) ∈ {x : ℝˣ | 0 < (x : ℝ)} := by
    norm_num
  apply Filter.mem_of_superset (hposOpen.mem_nhds hposOne)
  intro x hx
  have hsign : realUnitsSign x = 1 :=
    MonoidHom.mem_ker.mp
      ((mem_realUnitsSign_ker_iff x).2 hx)
  change realUnitsSign x ∈ V
  rw [hsign]
  exact mem_of_mem_nhds hV

/-- The norms from `ℂˣ` are precisely the positive real units. -/
theorem realUnitsSign_ker_eq_complexNormSubgroup :
    realUnitsSign.ker = localNormSubgroup ℝ ℂ := by
  ext x
  rw [mem_realUnitsSign_ker_iff]
  change 0 < (x : ℝ) ↔
    ∃ u : ℂˣ, normUnits ℝ ℂ u = x
  constructor
  · intro hx
    let z : ℂ :=
      (Real.sqrt (x : ℝ) : ℝ)
    have hz : z ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.2 hx))
    let u : ℂˣ := Units.mk0 z hz
    refine ⟨u, ?_⟩
    apply Units.ext
    change Algebra.norm ℝ (u : ℂ) = (x : ℝ)
    rw [Algebra.norm_complex_apply]
    simpa [u, z, Complex.normSq_ofReal] using
      Real.mul_self_sqrt hx.le
  · rintro ⟨u, rfl⟩
    change 0 < Algebra.norm ℝ (u : ℂ)
    rw [Algebra.norm_complex_apply, Complex.normSq_pos]
    exact Units.ne_zero u

/-- The norm quotient for `ℂ/ℝ` is the two-element sign group. -/
def realComplexNormQuotientEquivSign :
    NormQuotient ℝ ℂ ≃* ℤˣ :=
  normQuotientEquivOfSurjective
    realUnitsSign
    realUnitsSign_surjective
    realUnitsSign_ker_eq_complexNormSubgroup

/-- The real/complex norm quotient is finite via its equivalence with
the integral sign group. -/
noncomputable instance realComplexNormQuotientFinite :
    Finite (NormQuotient ℝ ℂ) :=
  Finite.of_equiv ℤˣ
    realComplexNormQuotientEquivSign.symm.toEquiv

/-- The real/complex local norm quotient has order two. -/
theorem realComplexNormQuotient_card_eq_two :
    Nat.card (NormQuotient ℝ ℂ) = 2 := by
  rw [Nat.card_congr realComplexNormQuotientEquivSign.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

omit [NumberField L] in
omit [NumberField L] in
/-- The degree-zero local Herbrand group at an infinite place has
cardinality equal to the archimedean local degree: one at an
unramified place and two at a ramified real-to-complex place. -/
theorem infinitePlaceLocalHerbrandH0_card_eq_localDegree
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI := localizedCompletionGlobalAlgebra v.1 u
    letI := localizedCompletionIsScalarTower v.1 u
    letI : FiniteDimensional v.1.Completion
        (LocalizedCompletion v.1 u) :=
      localizedCompletionModuleFinite v.1 v.isNontrivial u
    letI : IsGalois v.1.Completion
        (LocalizedCompletion v.1 u) :=
      HilbertRamification.algebraicLocalization_isGalois v.1 u
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Nat.card
        (HerbrandH0
          (absoluteValueDecompositionGroup K w.1)
          (LocalizedCompletion v.1 u)ˣ) =
      if w.IsUnramified K then 1 else 2 := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  by_cases hUnramified : w.IsUnramified K
  · rw [ite_eq_left hUnramified]
    apply herbrandH0_card_eq_one_of_group_card_eq_one
    rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
      InfinitePlace.card_stabilizer, ite_eq_left hUnramified]
  · rw [ite_eq_right hUnramified]
    have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eH0 :=
      localHerbrandH0EquivNormQuotient
        v.1 v.isNontrivial u
    let eCompletion :=
      localizedCompletionNormQuotientEquivAbsoluteCompletions
        v w hw
    let eRealComplex :=
      absoluteCompletionNormQuotientEquivRealComplex
        v w hw hvReal hwComplex
    calc
      Nat.card
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ) =
          Nat.card (NormQuotient ℝ ℂ) :=
        Nat.card_congr
          (eH0.trans
            (eCompletion.trans eRealComplex)).toEquiv
      _ = 2 := realComplexNormQuotient_card_eq_two

omit [NumberField L] in
/-- Complete archimedean local class-field axiom, in the exact form
used in the relative-idele Herbrand quotient: Hilbert 90 gives
`#H⁻¹ = 1`, while the norm quotient gives the local degree in `H⁰`. -/
theorem infinitePlaceLocalClassAxiom_cards
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI hL :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) u.1
    letI : SMul K u.1.Completion := hL.toSMul
    letI : Algebra v.1.Completion u.1.Completion :=
      AbsoluteValue.completionAlgebra v.1 u.1 u.2
    letI := localizedCompletionGlobalAlgebra v.1 u
    letI := localizedCompletionIsScalarTower v.1 u
    letI : FiniteDimensional v.1.Completion
        (LocalizedCompletion v.1 u) :=
      localizedCompletionModuleFinite v.1 v.isNontrivial u
    letI : IsGalois v.1.Completion
        (LocalizedCompletion v.1 u) :=
      HilbertRamification.algebraicLocalization_isGalois v.1 u
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Nat.card
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K w.1)
          (LocalizedCompletion v.1 u)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K w.1)
            σ hgen)) = 1 ∧
      Nat.card
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ) =
        if w.IsUnramified K then 1 else 2 := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  exact
    ⟨localHerbrandHMinusOne_card_eq_one_of_absoluteValue
        v.1 v.isNontrivial u σ hgen,
      infinitePlaceLocalHerbrandH0_card_eq_localDegree
        v w hw⟩

omit [NumberField L] in
/-- Finiteness of the archimedean degree-zero local Herbrand group,
deduced from its explicit nonzero cardinality. -/
theorem infinitePlaceLocalHerbrandH0Finite
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ) := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  change
    Finite
      (HerbrandH0
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ)
  by_cases hUnramified : w.IsUnramified K
  · have hGroup :
        Nat.card (absoluteValueDecompositionGroup K w.1) = 1 := by
      rw [absoluteValueDecompositionGroup_eq_infinitePlaceStabilizer w,
        InfinitePlace.card_stabilizer, ite_eq_left hUnramified]
    let : Subsingleton (absoluteValueDecompositionGroup K w.1) :=
      (Nat.card_eq_one_iff_unique.mp hGroup).1
    let :
        Subsingleton
          (HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ) :=
      herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup
        (G := absoluteValueDecompositionGroup K w.1)
        (A := (LocalizedCompletion v.1 u)ˣ) (by
          intro a ha
          refine ⟨a, ?_⟩
          rw [tateNormHom_apply]
          unfold tateNorm
          classical
          have huniv :
              (Finset.univ :
                Finset (absoluteValueDecompositionGroup K w.1)) =
                {1} := by
            ext g
            simp [Subsingleton.elim g 1]
          rw [huniv]
          simp)
    exact
      Finite.of_injective
        (fun _ :
          HerbrandH0
            (absoluteValueDecompositionGroup K w.1)
            (LocalizedCompletion v.1 u)ˣ => false)
        (fun x y _ => Subsingleton.elim x y)
  · have hRamified : w.IsRamified K := hUnramified
    have hvReal : v.IsReal := by
      rw [← hw]
      exact hRamified.isReal
    have hwComplex : w.IsComplex :=
      hRamified.isComplex
    let eH0 :=
      localHerbrandH0EquivNormQuotient
        v.1 v.isNontrivial u
    let eCompletion :=
      localizedCompletionNormQuotientEquivAbsoluteCompletions
        v w hw
    let eRealComplex :=
      absoluteCompletionNormQuotientEquivRealComplex
        v w hw hvReal hwComplex
    exact
      Finite.of_equiv
        (NormQuotient ℝ ℂ)
        (eH0.trans
          (eCompletion.trans eRealComplex)).symm.toEquiv

omit [NumberField K] [NumberField L] in
/-- Finiteness of the archimedean degree-minus-one local Herbrand
group. -/
theorem infinitePlaceLocalHerbrandHMinusOneFinite
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let u :=
      infinitePlaceAbsoluteValueExtension v w hw
    letI : Fintype (absoluteValueDecompositionGroup K w.1) :=
      Fintype.ofFinite _
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ :=
      decompositionGroupLocalUnitsAction
        v.1 v.isNontrivial u
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.1)
          σ hgen)) := by
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion := hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let := localizedCompletionGlobalAlgebra v.1 u
  let := localizedCompletionIsScalarTower v.1 u
  let : FiniteDimensional v.1.Completion
      (LocalizedCompletion v.1 u) :=
    localizedCompletionModuleFinite v.1 v.isNontrivial u
  let : IsGalois v.1.Completion
      (LocalizedCompletion v.1 u) :=
    HilbertRamification.algebraicLocalization_isGalois v.1 u
  let : Fintype (absoluteValueDecompositionGroup K w.1) :=
    Fintype.ofFinite _
  let : MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (LocalizedCompletion v.1 u)ˣ :=
    decompositionGroupLocalUnitsAction
      v.1 v.isNontrivial u
  change
    Finite
      (HerbrandHMinusOne
        (absoluteValueDecompositionGroup K w.1)
        (LocalizedCompletion v.1 u)ˣ
        (subgroupGeneratorOfGenerator
          (absoluteValueDecompositionGroup K w.1)
          σ hgen))
  let :
      Subsingleton
        (HerbrandHMinusOne
          (absoluteValueDecompositionGroup K w.1)
          (LocalizedCompletion v.1 u)ˣ
          (subgroupGeneratorOfGenerator
            (absoluteValueDecompositionGroup K w.1)
            σ hgen)) :=
    localHerbrandHMinusOne_subsingleton
      v.1 v.isNontrivial u σ hgen
  exact
    Finite.of_injective
      (fun _ => false)
      (fun x y _ => Subsingleton.elim x y)

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.Cardinality.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Localized-completion Herbrand cardinalities

Public facade for the degree-zero, degree-minus-one, triviality, and Herbrand
quotient leaves.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalizedCompletionCohomology.All
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The local class-field axiom for decomposition-group blocks

Public facade for the change-of-group, localized algebra, Galois generator,
low-degree Herbrand equivalence, finiteness, and cardinality leaves.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.LocalBlocks.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Local class-formation blocks

Aggregate for the local block families, their induced and tensor
constructions, and the resulting class-field axiom.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.All
section


























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/























set_option autoImplicit false

/-!
# The local class formation

Public aggregate for the normal-basis, unit-filtration, valuation, and
cohomology calculations establishing the local class-field axiom.
-/

end
