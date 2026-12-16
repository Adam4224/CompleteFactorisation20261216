-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0208
public import DZ436.P0093
public import DZ436.P0101
public import DZ436.P0129
public import DZ436.P0207
public import DZ436.P0177
public import DZ436.P0200
public import DZ436.P0192
public import DZ436.P0186
public import DZ436.P0181
public import DZ436.P0171
public import DZ436.P0119
public import DZ436.P0122
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Frobenius
public import DZ436.P0072
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import DZ436.P0206
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeFractionalIdeal
public import DZ436.P0199
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import DZ436.P0195
public import DZ436.P0080
public import DZ436.P0073
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
public import DZ436.P0205
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.NarrowRayClassModulus
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsUnramifiedOutsideModulus
public import DZ436.P0211
public import Mathlib.Data.Finsupp.Order
public import DZ436.P0112
public import DZ436.P0152
public import DZ436.P0187
public import DZ436.P0204
public import DZ436.P0134

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.MathlibFrobeniusHilbertComparison
section



































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
































set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Frobenius and Hilbert class fields implementation

This module supplies the implementation proofs for the compact public
statements in `ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields`.

The prime element exposed below is the arithmetic-normalized prime Artin
element.  Its residue action identifies it with Mathlib's arithmetic
Frobenius at every unramified finite prime.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

open NumberField IsDedekindDomain
open LocalFieldTheory
open scoped ValuativeRel

section PrimeArtin

open scoped Pointwise
open AlgebraicNumberTheory.Valuations

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- Convert Mathlib's ideal-theoretic unramifiedness of a base prime into the
chosen-completion formulation used by the current Artin implementation. -/
private theorem chosenFinitePlaceIsUnramified_of_isUnramifiedIn
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    _root_.ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  let w := _root_.chosenFinitePlaceExtension (L := L) v
  let W :=
    _root_.finitePlaceExtensionCentre
      (K := K) (L := L) v w
  have hW : W.asIdeal.LiesOver v.asIdeal :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  apply
    _root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v
  exact hunram W.asIdeal inferInstance hW

/-- The arithmetic-normalized prime Artin element is the inverse of the
geometric-normalized prime Artin element.  This fixes the relation between the
two reciprocity conventions. -/
theorem arithmeticPrimeArtin_eq_inverse
    (v : HeightOneSpectrum (𝓞 K)) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v =
      (GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin
          (K := K) (L := L) v)⁻¹ :=
  GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_inv
    (K := K) (L := L) v

/-- The arithmetic prime Artin element preserves the chosen prime above the
base prime.  This is the decomposition-group part of its Frobenius property;
the residue-field congruence is a separate comparison. -/
theorem arithmeticPrimeArtin_stabilizes_chosenPrime
    (v : HeightOneSpectrum (𝓞 K)) :
    let w := chosenFinitePlaceExtension (L := L) v
    let W := finitePlaceExtensionCentre (K := K) (L := L) v w
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v ∈
      MulAction.stabilizer (L ≃ₐ[K] L) W.asIdeal := by
  let w := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w
  let σ := GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
    (K := K) (L := L) v
  have hgeo :
      GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin
          (K := K) (L := L) v ∈
        finitePlaceDecompositionGroup (K := K) (L := L) v := by
    rw [GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin_eq_chosenFinitePlaceArtin]
    rw [← GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_range]
    exact ⟨FiniteIdeleGroup.chosenLocalOrderSection v 1, rfl⟩
  have hσ : σ ∈ finitePlaceDecompositionGroup (K := K) (L := L) v := by
    change GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v ∈
      finitePlaceDecompositionGroup (K := K) (L := L) v
    rw [GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_inv]
    exact Subgroup.inv_mem _ hgeo
  have hσinv : σ⁻¹ ∈ finitePlaceDecompositionGroup (K := K) (L := L) v :=
    Subgroup.inv_mem _ hσ
  have hw :
      absoluteValueExtensionConjugate
          (HeightOneSpectrum.adicAbv K v) w σ⁻¹ = w :=
    (mem_finitePlaceDecompositionGroup_iff v σ⁻¹).mp hσinv
  have hW : finitePlaceEquiv K L σ W = W := by
    have hcentre := finitePlaceExtensionCentre_conjugate
      (K := K) (L := L) v w σ⁻¹
    rw [hw] at hcentre
    simpa only [inv_inv] using hcentre.symm
  have hIdeal := congrArg HeightOneSpectrum.asIdeal hW
  have hIdeal' :
      W.asIdeal.map
          (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv = W.asIdeal := by
    simpa only [finitePlaceEquiv_asIdeal] using hIdeal
  change σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) W.asIdeal
  rw [MulAction.mem_stabilizer_iff, Ideal.pointwise_smul_def]
  exact hIdeal'

/-- In an abelian extension, the arithmetic prime Artin element preserves
every prime above the base prime, not only the chosen one. -/
theorem arithmeticPrimeArtin_stabilizes_prime
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v ∈
      MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal := by
  let W := finitePlaceExtensionCentre (K := K) (L := L) v
    (chosenFinitePlaceExtension (L := L) v)
  have hWover : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver (K := K) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  obtain ⟨τ, hτ⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq
      (𝓞 K) (𝓞 L) (L ≃ₐ[K] L)
      W.asIdeal w.asIdeal (hWover.over.symm.trans hw.over)
  have hW := arithmeticPrimeArtin_stabilizes_chosenPrime
    (K := K) (L := L) v
  rw [MulAction.mem_stabilizer_iff] at hW ⊢
  rw [hτ]
  calc
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v • (τ • W.asIdeal) =
        τ • (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v • W.asIdeal) := by
      simp only [← mul_smul]
      exact congrArg (fun γ : L ≃ₐ[K] L => γ • W.asIdeal)
        (IsMulCommutative.is_comm.comm
          (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := L) v) τ)
    _ = τ • W.asIdeal := by rw [hW]

/-- At an ideal-theoretically unramified finite prime, the order of the
arithmetic-normalized prime Artin element is the common inertia degree of the
prime ideals above the base prime. -/
theorem orderOf_arithmeticPrimeArtin_eq_inertiaDegree
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    orderOf
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  calc
    orderOf
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
        _root_.finitePlaceLocalDegree (K := K) (L := L) v :=
      GlobalClassFieldTheory.GlobalClassFields.orderOf_arithmeticFinitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedIn
          (K := K) (L := L) v hunram)
    _ = Ideal.inertiaDegIn v.asIdeal (𝓞 L) :=
      GlobalClassFieldTheory.IdealClassFieldTheory.finitePlaceLocalDegree_eq_inertiaDegree_of_chosenUnramified
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedIn
          (K := K) (L := L) v hunram)

/-- At an ideal-theoretically unramified finite prime, the arithmetic-normalized prime
Artin element is trivial exactly when the finite place actually splits
completely. -/
theorem arithmeticPrimeArtin_eq_one_iff_splitsCompletely
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v =
        1 ↔
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v :=
  GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
    (K := K) (L := L) v
    (chosenFinitePlaceIsUnramified_of_isUnramifiedIn
      (K := K) (L := L) v hunram)

end PrimeArtin

section ArithmeticFrobenius

open scoped Pointwise

/-- Mathlib's arithmetic Frobenius has order equal to the residue degree
at an unramified prime.  The proof compares its residue action with the
finite-field Frobenius and uses the decomposition-group cardinality. -/
theorem orderOf_arithmeticFrobeniusAt_eq_inertiaDegree
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    orderOf (arithmeticFrobeniusAt (K := K) w) =
      w.asIdeal.inertiaDeg (𝓞 K) := by
  classical
  let P : Ideal (𝓞 K) := v.asIdeal
  let Q : Ideal (𝓞 L) := w.asIdeal
  let G := L ≃ₐ[K] L
  let g : G := arithmeticFrobeniusAt (K := K) w
  let : Q.LiesOver P := hw
  let : Algebra.IsUnramifiedAt (𝓞 K) Q := hunram
  let : Field ((𝓞 K) ⧸ P) := Ideal.Quotient.field P
  let : Field ((𝓞 L) ⧸ Q) := Ideal.Quotient.field Q
  let : Finite ((𝓞 K) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Finite ((𝓞 L) ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let : Fintype ((𝓞 K) ⧸ P) := Fintype.ofFinite _
  have hF : IsArithFrobAt (𝓞 K) g Q := by
    change IsArithFrobAt (𝓞 K) (arithFrobAt (𝓞 K) G Q) Q
    exact IsArithFrobAt.arithFrobAt (𝓞 K) G Q
  let gs : MulAction.stabilizer G Q := ⟨g, hF.mem_stabilizer⟩
  have hImage :
      Ideal.Quotient.stabilizerHom Q P G gs =
        FiniteField.frobeniusAlgEquivOfAlgebraic ((𝓞 K) ⧸ P) ((𝓞 L) ⧸ Q) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.stabilizerHom_apply]
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := hF.mk_apply y
    have hQP : Q.under (𝓞 K) = P := hw.over.symm
    rw [hQP, Nat.card_eq_fintype_card] at h
    exact h
  have hImageOrder :
      orderOf (Ideal.Quotient.stabilizerHom Q P G gs) =
        Q.inertiaDeg (𝓞 K) := by
    rw [hImage, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact (Ideal.inertiaDeg_eq_of_isMaximal P Q).symm
  have hCard : Nat.card (MulAction.stabilizer G Q) =
      Q.inertiaDeg (𝓞 K) := by
    rw [Ideal.card_stabilizer_eq (G := G) P Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q G,
      Ideal.inertiaDegIn_eq_inertiaDeg P Q G,
      Ideal.ramificationIdx_eq_one Q (𝓞 K), one_mul]
  have hUpper : orderOf gs ∣ Q.inertiaDeg (𝓞 K) := by
    rw [← hCard]
    exact orderOf_dvd_natCard gs
  have hLower : Q.inertiaDeg (𝓞 K) ∣ orderOf gs := by
    rw [← hImageOrder]
    exact orderOf_map_dvd (Ideal.Quotient.stabilizerHom Q P G) gs
  change orderOf g = Q.inertiaDeg (𝓞 K)
  exact (Subgroup.orderOf_coe gs).trans (Nat.dvd_antisymm hUpper hLower)

end ArithmeticFrobenius

/-- In an abelian extension, Mathlib's chosen arithmetic Frobenius is
independent of the prime above a fixed base prime.  Mathlib chooses
conjugate lifts, and conjugacy is equality in the abelian Galois group. -/
theorem arithmeticFrobeniusAt_eq_of_liesOver
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w w' : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hw' : w'.asIdeal.LiesOver v.asIdeal) :
    arithmeticFrobeniusAt (K := K) w =
      arithmeticFrobeniusAt (K := K) w' := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp
    (isConj_arithFrobAt (𝓞 K) (L ≃ₐ[K] L)
      w.asIdeal w'.asIdeal (hw.over.symm.trans hw'.over))
  calc
    arithmeticFrobeniusAt (K := K) w =
        τ * arithmeticFrobeniusAt (K := K) w * τ⁻¹ := by
      rw [IsMulCommutative.is_comm.comm τ
        (arithmeticFrobeniusAt (K := K) w), mul_assoc,
        mul_inv_cancel, mul_one]
    _ = arithmeticFrobeniusAt (K := K) w' := hτ

/-- At an unramified finite prime, the arithmetic-normalized prime Artin
element is Mathlib's arithmetic Frobenius, independently of the chosen prime
above the base prime. -/
theorem arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v =
      arithmeticFrobeniusAt (K := K) w := by
  classical
  let w₀ := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w₀
  let P : Ideal (𝓞 K) := v.asIdeal
  let Q : Ideal (𝓞 L) := W.asIdeal
  let G := L ≃ₐ[K] L
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let : Algebra C E :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinLocalizedAlgebra v w₀
  have hW : Q.LiesOver P :=
    finitePlaceExtensionCentre_liesOver (K := K) (L := L) v w₀
  let : Q.LiesOver P := hW
  let : w.asIdeal.LiesOver P := hw
  let : Finite G := IsGaloisGroup.finite G K L
  let : IsGaloisGroup G (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  have hEw : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff).mpr hunram
  have hEQ : Q.ramificationIdx (𝓞 K) =
      w.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_eq_of_isGaloisGroup P Q w.asIdeal G
  have hunramQ : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    (Ideal.ramificationIdx_eq_one_iff).mp (hEQ.trans hEw)
  have hChosen : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v :=
    chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v hunramQ
  let : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension C E := hChosen
  let vK := HeightOneSpectrum.adicAbv K v
  let eD : HilbertRamification.absoluteValueDecompositionGroup K w₀.1 ≃*
      (E ≃ₐ[C] E) :=
    HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
      vK (RayClass.adicAbv_isNontrivial v) w₀
  let f : E ≃ₐ[C] E := arithmeticFrobeniusOfUnramifiedValuation C E
  let δ : HilbertRamification.absoluteValueDecompositionGroup K w₀.1 :=
    eD.symm f
  have heDδ : eD δ = f := eD.apply_symm_apply f
  have hδ : (δ : G) =
      GlobalClassFieldTheory.GlobalClassFields.chosenFinitePlaceArithmeticFrobenius
        (K := K) (L := L) v hChosen := by
    change (eD.symm f : G) =
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalToGlobalMonoidHom
        (K := K) (L := L) v w₀ f
    rfl
  let e : (𝓞 L ⧸ Q) ≃+* 𝓀[E] :=
    chosenFinitePlaceLocalizedResidueEquiv (K := K) (L := L) v
  have hCard : Nat.card 𝓀[C] =
      Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
    rw [finitePlaceCompletion_residueField_card (K := K) v,
      hW.over.symm]
  have hResidue (x : 𝓞 L) :
      Ideal.Quotient.mk Q
          (NumberField.RingOfIntegers.mapAlgEquiv (δ : G) x) =
        (Ideal.Quotient.mk Q x) ^
          Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
    apply e.injective
    calc
      e (Ideal.Quotient.mk Q
          (NumberField.RingOfIntegers.mapAlgEquiv (δ : G) x)) =
          LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E
            (eD δ) (e (Ideal.Quotient.mk Q x)) :=
        chosenFinitePlaceLocalizedResidueEquiv_equivariant
          (K := K) (L := L) v δ x
      _ = LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure C E
            f (e (Ideal.Quotient.mk Q x)) := by
        simp only [heDδ]
      _ = (e (Ideal.Quotient.mk Q x)) ^ Nat.card 𝓀[C] :=
        galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
          C E (e (Ideal.Quotient.mk Q x))
      _ = e ((Ideal.Quotient.mk Q x) ^
            Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) := by
        exact (congrArg
          (fun n : ℕ => (e (Ideal.Quotient.mk Q x)) ^ n) hCard).trans
          (map_pow e (Ideal.Quotient.mk Q x) _).symm
  have hArith : IsArithFrobAt (𝓞 K) (δ : G) Q := by
    intro x
    change NumberField.RingOfIntegers.mapAlgEquiv (δ : G) x -
        x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q
    rw [← Ideal.Quotient.eq, map_pow]
    exact hResidue x
  have hMath : IsArithFrobAt (𝓞 K)
      (arithmeticFrobeniusAt (K := K) W) Q := by
    change IsArithFrobAt (𝓞 K) (arithFrobAt (𝓞 K) G Q) Q
    exact IsArithFrobAt.arithFrobAt (𝓞 K) G Q
  have hInertiaCard : Nat.card (Q.inertia G) = 1 := by
    calc
      Nat.card (Q.inertia G) = P.ramificationIdxIn (𝓞 L) :=
        Ideal.card_inertia_eq_ramificationIdxIn (G := G) P Q
      _ = Q.ramificationIdx (𝓞 K) :=
        Ideal.ramificationIdxIn_eq_ramificationIdx P Q G
      _ = 1 := hEQ.trans hEw
  have hInertiaBot : Q.inertia G = ⊥ :=
    (Subgroup.eq_bot_iff_card (Q.inertia G)).mpr hInertiaCard
  have hDiff : (δ : G) * (arithmeticFrobeniusAt (K := K) W)⁻¹ ∈
      Q.inertia G := hArith.mul_inv_mem_inertia hMath
  have hDiffEq : (δ : G) * (arithmeticFrobeniusAt (K := K) W)⁻¹ = 1 := by
    simpa only [hInertiaBot, Subgroup.mem_bot] using hDiff
  have hδEq : (δ : G) = arithmeticFrobeniusAt (K := K) W :=
    mul_inv_eq_one.mp hDiffEq
  calc
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v =
        GlobalClassFieldTheory.GlobalClassFields.chosenFinitePlaceArithmeticFrobenius
          (K := K) (L := L) v hChosen :=
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_chosenFinitePlaceArithmeticFrobenius
        (K := K) (L := L) v hChosen
    _ = (δ : G) := hδ.symm
    _ = arithmeticFrobeniusAt (K := K) W := hδEq
    _ = arithmeticFrobeniusAt (K := K) w :=
      arithmeticFrobeniusAt_eq_of_liesOver
        (K := K) (L := L) v W w hW hw

/-- Ideal-theoretic complete splitting at every prime above a finite place
agrees with the decomposition-group definition used by the existing library. -/
theorem finitePrimeSplitsCompletely_iff_original
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePrimeSplitsCompletely K L v ↔
      _root_.FinitePlaceSplitsCompletely (K := K) (L := L) v := by
  let : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let := _root_.finitePlaceMulAction K L
  have hlocal (W : HeightOneSpectrum (𝓞 L))
      (hW : W.asIdeal.LiesOver v.asIdeal) :
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) W) =
        W.asIdeal.ramificationIdx (𝓞 K) *
          W.asIdeal.inertiaDeg (𝓞 K) := by
    let : W.asIdeal.LiesOver v.asIdeal := hW
    calc
      _ = _root_.finiteLogPlaceLocalDegree K L W :=
        _root_.finitePlace_stabilizer_card_eq_localDegree K L W
      _ = v.asIdeal.ramificationIdxIn (𝓞 L) *
          v.asIdeal.inertiaDegIn (𝓞 L) := by
        unfold _root_.finiteLogPlaceLocalDegree
        rw [hW.over.symm]
      _ = _ := by
        rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal W.asIdeal (L ≃ₐ[K] L),
          Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal W.asIdeal (L ≃ₐ[K] L)]
  constructor
  · intro h
    let w := _root_.chosenFinitePlaceExtension (L := L) v
    let W := _root_.finitePlaceExtensionCentre (K := K) (L := L) v w
    have hW : W.asIdeal.LiesOver v.asIdeal :=
      _root_.finitePlaceExtensionCentre_liesOver (K := K) (L := L) v w
    have hb := h W hW
    have hCard : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) W) = 1 := by
      rw [hlocal W hW, hb.1, hb.2]
    have hBot : MulAction.stabilizer (L ≃ₐ[K] L) W = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr hCard
    have hBelow : _root_.finitePlaceBelow (K := K) W = v :=
      _root_.finitePlaceBelow_finitePlaceExtensionCentre (K := K) (L := L) v w
    exact (_root_.finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L) v W hBelow).mpr hBot
  · intro h W hW
    have hBelow : _root_.finitePlaceBelow (K := K) W = v := by
      apply HeightOneSpectrum.ext
      exact hW.over.symm
    have hBot := (_root_.finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L) v W hBelow).mp h
    have hCard : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) W) = 1 :=
      (Subgroup.eq_bot_iff_card _).mp hBot
    rw [hlocal W hW] at hCard
    have he : W.asIdeal.ramificationIdx (𝓞 K) ∣ 1 :=
      ⟨W.asIdeal.inertiaDeg (𝓞 K), hCard.symm⟩
    have hf : W.asIdeal.inertiaDeg (𝓞 K) ∣ 1 :=
      ⟨W.asIdeal.ramificationIdx (𝓞 K), by
        simpa only [mul_comm] using hCard.symm⟩
    exact ⟨Nat.dvd_one.mp he, Nat.dvd_one.mp hf⟩

section HilbertClassFields

variable (K : Type) [Field K] [NumberField K]

/-- Embed the selected big Hilbert class field in the separable closure of
its original base field. -/
 noncomputable def bigHilbertClassFieldEmbedding :
    GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K →ₐ[K]
      SeparableClosure K :=
  IsSepClosed.lift

/-- The selected big Hilbert class field, represented in the public type of
finite abelian subextensions of the separable closure. -/
 noncomputable def bigHilbertClassFieldFiniteAbelianExtension :
    FiniteAbelianExtension K := by
  let j := bigHilbertClassFieldEmbedding K
  exact ⟨j.fieldRange,
    j.equivFieldRange.toLinearEquiv.finiteDimensional,
    IsAbelianGalois.of_algHom j.equivFieldRange.symm.toAlgHom⟩

/-- The original selected field and its public separable-closure
realization are equivalent over the base. -/
 noncomputable def bigHilbertClassFieldEquiv :
    GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K ≃ₐ[K]
      bigHilbertClassFieldFiniteAbelianExtension K :=
  (bigHilbertClassFieldEmbedding K).equivFieldRange

/-- The selected small Hilbert class field in the separable closure. -/
 noncomputable def smallHilbertClassFieldEmbedding :
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K →ₐ[K]
      SeparableClosure K :=
  IsSepClosed.lift

 noncomputable def smallHilbertClassFieldFiniteAbelianExtension :
    FiniteAbelianExtension K := by
  let j := smallHilbertClassFieldEmbedding K
  exact ⟨j.fieldRange,
    j.equivFieldRange.toLinearEquiv.finiteDimensional,
    IsAbelianGalois.of_algHom j.equivFieldRange.symm.toAlgHom⟩

 noncomputable def smallHilbertClassFieldEquiv :
    GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K ≃ₐ[K]
      smallHilbertClassFieldFiniteAbelianExtension K :=
  (smallHilbertClassFieldEmbedding K).equivFieldRange

/-- The selected big Hilbert class field has degree equal to the order of the
narrow class group of the original number field. -/
theorem bigHilbertClassField_degree_eq_narrowClassGroup_card :
    Module.finrank K
        (GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K) =
      Nat.card (RayClass.NarrowClassGroup K) :=
  GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField_finrank_over_original_eq_narrowClassGroup_card
    K

/-- The selected small Hilbert class field has degree equal to the ordinary
class number of the original number field. -/
theorem smallHilbertClassField_degree_eq_classNumber :
    Module.finrank K
        (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K) =
      NumberField.classNumber K :=
  GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField_finrank_over_original_eq_classNumber
    K

/-- The selected big Hilbert class field is unramified at every finite
place. -/
theorem bigHilbertClassField_unramifiedAtFinitePlaces :
    _root_.IsUnramifiedAtFinitePlaces K
      (GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K) :=
  GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField_isUnramifiedAtFinitePlaces
    K

/-- Every publicly represented finite-prime-unramified abelian extension
embeds into the selected big Hilbert class field. -/
private theorem nonempty_algHom_to_selectedBigHilbertClassField
    (F : FiniteAbelianExtension K)
    (hF : IsUnramifiedAtFinitePlaces K F) :
    Nonempty (F →ₐ[K]
      GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K) := by
  obtain ⟨f⟩ :=
    GlobalClassFieldTheory.GlobalClassFields.finiteUnramifiedAbelianExtension_nonempty_algHom_bigHilbertClassField
      K F ((isUnramifiedAtFinitePlaces_iff_original K F).mp hF)
  exact ⟨f⟩

/-- The intrinsic big Hilbert class field exists inside the chosen
separable closure of the base. -/
theorem exists_bigHilbertClassField :
    ∃ E : FiniteAbelianExtension K, IsBigHilbertClassField E := by
  let E := bigHilbertClassFieldFiniteAbelianExtension K
  let e : GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K ≃ₐ[K] E :=
    bigHilbertClassFieldEquiv K
  refine ⟨E, ?_, ?_⟩
  · exact
      (isUnramifiedAtFinitePlaces_iff_of_algEquiv K
        (GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K) E e).mp
        ((isUnramifiedAtFinitePlaces_iff_original K
          (GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K)).mpr
          (bigHilbertClassField_unramifiedAtFinitePlaces K))
  · intro F hF
    obtain ⟨f⟩ := nonempty_algHom_to_selectedBigHilbertClassField K F hF
    exact ⟨e.toAlgHom.comp f⟩

/-- Every intrinsic big Hilbert class field has the degree of the selected
implementation, hence the narrow class number. -/
theorem bigHilbertClassField_degree_eq_narrowClassGroup_card_of_isBig
    (E : FiniteAbelianExtension K)
    (hE : IsBigHilbertClassField E) :
    Module.finrank K E = Nat.card (RayClass.NarrowClassGroup K) := by
  let H := GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K
  let F := bigHilbertClassFieldFiniteAbelianExtension K
  let e : H ≃ₐ[K] F := bigHilbertClassFieldEquiv K
  have hF : IsUnramifiedAtFinitePlaces K F :=
    (isUnramifiedAtFinitePlaces_iff_of_algEquiv K H F e).mp
      ((isUnramifiedAtFinitePlaces_iff_original K H).mpr
        (bigHilbertClassField_unramifiedAtFinitePlaces K))
  obtain ⟨f⟩ := nonempty_algHom_to_selectedBigHilbertClassField K E hE.1
  obtain ⟨g⟩ := hE.2 F hF
  have hEH : Module.finrank K E ≤ Module.finrank K H :=
    f.toLinearMap.finrank_le_finrank_of_injective f.injective
  have hHF : Module.finrank K H = Module.finrank K F :=
    LinearEquiv.finrank_eq e.toLinearEquiv
  have hFE : Module.finrank K F ≤ Module.finrank K E :=
    g.toLinearMap.finrank_le_finrank_of_injective g.injective
  have hHE : Module.finrank K H ≤ Module.finrank K E := by
    rw [hHF]
    exact hFE
  exact (Nat.le_antisymm hEH hHE).trans
    (bigHilbertClassField_degree_eq_narrowClassGroup_card K)

/-- The selected small Hilbert class field is unramified at all finite and
infinite places. -/
theorem smallHilbertClassField_everywhereUnramified :
    _root_.IsEverywhereUnramified K
      (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K) :=
  GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField_isEverywhereUnramified
    K

/-- Any publicly represented everywhere-unramified abelian extension
embeds into the selected small Hilbert class field. -/
 theorem nonempty_algHom_to_selectedSmallHilbertClassField
    (F : FiniteAbelianExtension K)
    (hF : IsEverywhereUnramified K F) :
    Nonempty (F →ₐ[K]
      GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K) := by
  have hFinite : _root_.IsUnramifiedAtFinitePlaces K F :=
    (isUnramifiedAtFinitePlaces_iff_original K F).mp hF.1
  have hRamifiedEmpty :
      _root_.ramifiedBaseFinitePlaces (K := K) (L := F) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨P, _hP, hP⟩ :=
      (_root_.mem_ramifiedBaseFinitePlaces_iff
        (K := K) (L := F) v).1 hv
    exact hP (hFinite P)
  exact
    @GlobalClassFieldTheory.GlobalClassFields.finiteAbelianExtension_nonempty_algHom_to_smallHilbertClassField_of_everywhereUnramified
      K F inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance hF.2 hRamifiedEmpty

/-- The intrinsic small Hilbert class field exists inside the chosen
separable closure of the base. -/
theorem exists_smallHilbertClassField :
    ∃ E : FiniteAbelianExtension K, IsSmallHilbertClassField E := by
  let E := smallHilbertClassFieldFiniteAbelianExtension K
  let e : GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K ≃ₐ[K] E :=
    smallHilbertClassFieldEquiv K
  refine ⟨E, ?_, ?_⟩
  · exact
      (isEverywhereUnramified_iff_of_algEquiv K
        (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K) E e).mp
        ((isEverywhereUnramified_iff_original K
          (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K)).mpr
          (smallHilbertClassField_everywhereUnramified K))
  · intro F hF
    obtain ⟨f⟩ := nonempty_algHom_to_selectedSmallHilbertClassField K F hF
    exact ⟨e.toAlgHom.comp f⟩

/-- Every intrinsic small Hilbert class field has the degree of the
selected implementation, hence the class number. -/
theorem smallHilbertClassField_degree_eq_classNumber_of_isSmall
    (E : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E) :
    Module.finrank K E = NumberField.classNumber K := by
  let H := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K
  let F := smallHilbertClassFieldFiniteAbelianExtension K
  let e : H ≃ₐ[K] F := smallHilbertClassFieldEquiv K
  have hF : IsEverywhereUnramified K F :=
    (isEverywhereUnramified_iff_of_algEquiv K H F e).mp
      ((isEverywhereUnramified_iff_original K H).mpr
        (smallHilbertClassField_everywhereUnramified K))
  obtain ⟨f⟩ := nonempty_algHom_to_selectedSmallHilbertClassField K E hE.1
  obtain ⟨g⟩ := hE.2 F hF
  have hEH : Module.finrank K E ≤ Module.finrank K H :=
    f.toLinearMap.finrank_le_finrank_of_injective f.injective
  have hHF : Module.finrank K H = Module.finrank K F :=
    LinearEquiv.finrank_eq e.toLinearEquiv
  have hFE : Module.finrank K F ≤ Module.finrank K E :=
    g.toLinearMap.finrank_le_finrank_of_injective g.injective
  have hHE : Module.finrank K H ≤ Module.finrank K E := by
    rw [hHF]
    exact hFE
  exact (Nat.le_antisymm hEH hHE).trans
    (smallHilbertClassField_degree_eq_classNumber K)

/-- Every intrinsic small Hilbert class field is isomorphic over the base to
the selected implementation. -/
noncomputable def smallHilbertClassFieldEquivOfIsSmall
    (E : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E) :
    E ≃ₐ[K]
      GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K := by
  let H := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K
  let f := Classical.choice
    (nonempty_algHom_to_selectedSmallHilbertClassField K E hE.1)
  have hdim : Module.finrank K E = Module.finrank K H :=
    (smallHilbertClassField_degree_eq_classNumber_of_isSmall K E hE).trans
      (smallHilbertClassField_degree_eq_classNumber K).symm
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hdim).mp f.injective
  exact AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩

/-- A finite prime actually splits completely in the selected small Hilbert
class field exactly when its prime fractional ideal is principal. -/
theorem finitePrime_splitsCompletelyInSmallHilbertClassField_iff_principal
    (v : HeightOneSpectrum (𝓞 K)) :
    _root_.FinitePlaceSplitsCompletely
          (K := K)
          (L := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K)
          v ↔
      FractionalIdealGroup.prime v ∈
        (toPrincipalIdeal (𝓞 K) K).range :=
  GlobalClassFieldTheory.IdealClassFieldTheory.finitePlaceSplitsCompletelyInSmallHilbertClassField_iff_principal
    (K := K) v

/-- The complete-splitting criterion transfers from the selected small
Hilbert class field to every intrinsic one. -/
theorem finitePrime_splitsCompletelyInSmallHilbertClassField_iff_principal_of_isSmall
    (E : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E)
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePrimeSplitsCompletely K E v ↔
      finitePrimeFractionalIdeal v ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
  let H := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K
  let e : E ≃ₐ[K] H := smallHilbertClassFieldEquivOfIsSmall K E hE
  have hTransport :
      _root_.FinitePlaceSplitsCompletely (K := K) (L := E) v ↔
        _root_.FinitePlaceSplitsCompletely (K := K) (L := H) v :=
    (_root_.finitePlaceSplitsCompletely_iff_inExtension
      (K := K) (E := E) v).trans
      ((_root_.finitePlaceSplitsCompletelyInExtension_algEquiv e v).trans
        (_root_.finitePlaceSplitsCompletely_iff_inExtension
          (K := K) (E := H) v).symm)
  exact (finitePrimeSplitsCompletely_iff_original K E v).trans
    (hTransport.trans
      (finitePrime_splitsCompletelyInSmallHilbertClassField_iff_principal K v))

/-- Every integral ideal becomes principal after extension to the selected
small Hilbert class field. -/
theorem ideals_becomePrincipalInSmallHilbertClassField :
    ∀ I : Ideal (𝓞 K),
      (I.map
        (algebraMap
          (𝓞 K)
          (𝓞 (GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K)))).IsPrincipal :=
  GlobalClassFieldTheory.IdealClassFieldTheory.allIdealsBecomePrincipalInSmallHilbertClassField
    (K := K)

/-- Principalization transfers from the selected small Hilbert class field
to every intrinsic one. -/
theorem ideals_becomePrincipalInSmallHilbertClassField_of_isSmall
    (E : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E) :
    ∀ I : Ideal (𝓞 K),
      (I.map (algebraMap (𝓞 K) (𝓞 E))).IsPrincipal := by
  intro I
  let H := GlobalClassFieldTheory.GlobalClassFields.smallHilbertClassField K
  let e : E ≃ₐ[K] H := smallHilbertClassFieldEquivOfIsSmall K E hE
  let e𝓞 : 𝓞 E ≃ₐ[𝓞 K] 𝓞 H := ringOfIntegersEquivOfAlgEquiv K E H e
  have hSelected :
      (I.map (algebraMap (𝓞 K) (𝓞 H))).IsPrincipal :=
    ideals_becomePrincipalInSmallHilbertClassField K I
  have hBack :
      ((I.map (algebraMap (𝓞 K) (𝓞 H))).map
        e𝓞.symm.toRingHom).IsPrincipal := by
    obtain ⟨x, hx⟩ := hSelected.principal
    refine ⟨e𝓞.symm x, ?_⟩
    change
      (I.map (algebraMap (𝓞 K) (𝓞 H))).map e𝓞.symm.toRingHom =
        Ideal.span {e𝓞.symm x}
    rw [hx, Ideal.map_span, Set.image_singleton]
    rfl
  have hMap :
      (I.map (algebraMap (𝓞 K) (𝓞 H))).map e𝓞.symm.toRingHom =
        I.map (algebraMap (𝓞 K) (𝓞 E)) := by
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro x
    exact e𝓞.symm.commutes x
  rw [← hMap]
  exact hBack

end HilbertClassFields

end ClassFieldTheory.GlobalClassFieldComparison

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldPrimeSplitting
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Prime splitting in the small Hilbert class field

A finite prime splits completely in the Hilbert class field precisely when
its fractional ideal class is trivial.  Both sides use Mathlib's native
ideal-theoretic objects.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- A finite prime splits completely in a small Hilbert class field exactly
when its fractional ideal is principal. -/
theorem finitePrime_splitsCompletelyInSmallHilbertClassField_iff_principal
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E)
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePrimeSplitsCompletely K E v ↔
      finitePrimeFractionalIdeal v ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
  exact GlobalClassFieldComparison.finitePrime_splitsCompletelyInSmallHilbertClassField_iff_principal_of_isSmall
    K E hE v

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldExists
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Existence of the big Hilbert class field

The big Hilbert class field is characterized intrinsically as a finite
abelian extension unramified at every finite prime and containing every
other finite abelian extension with that property.  No particular field
chosen by the implementation appears in the statement.
-/

open scoped NumberField

namespace ClassFieldTheory

/-- A maximal finite-prime-unramified finite abelian extension exists. -/
theorem exists_bigHilbertClassField
    (K : Type) [Field K] [NumberField K] :
    ∃ E : FiniteAbelianExtension K, IsBigHilbertClassField E :=
  GlobalClassFieldComparison.exists_bigHilbertClassField K

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldExists
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Existence of the small Hilbert class field

The small Hilbert class field is characterized as an everywhere-unramified
finite abelian extension containing every other such extension.  In
particular, real places are required to remain unramified.
-/

open scoped NumberField

namespace ClassFieldTheory

/-- A maximal everywhere-unramified finite abelian extension exists. -/
theorem exists_smallHilbertClassField
    (K : Type) [Field K] [NumberField K] :
    ∃ E : FiniteAbelianExtension K, IsSmallHilbertClassField E :=
  GlobalClassFieldComparison.exists_smallHilbertClassField K

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldDegree
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Degree of the small Hilbert class field

Any extension satisfying the intrinsic small-Hilbert-class-field property
has degree equal to the ordinary class number of the base field.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- The small Hilbert class field has degree equal to the class number. -/
theorem smallHilbertClassField_degree_eq_classNumber
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E) :
    Module.finrank K E = NumberField.classNumber K :=
  GlobalClassFieldComparison.smallHilbertClassField_degree_eq_classNumber_of_isSmall K E hE

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldPrincipalization
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Principalization in the small Hilbert class field

The principal ideal theorem says that extension to the Hilbert class field
makes every integral ideal of the base number field principal.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- Every integral ideal becomes principal in a small Hilbert class field. -/
theorem ideals_becomePrincipalInSmallHilbertClassField
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsSmallHilbertClassField E) :
    ∀ I : Ideal (𝓞 K),
      (I.map (algebraMap (𝓞 K) (𝓞 E))).IsPrincipal := by
  exact GlobalClassFieldComparison.ideals_becomePrincipalInSmallHilbertClassField_of_isSmall K E hE

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PublicRayClassComparison
section

























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






















set_option autoImplicit false

/-!
# Conductors and ray class fields implementation

This module supplies the implementation proofs for the compact conductor and
ray-class-field statements in the parent `Theorems` directory.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

universe u

/-- Interpret a public ray modulus in the existing idèle-theoretic ray-class
library, preserving both its finite exponents and selected real places. -/
def rayClassModulusToOriginal
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) : RayClass.Modulus K where
  finitePart := m.finitePart
  infinitePart := m.infinitePart

/-- At a real place, positivity of a principal idele component is exactly
positivity of its field generator under the corresponding real embedding. -/
private theorem principalIdele_mem_infinitePositiveSubgroup_iff
    (K : Type u) [Field K] [NumberField K] (x : Kˣ)
    (v : {v : InfinitePlace K // v.IsReal}) :
    IdeleGroup.infiniteComponent v.1 (IdeleGroup.principalIdele K x) ∈
        RayClass.infinitePositiveSubgroup v.1 ↔
      0 < v.1.embedding_of_isReal v.2 (x : K) := by
  rw [RayClass.mem_infinitePositiveSubgroup_iff]
  have hcoe (hv : v.1.IsReal) :
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
          ((IdeleGroup.infiniteComponent v.1
              (IdeleGroup.principalIdele K x) : v.1.Completionˣ) :
            v.1.Completion) =
        v.1.embedding_of_isReal hv (x : K) := by
    rw [IdeleGroup.infiniteComponent_principalIdele,
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    rfl
  constructor
  · intro h
    simpa only [hcoe] using h v.2
  · intro h hv
    simpa only [hcoe] using h

/-- A principal idèle satisfies the existing prime-to-modulus condition
exactly when its generator satisfies the public ray congruence. -/
theorem principalIdele_mem_primeTo_iff_isRayCongruent
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (x : Kˣ) :
    IdeleGroup.principalIdele K x ∈
        RayClass.idelePrimeToModulusSubgroup
          (rayClassModulusToOriginal K m) ↔
      IsRayCongruent m x := by
  have hinfinite :
      (IdeleGroup.principalIdele K x).1 ∈
          (rayClassModulusToOriginal K m).infiniteCongruenceSubgroup ↔
        ∀ v : RayClassRealPlace K, v ∈ m.infinitePart →
          0 < v.1.embedding_of_isReal v.2 (x : K) := by
    rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff]
    exact ⟨fun h v hv =>
      (principalIdele_mem_infinitePositiveSubgroup_iff K x v).mp (h v hv),
      fun h v hv =>
        (principalIdele_mem_infinitePositiveSubgroup_iff K x v).mpr (h v hv)⟩
  have hfinite :
      (IdeleGroup.principalIdele K x).2 ∈
          RayClass.finitePrimeToModulusSubgroup
            (rayClassModulusToOriginal K m) ↔
        ∀ v, v ∈ m.finitePart.support →
          finitePlaceUnitEmbedding v x ∈
            rayLocalHigherUnitGroup v (m.finitePart v) := by
    change (∀ v, v ∈ m.finitePart.support →
      (IdeleGroup.principalIdele K x).2 v ∈
        RayClass.localHigherUnitGroup v (m.finitePart v)) ↔ _
    constructor
    · intro h v hv
      have h' := h v hv
      change finitePlaceUnitEmbedding v x ∈
        rayLocalHigherUnitGroup v (m.finitePart v) at h'
      exact h'
    · intro h v hv
      have h' := h v hv
      change (IdeleGroup.principalIdele K x).2 v ∈
        RayClass.localHigherUnitGroup v (m.finitePart v) at h'
      exact h'
  change ((IdeleGroup.principalIdele K x).1 ∈
      (rayClassModulusToOriginal K m).infiniteCongruenceSubgroup ∧
      (IdeleGroup.principalIdele K x).2 ∈
        RayClass.finitePrimeToModulusSubgroup
          (rayClassModulusToOriginal K m)) ↔ _
  exact ⟨fun h => ⟨hfinite.mp h.2, hinfinite.mp h.1⟩,
    fun h => ⟨hinfinite.mpr h.2, hfinite.mpr h.1⟩⟩

/-- At narrow modulus zero, the older idele-theoretic prime-to condition on
a principal idele agrees with the public generator congruence. -/
theorem principalIdele_mem_narrowPrimeTo_iff_isRayCongruent
    (K : Type u) [Field K] [NumberField K] (x : Kˣ) :
    IdeleGroup.principalIdele K x ∈
        RayClass.idelePrimeToModulusSubgroup
          (RayClass.Modulus.narrowOfFinite (0 : RayClass.FiniteModulus K)) ↔
      IsRayCongruent (narrowRayClassModulus K) x := by
  change IdeleGroup.principalIdele K x ∈
      RayClass.idelePrimeToModulusSubgroup
        (rayClassModulusToOriginal K (narrowRayClassModulus K)) ↔
      IsRayCongruent (narrowRayClassModulus K) x
  exact principalIdele_mem_primeTo_iff_isRayCongruent K
    (narrowRayClassModulus K) x

/-- The public ray-principal subgroup equals the existing ideal-theoretic
ray-principal subgroup for every finite and infinite modulus. -/
theorem rayPrincipalIdealSubgroup_eq
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    rayPrincipalIdealSubgroupInPrimeTo m =
      RayClass.principalRayIdealSubgroup
        (rayClassModulusToOriginal K m) := by
  classical
  let m' := rayClassModulusToOriginal K m
  let P := rayClassPrimeToIdeals m
  let T : Subgroup (NumberFieldFractionalIdealGroup K) :=
    Subgroup.map P.subtype (RayClass.principalRayIdealSubgroup m')
  have hCarrier :
      {I : NumberFieldFractionalIdealGroup K |
        ∃ x : Kˣ,
          IsRayCongruent m x ∧
            toPrincipalIdeal (𝓞 K) K x = I} = (T : Set _) := by
    ext I
    constructor
    · rintro ⟨x, hx, hIx⟩
      have hi : IdeleGroup.principalIdele K x ∈
          RayClass.idelePrimeToModulusSubgroup m' :=
        (principalIdele_mem_primeTo_iff_isRayCongruent K m x).2 hx
      have hI : I ∈ P := by
        change I ∈ RayClass.primeToModulusIdeals m'
        rw [← hIx, ← IdeleGroup.fractionalIdeal_principalIdele]
        exact RayClass.fractionalIdeal_mem_primeToModulusIdeals
          m' (IdeleGroup.principalIdele K x) hi
      let J : P := ⟨I, hI⟩
      have hJ : J ∈ RayClass.principalRayIdealSubgroup m' :=
        (RayClass.mem_principalRayIdealSubgroup_iff m' J).2
          ⟨x, hi, hIx⟩
      exact ⟨J, hJ, rfl⟩
    · rintro ⟨J, hJ, hIJ⟩
      obtain ⟨x, hx, hEq⟩ :=
        (RayClass.mem_principalRayIdealSubgroup_iff m' J).1 hJ
      exact ⟨x,
        (principalIdele_mem_primeTo_iff_isRayCongruent K m x).1 hx,
        hEq.trans hIJ⟩
  have hUnrestricted : rayPrincipalIdealSubgroup m = T := by
    unfold rayPrincipalIdealSubgroup
    rw [hCarrier, Subgroup.closure_eq]
  apply Subgroup.ext
  intro I
  change (I : NumberFieldFractionalIdealGroup K) ∈
      rayPrincipalIdealSubgroup m ↔
    I ∈ RayClass.principalRayIdealSubgroup m'
  rw [hUnrestricted]
  constructor
  · rintro ⟨J, hJ, hIJ⟩
    have hJI : J = I := Subtype.ext hIJ
    exact hJI ▸ hJ
  · intro hI
    exact ⟨I, hI, rfl⟩

/-- The zero-finite-part narrow case of the general principal-ideal
comparison. -/
theorem narrowRayPrincipalIdealSubgroup_eq
    (K : Type u) [Field K] [NumberField K] :
    rayPrincipalIdealSubgroupInPrimeTo (narrowRayClassModulus K) =
      RayClass.principalRayIdealSubgroup
        (RayClass.Modulus.narrowOfFinite (0 : RayClass.FiniteModulus K)) := by
  change rayPrincipalIdealSubgroupInPrimeTo (narrowRayClassModulus K) =
    RayClass.principalRayIdealSubgroup
      (rayClassModulusToOriginal K (narrowRayClassModulus K))
  exact rayPrincipalIdealSubgroup_eq K (narrowRayClassModulus K)

/-- The public ideal-theoretic ray class group is the existing ideal ray
class group for the same modulus. -/
noncomputable def rayClassGroupEquivOriginal
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    RayClassGroup m ≃*
      RayClass.IdealRayClassGroup (rayClassModulusToOriginal K m) := by
  let G := RayClass.primeToModulusIdeals (rayClassModulusToOriginal K m)
  let M : Subgroup G := rayPrincipalIdealSubgroupInPrimeTo m
  let N : Subgroup G :=
    RayClass.principalRayIdealSubgroup (rayClassModulusToOriginal K m)
  have hMN : M = N := rayPrincipalIdealSubgroup_eq K m
  let hComm : IsMulCommutative G :=
    IsMulCommutative.of_comm (fun a b => Subtype.ext (mul_comm a.1 b.1))
  have hM : M.Normal := @Subgroup.normal_of_isMulCommutative G _ hComm M
  have hN : N.Normal := @Subgroup.normal_of_isMulCommutative G _ hComm N
  exact @QuotientGroup.quotientMulEquivOfEq G _ M N hM hN hMN

/-- The comparison preserves the class of each prime away from the
modulus. -/
theorem rayClassGroupEquivOriginal_prime
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    rayClassGroupEquivOriginal K m (rayClassOfFinitePrime m v hv) =
      QuotientGroup.mk'
        (RayClass.principalRayIdealSubgroup (rayClassModulusToOriginal K m))
        (RayClass.primeToModulusIdeal
          (rayClassModulusToOriginal K m) v hv) := by
  let G := RayClass.primeToModulusIdeals (rayClassModulusToOriginal K m)
  let M : Subgroup G := rayPrincipalIdealSubgroupInPrimeTo m
  let N : Subgroup G :=
    RayClass.principalRayIdealSubgroup (rayClassModulusToOriginal K m)
  have hMN : M = N := rayPrincipalIdealSubgroup_eq K m
  let hComm : IsMulCommutative G :=
    IsMulCommutative.of_comm (fun a b => Subtype.ext (mul_comm a.1 b.1))
  have hM : M.Normal := @Subgroup.normal_of_isMulCommutative G _ hComm M
  have hN : N.Normal := @Subgroup.normal_of_isMulCommutative G _ hComm N
  change (@QuotientGroup.quotientMulEquivOfEq G _ M N hM hN hMN)
      (QuotientGroup.mk' M
        (⟨finitePrimeFractionalIdeal v, by
          intro w hw
          exact FractionalIdeal.count_maximal_coprime K w
            (fun h => (h ▸ hv) hw)⟩ : G)) =
      QuotientGroup.mk' N
        (RayClass.primeToModulusIdeal
          (rayClassModulusToOriginal K m) v hv)
  rfl

/-- Compare the public ideal ray class group directly with the original
idèle-class ray class group.  This is the composite of the ideal comparison
above and the original idelic-to-ideal equivalence. -/
noncomputable def rayClassGroupEquivOriginalIdele
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    RayClassGroup m ≃*
      RayClass.RayClassGroup (rayClassModulusToOriginal K m) :=
  (rayClassGroupEquivOriginal K m).trans
    (RayClass.rayClassGroupEquivIdealRayClassGroup
      (rayClassModulusToOriginal K m)).symm

/-- A public prime ray class corresponds to the original normalized prime
idèle class, with the same finite and infinite modulus. -/
theorem rayClassGroupEquivOriginalIdele_prime
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    rayClassGroupEquivOriginalIdele K m (rayClassOfFinitePrime m v hv) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup (rayClassModulusToOriginal K m))
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v)) := by
  let m' := rayClassModulusToOriginal K m
  have hv' : v ∉ m'.finitePart.support := hv
  let a : RayClass.idelePrimeToModulusSubgroup m' :=
    ⟨IdeleGroup.finitePrimeIdele v,
      GlobalClassFieldTheory.GlobalClassFields.finitePrimeIdele_mem_idelePrimeToModulusSubgroup
        m' v hv'⟩
  let e := RayClass.rayClassGroupEquivIdealRayClassGroup m'
  apply e.injective
  calc
    e (rayClassGroupEquivOriginalIdele K m (rayClassOfFinitePrime m v hv)) =
        rayClassGroupEquivOriginal K m (rayClassOfFinitePrime m v hv) := by
      change e (e.symm (rayClassGroupEquivOriginal K m
        (rayClassOfFinitePrime m v hv))) = _
      exact e.apply_symm_apply _
    _ = QuotientGroup.mk'
          (RayClass.principalRayIdealSubgroup m')
          (RayClass.primeToModulusIdeal m' v hv) :=
      rayClassGroupEquivOriginal_prime K m v hv
    _ = RayClass.idealRayProjection m' a := by
      change QuotientGroup.mk'
          (RayClass.principalRayIdealSubgroup m')
          (RayClass.primeToModulusIdeal m' v hv') =
        RayClass.idealRayProjection m'
          ⟨IdeleGroup.finitePrimeIdele v,
            GlobalClassFieldTheory.GlobalClassFields.finitePrimeIdele_mem_idelePrimeToModulusSubgroup
              m' v hv'⟩
      exact (GlobalClassFieldTheory.GlobalClassFields.idealRayProjection_finitePrimeIdele
        m' v hv').symm
    _ = e (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m')
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) (a : IdeleGroup K))) := by
      exact (GlobalClassFieldTheory.GlobalClassFields.rayClassGroupEquivIdealRayClassGroup_mk_primeTo
        m' a).symm

/-- The public ideal-theoretic narrow ray class group agrees with the
existing narrow class group used by global class field theory. -/
noncomputable def narrowRayClassGroupEquivNarrowClassGroup
    (K : Type) [Field K] [NumberField K] :
    RayClassGroup (narrowRayClassModulus K) ≃*
      RayClass.NarrowClassGroup K := by
  let m : RayClass.Modulus K := RayClass.Modulus.narrowOfFinite 0
  let e₀ : RayClassGroup (narrowRayClassModulus K) ≃*
      RayClass.IdealRayClassGroup m := by
    exact rayClassGroupEquivOriginal K (narrowRayClassModulus K)
  exact e₀.trans
    ((RayClass.rayClassGroupEquivIdealRayClassGroup m).symm.trans
      (RayClass.rayClassGroupNarrowZeroEquivNarrowClassGroup (K := K)))

/-- The norm subgroup of the selected ray class field is the ray
congruence subgroup. -/
theorem rayClassField_normSubgroup
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    (_root_.ideleClassNorm K
      (GlobalClassFieldTheory.GlobalClassFields.rayClassField K m)).range =
      RayClass.Modulus.congruenceSubgroup m :=
  GlobalClassFieldTheory.GlobalClassFields.rayClassField_ideleClassNorm_range_over_original m

/-- Any finite abelian extension whose norm group contains the ray
congruence subgroup is unramified outside that modulus. -/
theorem unramifiedOutsideModulus_of_definingModulus
    (K E : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (m : RayClassModulus K)
    (hm : RayClass.Modulus.congruenceSubgroup
        (rayClassModulusToOriginal K m) ≤
          (_root_.ideleClassNorm K E).range) :
    IsUnramifiedOutsideModulus K E m := by
  classical
  let m' := rayClassModulusToOriginal K m
  let H :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
      (K := K) (L := E)
  have hDefining : GlobalClassFieldTheory.GlobalClassFields.IsDefiningModulus H.1 m' := by
    change m'.congruenceSubgroup ≤ (_root_.ideleClassNorm K E).range
    exact hm
  have hfinite := H.narrowFiniteConductor_le hDefining
  have hinfinite := H.fullConductorInfinitePart_subset_of_isDefiningModulus hDefining
  have hfiniteSupport :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_narrowFiniteConductor_support_eq_ramifiedBaseFinitePlaces
      (K := K) (L := E)
  have hinfiniteSupport :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormFullConductor_infinitePart_eq_realRamificationLocus
      (K := K) (L := E)
  constructor
  · intro v hv Q hQ hlie
    by_contra hram
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have hunder := hlie.over
      rw [hbot, Ideal.under_bot] at hunder
      exact v.ne_bot hunder
    let w : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ, hQne⟩
    have hvram : v ∈ _root_.ramifiedBaseFinitePlaces (K := K) (L := E) := by
      rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
      exact ⟨w, hlie, hram⟩
    have hvcond : v ∈
        (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
          (K := K) (L := E)).support := by
      rw [hfiniteSupport]
      exact hvram
    apply hv
    change v ∈ m'.finitePart.support
    exact (Finsupp.support_mono hfinite) hvcond
  · intro v hv hnot
    by_contra hram
    have hvcond : (⟨v, hv⟩ : RayClass.RealPlace K) ∈
        H.fullConductorInfinitePart := by
      change (⟨v, hv⟩ : RayClass.RealPlace K) ∈ H.fullConductor.infinitePart
      rw [hinfiniteSupport]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hram⟩
    exact hnot (hinfinite hvcond)

/-- The selected ray class field is unramified away from the finite and real
places selected by the public modulus. -/
theorem rayClassField_unramifiedOutsideModulus
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    IsUnramifiedOutsideModulus K
      (GlobalClassFieldTheory.GlobalClassFields.rayClassField K
        (rayClassModulusToOriginal K m)) m := by
  let m' := rayClassModulusToOriginal K m
  let E := GlobalClassFieldTheory.GlobalClassFields.rayClassField K m'
  have hnorm : (_root_.ideleClassNorm K E).range = m'.congruenceSubgroup :=
    GlobalClassFieldTheory.GlobalClassFields.rayClassField_ideleClassNorm_range_over_original m'
  exact unramifiedOutsideModulus_of_definingModulus K E m (le_of_eq hnorm.symm)

/-- Ray class reciprocity identifies the Galois group of the selected ray
class field with the corresponding ray class group. -/
theorem rayClassField_reciprocity
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    Nonempty
      ((GlobalClassFieldTheory.GlobalClassFields.rayClassField K m ≃ₐ[K]
          GlobalClassFieldTheory.GlobalClassFields.rayClassField K m) ≃*
        RayClass.RayClassGroup m) :=
  ⟨GlobalClassFieldTheory.GlobalClassFields.rayClassFieldGaloisEquivRayClassGroup m⟩

/-- The selected ray class field has degree equal to the order of its ray
class group. -/
theorem rayClassField_degree
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    Module.finrank K
        (GlobalClassFieldTheory.GlobalClassFields.rayClassField K m) =
      Nat.card (RayClass.RayClassGroup m) :=
  GlobalClassFieldTheory.GlobalClassFields.rayClassField_finrank_eq_rayClassGroup_card m

/-- The full conductor is the least modulus whose ray class field contains
the given finite abelian extension. -/
theorem embedsInRayClassField_iff_conductor_le
    {K : Type} [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (m : RayClass.Modulus K) :
    Nonempty
        (L →ₐ[K]
          GlobalClassFieldTheory.GlobalClassFields.rayClassField K m) ↔
      (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
          (K := K) (L := L)).fullConductor ≤ m :=
  GlobalClassFieldTheory.GlobalClassFields.nonempty_algHom_to_rayClassField_iff_fullConductor_le L m

/-- Build the public Frobenius-normalized realization attached to a ray-class subgroup. -/
theorem rayClassSubgroup_existence
    (K : Type) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m)) :
    Nonempty (RayClassSubgroupRealization K m H) := by
  let m' := rayClassModulusToOriginal K m
  let e := rayClassGroupEquivOriginalIdele K m
  let H' : Subgroup (RayClass.RayClassGroup m') := H.map e.toMonoidHom
  let E :=
    GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupSubextension
      (K := K) m' H'
  let artin : RayClassGroup m →* (E ≃ₐ[K] E) :=
    (GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupArtin
      (K := K) m' H').comp e.toMonoidHom
  let hram : IsUnramifiedOutsideModulus K E m :=
    unramifiedOutsideModulus_of_definingModulus K E m
      (GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupSubextension_norm_range
        (K := K) m' H')
  refine ⟨{
    extension := E
    unramifiedOutsideModulus := hram
    artin := artin
    artin_surjective := ?_
    artin_ker := ?_
    artin_frobenius := ?_
  }⟩
  · exact
      (GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupArtin_surjective
        (K := K) m' H').comp e.surjective
  · ext x
    change e x ∈
      (GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupArtin
        (K := K) m' H').ker ↔ x ∈ H
    rw [GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupArtin_ker]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (e.injective hxy) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  · intro v hv w hw
    calc
      artin (rayClassOfFinitePrime m v hv) =
          GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupArtin
            (K := K) m' H'
            (QuotientGroup.mk' m'.congruenceSubgroup
              (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
                (IdeleGroup.finitePrimeIdele v))) := by
        change GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupArtin
          (K := K) m' H'
          (e (rayClassOfFinitePrime m v hv)) = _
        rw [rayClassGroupEquivOriginalIdele_prime K m v hv]
      _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := E) v :=
        GlobalClassFieldTheory.GlobalClassFields.rayClassSubgroupArtin_finitePrimeIdele
          (K := K) m' H' v
      _ = arithmeticFrobeniusAt (K := K) w :=
        arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
          (K := K) (L := E) v w hw (hram.1 v hv w.asIdeal inferInstance hw)

end ClassFieldTheory.GlobalClassFieldComparison

namespace ClassFieldTheory

/-- The concrete full norm conductor is the least public modulus whose ray
class field contains the finite abelian extension. This implementation theorem
uses the original idelic full conductor in its statement. -/
theorem normFullConductor_isAbelianConductor
    (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    IsAbelianConductor K L
      { finitePart :=
          (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
            (K := K) (L := L)).fullConductor.finitePart
        infinitePart :=
          (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
            (K := K) (L := L)).fullConductor.infinitePart } := by
  let H := GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
    (K := K) (L := L)
  let c : RayClassModulus K :=
    { finitePart := H.fullConductor.finitePart
      infinitePart := H.fullConductor.infinitePart }
  intro m
  let m' := GlobalClassFieldComparison.rayClassModulusToOriginal K m
  have hnorm (R : RayClassFieldRealization K m) :
      (_root_.ideleClassNorm K R.extension).range = m'.congruenceSubgroup := by
    let E := R.extension
    let r : RayClassGroup m ≃* (E ≃ₐ[K] E) := R.artinEquiv
    let e : RayClass.RayClassGroup m' ≃* (E ≃ₐ[K] E) :=
      (GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm.trans r
    apply GlobalClassFieldTheory.GlobalClassFields.rayModulus_normSubgroup_eq_of_arithmeticPrimeArtinEquiv
      m' e
    intro v hv
    have hvm : v ∉ m.finitePart.support := hv
    let w₀ := _root_.chosenFinitePlaceExtension (L := E) v
    let w := _root_.finitePlaceExtensionCentre (K := K) (L := E) v w₀
    have hw : w.asIdeal.LiesOver v.asIdeal :=
      _root_.finitePlaceExtensionCentre_liesOver (K := K) (L := E) v w₀
    have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
      (R.unramifiedOutsideModulus.1 v hvm) w.asIdeal inferInstance hw
    calc
      e (QuotientGroup.mk' m'.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele v))) =
          R.artinEquiv (rayClassOfFinitePrime m v hvm) := by
        change R.artinEquiv
          ((GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm
            (QuotientGroup.mk' m'.congruenceSubgroup
              (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
                (IdeleGroup.finitePrimeIdele v)))) = _
        rw [← GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime K m v hvm]
        exact congrArg R.artinEquiv
          ((GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele K m).symm_apply_apply _)
      _ = arithmeticFrobeniusAt (K := K) w :=
        R.artin_frobenius v hvm w hw
      _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := E) v :=
        (GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
          (K := K) (L := E) v w hw hunram).symm
  change EmbedsInRayClassField K L m ↔ c ≤ m
  constructor
  · rintro ⟨R, ⟨f⟩⟩
    have hR := hnorm R
    have hnormLE :
        (_root_.ideleClassNorm K R.extension).range ≤
          (_root_.ideleClassNorm K L).range :=
      GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_range_le_of_algHom
        (K := K) L R.extension f
    have hdef : m'.congruenceSubgroup ≤
        (_root_.ideleClassNorm K L).range := by
      rw [← hR]
      exact hnormLE
    have hc : H.fullConductor ≤ m' :=
      (H.isDefiningModulus_iff_fullConductor_le m').mp hdef
    exact hc
  · intro hc
    obtain ⟨S⟩ := GlobalClassFieldComparison.rayClassSubgroup_existence K m ⊥
    have hinj : Function.Injective S.artin :=
      (MonoidHom.ker_eq_bot_iff S.artin).mp S.artin_ker
    let e : RayClassGroup m ≃* (S.extension ≃ₐ[K] S.extension) :=
      MulEquiv.ofBijective S.artin ⟨hinj, S.artin_surjective⟩
    let R : RayClassFieldRealization K m :=
      { extension := S.extension
        unramifiedOutsideModulus := S.unramifiedOutsideModulus
        artinEquiv := e
        artin_frobenius := by
          intro v hv w hlie
          exact S.artin_frobenius v hv w hlie }
    have hR := hnorm R
    have hc' : H.fullConductor ≤ m' := hc
    have hdef : m'.congruenceSubgroup ≤
        (_root_.ideleClassNorm K L).range :=
      (H.isDefiningModulus_iff_fullConductor_le m').mpr hc'
    have hnormLE :
        (_root_.ideleClassNorm K R.extension).range ≤
          (_root_.ideleClassNorm K L).range := by
      rw [hR]
      exact hdef
    exact ⟨R,
      GlobalClassFieldTheory.GlobalClassFields.finiteAbelianExtension_nonempty_algHom_of_normRange_le
        (K := K) L R.extension hnormLE⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldDegree
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Degree of the big Hilbert class field

The degree of any extension satisfying the intrinsic big-Hilbert-class-field
property is the order of the narrow ray class group.  The latter is the ray
class group for the modulus containing every real place and no finite prime.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- The big Hilbert class field has degree equal to the narrow class number. -/
theorem bigHilbertClassField_degree_eq_narrowClassGroup_card
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    Module.finrank K E =
      Nat.card (RayClassGroup (narrowRayClassModulus K)) := by
  calc
    Module.finrank K E = Nat.card (RayClass.NarrowClassGroup K) :=
      GlobalClassFieldComparison.bigHilbertClassField_degree_eq_narrowClassGroup_card_of_isBig K E hE
    _ = Nat.card (RayClassGroup (narrowRayClassModulus K)) :=
      (Nat.card_congr
        (GlobalClassFieldComparison.narrowRayClassGroupEquivNarrowClassGroup K).toEquiv).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassFieldMathlibArtin
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Arithmetic Artin reciprocity for any big Hilbert class field

The maximal finite-prime-unramified abelian extension has the same idèle-class
norm subgroup as the selected big Hilbert class field.  Arithmetic global
reciprocity therefore gives its narrow-class-group Artin isomorphism.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

variable {K : Type} [Field K] [NumberField K]

local instance bigHilbertArtinIdeleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- An intrinsic big Hilbert class field is equivalent over `K` to the
selected realization. -/
noncomputable def bigHilbertClassFieldEquivOfIsBig
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    E ≃ₐ[K] GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K := by
  let H := GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K
  let f := Classical.choice
    (GlobalClassFieldTheory.GlobalClassFields.finiteUnramifiedAbelianExtension_nonempty_algHom_bigHilbertClassField
      K E ((isUnramifiedAtFinitePlaces_iff_original K E).mp hE.1))
  have hdim : Module.finrank K E = Module.finrank K H :=
    (GlobalClassFieldComparison.bigHilbertClassField_degree_eq_narrowClassGroup_card_of_isBig K E hE).trans
      (GlobalClassFieldComparison.bigHilbertClassField_degree_eq_narrowClassGroup_card K).symm
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hdim).mp f.injective
  exact AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩

/-- Every intrinsic big Hilbert class field has the selected field's
idèle-class norm subgroup. -/
theorem bigHilbertClassField_ideleClassNorm_range_of_isBig
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    (_root_.ideleClassNorm K E).range =
      GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldNormSubgroup
        (K := K) := by
  let H := GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField K
  let e : E ≃ₐ[K] H := bigHilbertClassFieldEquivOfIsBig E hE
  calc
    (_root_.ideleClassNorm K E).range =
        (RelativeIdeleGroup.classNorm K E).range :=
      ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := E)
    _ = (RelativeIdeleGroup.classNorm K H).range :=
      (ideleClassNorm_range_algEquiv (K := K) e).symm
    _ = (_root_.ideleClassNorm K H).range :=
      (ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := H)).symm
    _ = _ :=
      GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassField_ideleClassNorm_range_over_original
        (K := K)

/-- The arithmetic Artin isomorphism for an intrinsic big Hilbert class
field, with target the narrow ideal class group. -/
noncomputable def arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_of_isBig
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    (E ≃ₐ[K] E) ≃* RayClass.NarrowClassGroup K := by
  let reciprocity : (E ≃ₐ[K] E) ≃*
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K E).range) :=
    (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv
      K E).toMulEquiv
  let transport :
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K E).range) ≃*
      (IdeleClassGroup K ⧸
        GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldNormSubgroup
          (K := K)) :=
    QuotientGroup.quotientMulEquivOfEq
      (bigHilbertClassField_ideleClassNorm_range_of_isBig E hE)
  let narrow :
      (IdeleClassGroup K ⧸
        GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldNormSubgroup
          (K := K)) ≃* RayClass.NarrowClassGroup K :=
    GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)
  exact (reciprocity.trans transport).trans narrow

/-- The intrinsic arithmetic reciprocity equivalence sends a global
norm-residue symbol to the represented big-Hilbert norm class. -/
theorem arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_globalNormResidue
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E)
    (c : IdeleClassGroup K) :
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_of_isBig E hE
      (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
        K E c) =
      GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldNormSubgroup
            (K := K)) c) := by
  change
    GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)
      (QuotientGroup.quotientMulEquivOfEq
        (bigHilbertClassField_ideleClassNorm_range_of_isBig E hE)
        (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv
          K E
          (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
            K E c))) = _
  have hReciprocity :=
    GlobalClassFieldTheory.Reciprocity.arithmeticGlobalReciprocityContinuousMulEquiv_globalNormResidue
      (K := K) (L := E) c
  calc
    _ = GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)
          (QuotientGroup.quotientMulEquivOfEq
            (bigHilbertClassField_ideleClassNorm_range_of_isBig E hE)
            (QuotientGroup.mk' (_root_.ideleClassNorm K E).range c)) :=
      congrArg
        (fun q =>
          GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)
            (QuotientGroup.quotientMulEquivOfEq
              (bigHilbertClassField_ideleClassNorm_range_of_isBig E hE) q))
        hReciprocity
    _ = _ := rfl

/-- The intrinsic arithmetic Artin symbol of a finite prime is represented
by its one-place prime idèle in the narrow class group. -/
theorem arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_prime
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E)
    (v : HeightOneSpectrum (𝓞 K)) :
    arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_of_isBig E hE
      (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := E) v) =
      QuotientGroup.mk' (RayClass.narrowDenominator (K := K))
        (IdeleGroup.finitePrimeIdele v) := by
  let c : IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
      (IdeleGroup.finitePrimeIdele v)
  have hArtin :
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := E) v =
      GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom
        K E c := by
    rw [GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin]
    exact (DFunLike.congr_fun
      (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
        (K := K) (L := E))
      (IdeleGroup.finitePrimeIdele v)).symm
  rw [hArtin]
  rw [arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroup_globalNormResidue]
  exact GlobalClassFieldTheory.GlobalClassFields.bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
    (IdeleGroup.finitePrimeIdele v)

/-- The public narrow ideal ray class of a finite prime is its normalized
one-place prime idèle class. -/
theorem narrowRayClassGroupEquivNarrowClassGroup_prime
    (v : HeightOneSpectrum (𝓞 K)) :
    narrowRayClassGroupEquivNarrowClassGroup K
      (narrowRayClassOfFinitePrime v) =
      QuotientGroup.mk' (RayClass.narrowDenominator (K := K))
        (IdeleGroup.finitePrimeIdele v) := by
  change (RayClass.rayClassGroupNarrowZeroEquivNarrowClassGroup (K := K))
    (rayClassGroupEquivOriginalIdele K (narrowRayClassModulus K)
      (narrowRayClassOfFinitePrime v)) = _
  rw [narrowRayClassOfFinitePrime,
    rayClassGroupEquivOriginalIdele_prime]
  rfl

end ClassFieldTheory.GlobalClassFieldComparison

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayArtinModulusProjection
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Naturality of ray Artin maps under reduction of the modulus

An embedding between two realizations of ray class fields intertwines the
Artin action with the canonical projection of ray class groups.  The
statement uses only Mathlib and public Definitions vocabulary; the idelic
implementation appears only in the proof.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

 local instance rayArtinModulusProjection_rayClassGroupCommGroup
    {K : Type} [Field K] [NumberField K]
    (m : RayClassModulus K) : CommGroup (RayClassGroup m) :=
  { (inferInstance : Group (RayClassGroup m)) with mul_comm := mul_comm' }

private theorem rayArtin_prime_eq_arithmeticPrimeArtin
    {K : Type} [Field K] [NumberField K]
    {m : RayClassModulus K} (R : RayClassFieldRealization K m)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    R.rayArtin (rayClassOfFinitePrime m v hv) =
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := R.extension) v := by
  let w₀ := _root_.chosenFinitePlaceExtension (L := R.extension) v
  let w := _root_.finitePlaceExtensionCentre (K := K) (L := R.extension) v w₀
  have hw : w.asIdeal.LiesOver v.asIdeal :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := R.extension) v w₀
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    (R.unramifiedOutsideModulus.1 v hv) w.asIdeal inferInstance hw
  calc
    R.rayArtin (rayClassOfFinitePrime m v hv) =
        arithmeticFrobeniusAt (K := K) w := R.artin_frobenius v hv w hw
    _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := R.extension) v :=
      (GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := R.extension) v w hw hunram).symm

private theorem arithmeticPrimeArtin_restrict_tower
    {K E L : Type}
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Field L] [NumberField L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    AlgEquiv.restrictNormalHom E
        (GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := E) v := by
  open GlobalClassFieldTheory.GlobalClassFields in
  rw [arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := L) v,
    arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := E) v, map_inv]
  simpa only [GlobalClassFieldTheory.GlobalClassFields.finitePlacePrimeArtin,
    MonoidHom.comp_apply] using
    congrArg Inv.inv
      (DFunLike.congr_fun
        (GlobalClassFieldTheory.Reciprocity.globalArtinMonoidHom_restrict_tower
          (K := K) (L := L) (E := E))
        (IdeleGroup.finitePrimeIdele v))

private theorem rayClassGroup_hom_ext_of_prime
    {K : Type} [Field K] [NumberField K]
    {G : Type} [CommGroup G]
    (n : RayClassModulus K)
    (f g : RayClassGroup n →* G)
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ n.finitePart.support),
        f (rayClassOfFinitePrime n v hv) =
          g (rayClassOfFinitePrime n v hv)) :
    f = g := by
  let n' := GlobalClassFieldComparison.rayClassModulusToOriginal K n
  let e := GlobalClassFieldComparison.rayClassGroupEquivOriginal K n
  let ι : RayClass.primeToModulusIdeals n' →* RayClassGroup n :=
    e.symm.toMonoidHom.comp
      (QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n'))
  have hιprime (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ n.finitePart.support) :
      ι (RayClass.primeToModulusIdeal n' v hv) =
        rayClassOfFinitePrime n v hv := by
    apply e.injective
    calc
      e (ι (RayClass.primeToModulusIdeal n' v hv)) =
          QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n')
            (RayClass.primeToModulusIdeal n' v hv) := by
        change e (e.symm
          (QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n')
            (RayClass.primeToModulusIdeal n' v hv))) = _
        exact e.apply_symm_apply _
      _ = e (rayClassOfFinitePrime n v hv) :=
        (GlobalClassFieldComparison.rayClassGroupEquivOriginal_prime
          K n v hv).symm
  have hι : Function.Surjective ι := by
    intro q
    obtain ⟨I, hI⟩ :=
      QuotientGroup.mk'_surjective
        (RayClass.principalRayIdealSubgroup n') (e q)
    refine ⟨I, ?_⟩
    apply e.injective
    change e (e.symm
      (QuotientGroup.mk' (RayClass.principalRayIdealSubgroup n') I)) = e q
    rw [e.apply_symm_apply]
    exact hI
  have hcomp : f.comp ι = g.comp ι := by
    refine RayClass.primeToModulusIdeals_hom_ext
      (G := G) n' (f.comp ι) (g.comp ι) ?_
    intro v hv
    change f (ι (RayClass.primeToModulusIdeal n' v hv)) =
      g (ι (RayClass.primeToModulusIdeal n' v hv))
    rw [hιprime v hv]
    exact hprime v hv
  apply MonoidHom.ext
  intro q
  obtain ⟨I, rfl⟩ := hι q
  exact congrArg
    (fun h : RayClass.primeToModulusIdeals n' →* G => h I) hcomp

/-- Artin reciprocity commutes with reduction of the modulus along any
embedding of the corresponding ray class field realizations. -/
theorem rayArtin_modulusProjection
    {K : Type} [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n)
    (Rm : RayClassFieldRealization K m)
    (Rn : RayClassFieldRealization K n)
    (f : Rm.extension →ₐ[K] Rn.extension)
    (x : RayClassGroup n) (y : Rm.extension) :
    Rn.rayArtin x (f y) =
      f (Rm.rayArtin (rayClassIdealModulusProjection K hmn x) y) := by
  let : Algebra Rm.extension Rn.extension := f.toRingHom.toAlgebra
  let : IsScalarTower K Rm.extension Rn.extension :=
    IsScalarTower.of_algebraMap_eq fun z => (f.commutes z).symm
  let : CommGroup (Rm.extension ≃ₐ[K] Rm.extension) :=
    { (inferInstance : Group (Rm.extension ≃ₐ[K] Rm.extension)) with
      mul_comm := mul_comm' }
  have hnat :
      (AlgEquiv.restrictNormalHom Rm.extension).comp Rn.rayArtin =
        Rm.rayArtin.comp (rayClassIdealModulusProjection K hmn) := by
    apply rayClassGroup_hom_ext_of_prime n
    intro v hvn
    have hvm : v ∉ m.finitePart.support := by
      intro hv
      exact hvn (Finsupp.support_mono hmn.1 hv)
    change AlgEquiv.restrictNormalHom Rm.extension
      (Rn.rayArtin (rayClassOfFinitePrime n v hvn)) =
      Rm.rayArtin
        (rayClassIdealModulusProjection K hmn
          (rayClassOfFinitePrime n v hvn))
    rw [rayClassIdealModulusProjection_prime K hmn v hvn,
      rayArtin_prime_eq_arithmeticPrimeArtin Rn v hvn,
      rayArtin_prime_eq_arithmeticPrimeArtin Rm v hvm]
    exact arithmeticPrimeArtin_restrict_tower v
  have hx := DFunLike.congr_fun hnat x
  change AlgEquiv.restrictNormalHom Rm.extension (Rn.rayArtin x) =
    Rm.rayArtin (rayClassIdealModulusProjection K hmn x) at hx
  have hy := congrArg (fun σ : Rm.extension ≃ₐ[K] Rm.extension => f (σ y)) hx
  exact (AlgEquiv.restrictNormal_commutes (Rn.rayArtin x) Rm.extension y).symm.trans hy

end ClassFieldTheory

end

end
