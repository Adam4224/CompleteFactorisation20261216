-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0238
public import DZ436.P0219
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.GroupTheory.Commensurable

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.HilbertSymbolCompletionNaturality
section






open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.RepresentationTheory.KPHilbertNormalization.LocalComparison
noncomputable section
set_option autoImplicit false

open Polynomial KummerTheory

private theorem kummer_splits (K : Type) [Field K] (n : ℕ+)
    (hn : (n : K) ≠ 0) (hm : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    IsSplittingField K (chosenSimpleKummerExtension K n hn b)
      (X ^ (n : ℕ) - C (b : K)) := by
  let E := chosenSimpleKummerExtension K n hn b
  let β : E := chosenSimpleKummerRootUnit K n hn b
  letI : FiniteDimensional K E := chosenSimpleKummerExtension_finiteDimensional K n hn b
  have hp : β ^ (n : ℕ) = algebraMap K E (b : K) :=
    congrArg Units.val (chosenSimpleKummerRootUnit_pow K n hn b)
  obtain ⟨ζ, hζ⟩ := hm
  constructor
  · simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (((mem_primitiveRoots n.pos).1 hζ).map_of_injective (algebraMap K E).injective) hp
  · apply top_unique
    have ht : Algebra.adjoin K {β} = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff).mp
        (chosenSimpleKummerExtension_adjoin_root_eq_top K n hn b)
    rw [← ht]
    apply Algebra.adjoin_mono
    intro x hx
    have hx' : x = β := Set.mem_singleton_iff.mp hx
    subst x
    apply Polynomial.mem_rootSet.mpr
    constructor
    · exact Polynomial.X_pow_sub_C_ne_zero n.pos _
    · simpa only [Polynomial.aeval_sub, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, sub_eq_zero] using hp

private theorem kummer_equiv (K K' : Type) [Field K] [Field K']
    (e : K ≃+* K') (n : ℕ+) (hn : (n : K) ≠ 0) (hn' : (n : K') ≠ 0)
    (hm : (primitiveRoots (n : ℕ) K).Nonempty)
    (hm' : (primitiveRoots (n : ℕ) K').Nonempty) (b : Kˣ) :
    ∃ eL : chosenSimpleKummerExtension K n hn b ≃+*
        chosenSimpleKummerExtension K' n hn' (Units.mapEquiv e.toMulEquiv b),
      ∀ x : K, eL (algebraMap K _ x) = algebraMap K' _ (e x) := by
  let E := chosenSimpleKummerExtension K n hn b
  let b' : K'ˣ := Units.mapEquiv e.toMulEquiv b
  let E' := chosenSimpleKummerExtension K' n hn' b'
  letI : Algebra K E' := ((algebraMap K' E').comp e.toRingHom).toAlgebra
  letI : IsSplittingField K E (X ^ (n : ℕ) - C (b : K)) := kummer_splits K n hn hm b
  let β' : E' := chosenSimpleKummerRootUnit K' n hn' b'
  have hp' : β' ^ (n : ℕ) = algebraMap K E' (b : K) := by
    exact congrArg Units.val (chosenSimpleKummerRootUnit_pow K' n hn' b')
  have hs : ((X ^ (n : ℕ) - C (b : K)).map (algebraMap K E')).Splits := by
    obtain ⟨ζ, hζ⟩ := hm
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (((mem_primitiveRoots n.pos).1 hζ).map_of_injective (algebraMap K E').injective) hp'
  let f : E →ₐ[K] E' := IsSplittingField.lift E (X ^ (n : ℕ) - C (b : K)) hs
  let β : E := chosenSimpleKummerRootUnit K n hn b
  have hpow : (f β) ^ (n : ℕ) = algebraMap K' E' (b' : K') := by
    rw [← map_pow]
    have hp : β ^ (n : ℕ) = algebraMap K E (b : K) :=
      congrArg Units.val (chosenSimpleKummerRootUnit_pow K n hn b)
    rw [hp, f.commutes]
    rfl
  have hgen : IntermediateField.adjoin K' {f β} = ⊤ :=
    LocalClassFieldTheory.Kummer.adjoin_root_eq_top_of_pow_eq K' n hn' hm' b' (f β) hpow
  let R : IntermediateField K' E' :=
    { __ := f.toRingHom.fieldRange
      algebraMap_mem' := fun x => by
        refine ⟨algebraMap K E (e.symm x), ?_⟩
        change f (algebraMap K E (e.symm x)) = algebraMap K' E' x
        rw [f.commutes]
        change algebraMap K' E' (e (e.symm x)) = algebraMap K' E' x
        rw [e.apply_symm_apply] }
  have htop : R = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = f β := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨β, rfl⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ R := htop ▸ IntermediateField.mem_top
    exact hy
  exact ⟨RingEquiv.ofBijective f.toRingHom ⟨f.injective, hsurj⟩, fun x => f.commutes x⟩
private theorem hilbert_natural (K K' : Type) [Field K] [Field K']
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    (e : K ≃+* K') (he : LocalClassFieldTheory.SemilinearValuationCompatible K K' e)
    (n : ℕ+) (hn : (n : K) ≠ 0) (hn' : (n : K') ≠ 0)
    (hm : (primitiveRoots (n : ℕ) K).Nonempty)
    (hm' : (primitiveRoots (n : ℕ) K').Nonempty) (a b : Kˣ) :
    ClassFieldTheory.rootsOfUnityEquivOfRingEquiv e n hm
        (ClassFieldTheory.localHilbertPairing K n hn hm
          (ClassFieldTheory.powerClass K n a) (ClassFieldTheory.powerClass K n b)) =
      ClassFieldTheory.localHilbertPairing K' n hn' hm'
          (ClassFieldTheory.powerClass K' n (Units.mapEquiv e.toMulEquiv a))
          (ClassFieldTheory.powerClass K' n (Units.mapEquiv e.toMulEquiv b)) := by
  let E := chosenSimpleKummerExtension K n hn b
  let a' : K'ˣ := Units.mapEquiv e.toMulEquiv a
  let b' : K'ˣ := Units.mapEquiv e.toMulEquiv b
  let E' := chosenSimpleKummerExtension K' n hn' b'
  letI : FiniteDimensional K E := chosenSimpleKummerExtension_finiteDimensional K n hn b
  letI : IsAbelianGalois K E := chosenSimpleKummerExtension_isAbelianGalois K n hn hm b
  letI : FiniteDimensional K' E' := chosenSimpleKummerExtension_finiteDimensional K' n hn' b'
  letI : IsAbelianGalois K' E' := chosenSimpleKummerExtension_isAbelianGalois K' n hn' hm' b'
  obtain ⟨eL, hc⟩ := kummer_equiv K K' e n hn hn' hm hm' b
  let β : Eˣ := chosenSimpleKummerRootUnit K n hn b
  let β' : E'ˣ := Units.mapEquiv eL.toMulEquiv β
  have hp : β' ^ (n : ℕ) = Units.map (algebraMap K' E').toMonoidHom b' := by
    apply Units.ext
    change (eL (β : E)) ^ (n : ℕ) = algebraMap K' E' (e (b : K))
    rw [← map_pow]
    have hp0 : (β : E) ^ (n : ℕ) = algebraMap K E (b : K) :=
      congrArg Units.val (chosenSimpleKummerRootUnit_pow K n hn b)
    rw [hp0, hc]
  have h1 := congrArg Units.val (ClassFieldTheory.localHilbertPairing_artin_rootQuotient K n hn hm b a)
  have h2 := congrArg Units.val
    (ClassFieldTheory.localHilbertPairing_artin_rootQuotient_of_same_pow K' n hn' hm' b' a' β' hp)
  let s := ClassFieldTheory.localHilbertPairing K n hn hm
    (ClassFieldTheory.powerClass K n a) (ClassFieldTheory.powerClass K n b)
  let t := ClassFieldTheory.localHilbertPairing K' n hn' hm'
    (ClassFieldTheory.powerClass K' n a') (ClassFieldTheory.powerClass K' n b')
  change algebraMap K E (s : Kˣ) =
    (LocalClassFieldTheory.abelianLocalArtinMonoidHom K E a (β : E)) / (β : E) at h1
  simp only [rootQuotient, AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map] at h2
  change algebraMap K' E' (t : K'ˣ) =
    (LocalClassFieldTheory.abelianLocalArtinMonoidHom K' E' a' (β' : E')) / (β' : E') at h2
  apply Subtype.ext
  apply Units.ext
  change e (s : Kˣ) = (t : K'ˣ)
  apply (algebraMap K' E').injective
  rw [← hc, h1, map_div₀]
  rw [LocalClassFieldTheory.abelianLocalArtinMonoidHom_semilinear_action
    K K' E E' e eL hc he a (β : E)]
  exact h2.symm

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F v
local instance : IsNonarchimedeanLocalField (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v

theorem finite_family_eq_local (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (hmuLocal : (primitiveRoots (n : ℕ) (v.adicCompletion F)).Nonempty)
    (a b : (v.adicCompletion F)ˣ) :
    ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F n hmu v
      (ClassFieldTheory.powerClass (v.adicCompletion F) n a)
      (ClassFieldTheory.powerClass (v.adicCompletion F) n b) =
    ClassFieldTheory.localHilbertPairing (v.adicCompletion F) n
      (Nat.cast_ne_zero.mpr n.ne_zero) hmuLocal
      (ClassFieldTheory.powerClass (v.adicCompletion F) n a)
      (ClassFieldTheory.powerClass (v.adicCompletion F) n b) := by
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  letI : ValuativeRel C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  letI : CharZero C := charZero_of_injective_algebraMap (algebraMap F C).injective
  have hnC : ((n : ℕ) : C) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hmuC : (primitiveRoots (n : ℕ) C).Nonempty := by
    obtain ⟨ζ, hζ⟩ := hmu
    exact ⟨algebraMap F C ζ,
      (mem_primitiveRoots n.pos).2
        (((mem_primitiveRoots n.pos).1 hζ).map_of_injective
          (algebraMap F C).injective)⟩
  let e : C ≃+* v.adicCompletion F :=
    (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let eu := Units.mapEquiv e.toMulEquiv
  change ClassFieldTheory.hilbertPairingOfRingEquiv e n hmuC
    (ClassFieldTheory.localHilbertPairing C n hnC hmuC)
    (ClassFieldTheory.powerClass (v.adicCompletion F) n a)
    (ClassFieldTheory.powerClass (v.adicCompletion F) n b) = _
  rw [ClassFieldTheory.hilbertPairingOfRingEquiv_apply,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass]
  have h := hilbert_natural C (v.adicCompletion F) e
    (finitePlaceCompletion_semilinearValuationCompatible F v)
    n hnC (Nat.cast_ne_zero.mpr n.ne_zero) hmuC hmuLocal (eu.symm a) (eu.symm b)
  simpa only [eu, MulEquiv.apply_symm_apply] using h

end
end DedekindZetaZeroFree.RepresentationTheory.KPHilbertNormalization.LocalComparison

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.ArithmeticTamePairing
section






open scoped Classical ValuativeRel

namespace DedekindZetaZeroFree.RepresentationTheory.KPHilbertNormalization.TamePairing
noncomputable section
set_option autoImplicit false

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem arithmetic_tame_pairing (n : ℕ+)
    (hgood : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (x : Kˣ) (u u' : (ValuativeRel.valuation K).integerˣ) :
    ClassFieldTheory.localHilbertPairing K n
        (LocalClassFieldTheory.Kummer.natCast_ne_zero_of_valuation_eq_one K n hgood)
        hmu
        (ClassFieldTheory.powerClass K n
          (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u))
        (ClassFieldTheory.powerClass K n x) =
      KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
        (LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol K n hgood hmu u ^
          (-LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul x))) ∧
    ClassFieldTheory.localHilbertPairing K n
        (LocalClassFieldTheory.Kummer.natCast_ne_zero_of_valuation_eq_one K n hgood)
        hmu
        (ClassFieldTheory.powerClass K n
          (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u'))
        (ClassFieldTheory.powerClass K n
          (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u)) = 1 := by
  constructor
  · calc
      _ = ClassFieldTheory.localHilbertSymbol K n
          (LocalClassFieldTheory.Kummer.natCast_ne_zero_of_valuation_eq_one K n hgood)
          hmu (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u)
          x := ClassFieldTheory.localHilbertPairing_powerClass K n _ hmu _ _
      _ = _ := congrArg (KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ))
        (LocalClassFieldTheory.Kummer.localHilbertSymbol_tame_formula K n hgood hmu u x)
  · calc
      _ = ClassFieldTheory.localHilbertSymbol K n
          (LocalClassFieldTheory.Kummer.natCast_ne_zero_of_valuation_eq_one K n hgood)
          hmu (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u')
          (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u) :=
        ClassFieldTheory.localHilbertPairing_powerClass K n _ hmu _ _
      _ = 1 := by
        unfold ClassFieldTheory.localHilbertSymbol
        rw [LocalClassFieldTheory.Kummer.localHilbertSymbol_integerUnit_integerUnit_eq_one
          K n hgood hmu u' u, map_one]

end
end DedekindZetaZeroFree.RepresentationTheory.KPHilbertNormalization.TamePairing

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.FinitePlacesAbovePrime
section






set_option autoImplicit false

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain
open scoped NumberField

abbrev FinitePlacesAbove (K : Type*) (L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :=
  {W : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) W = w}

noncomputable def finitePlacesAboveFintype (K : Type*) (L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (w : HeightOneSpectrum (𝓞 K)) :
    Fintype (FinitePlacesAbove K L w) := by
  letI := AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
    (K := K) (L := L) (HeightOneSpectrum.adicAbv K w)
    (RayClass.adicAbv_isNontrivial w)
  exact Fintype.ofEquiv _ (finitePlaceExtensionEquivAbove (K := K) (L := L) w)

noncomputable def finitePlacesAboveRationalPrimeFintype (L : Type*)
    [Field L] [NumberField L] (p : Nat.Primes) :
    Fintype (FinitePlacesAbove ℚ L (Rat.HeightOneSpectrum.primesEquiv.symm p)) :=
  finitePlacesAboveFintype ℚ L (Rat.HeightOneSpectrum.primesEquiv.symm p)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CompletionTraceDecomposition
section






set_option autoImplicit false

noncomputable section

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

theorem adicCompletion_trace_eq_sum
    (K : Type*) (L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (w : HeightOneSpectrum (𝓞 K)) (x : L) :
    letI : Fintype (FinitePlacesAbove K L w) := finitePlacesAboveFintype K L w
    letI : ∀ W : FinitePlacesAbove K L w,
        Algebra (w.adicCompletion K) (W.val.adicCompletion L) :=
      fun W => (finitePlaceAdicCompletionMap K L w W).toAlgebra
    algebraMap K (w.adicCompletion K) (Algebra.trace K L x) =
      ∑ W : FinitePlacesAbove K L w,
        Algebra.trace (w.adicCompletion K) (W.val.adicCompletion L)
          (algebraMap L (W.val.adicCompletion L) x) := by
  letI : Fintype (FinitePlacesAbove K L w) := finitePlacesAboveFintype K L w
  letI : ∀ W : FinitePlacesAbove K L w,
      Algebra (w.adicCompletion K) (W.val.adicCompletion L) :=
    fun W => (finitePlaceAdicCompletionMap K L w W).toAlgebra
  letI : ∀ W : FinitePlacesAbove K L w,
      Module.Finite (w.adicCompletion K) (W.val.adicCompletion L) :=
    fun W => finitePlaceAdicCompletionMap_moduleFinite K L w W
  let eRing := finitePlaceTensorRingEquivAboveAdic (K := K) (L := L) w
  let e : AlgEquiv (w.adicCompletion K) (w.adicCompletion K ⊗[K] L)
      (∀ W : FinitePlacesAbove K L w, W.val.adicCompletion L) :=
    AlgEquiv.ofRingEquiv (R := w.adicCompletion K) (f := eRing) fun a => by
      funext W
      rw [Algebra.TensorProduct.algebraMap_apply,
        finitePlaceTensorRingEquivAboveAdic_tmul, map_one, mul_one,
        Pi.algebraMap_apply, Algebra.algebraMap_self_apply]
      rw [RingHom.algebraMap_toAlgebra]
  have h := ValuationTheory.Completion.baseChange_pi_trace_eq_sum
    (K := K) (A := w.adicCompletion K) (L := L)
    (fun W : FinitePlacesAbove K L w => W.val.adicCompletion L) e x
  rw [h]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [show e (1 ⊗ₜ[K] x) W = algebraMap L (W.val.adicCompletion L) x from
    finitePlaceTensorRingEquivAboveAdic_tmul_one (K := K) (L := L) w W x]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.IntegralCompletionTrace
section






noncomputable section
open scoped NumberField
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations

namespace DedekindZetaZeroFree.PlaceTraceAdapter

private theorem absolute_trace_norm_le_one
    {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : IsNonarchimedean (vK : K → ℝ))
    (hvK0 : vK.IsNontrivial) (a : AbsoluteValueExtension vK L)
    (x : a.1.Completion) (hx : ‖x‖ ≤ 1) :
    letI := AbsoluteValue.completionAlgebra vK a.1 a.2
    ‖Algebra.trace vK.Completion a.1.Completion x‖ ≤ 1 := by
  letI := AbsoluteValue.completionAlgebra vK a.1 a.2
  letI := completionModuleFinite vK hvK0 a
  have hi := isIntegral_over_baseCompletionIntegers_of_mem vK hvK hvK0 a hx
  have ht := Algebra.isIntegral_trace (L := vK.Completion) hi
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff).mp ht
  rw [← hz]
  exact z.property

theorem adic_trace_mem_integers
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    (w : HeightOneSpectrum (𝓞 K))
    (W : {W : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) W = w})
    (x : W.1.adicCompletion L) (hx : x ∈ W.1.adicCompletionIntegers L) :
    letI := (finitePlaceAdicCompletionMap K L w W).toAlgebra
    Algebra.trace (w.adicCompletion K) (W.1.adicCompletion L) x ∈
      w.adicCompletionIntegers K := by
  classical
  obtain ⟨a, rfl⟩ := (finitePlaceExtensionEquivAbove (K := K) (L := L) w).surjective W
  letI : Algebra (w.adicCompletion K)
      ((finitePlaceExtensionCentre (K := K) (L := L) w a).adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L w
      (finitePlaceExtensionEquivAbove (K := K) (L := L) w a)).toAlgebra
  change x ∈ (finitePlaceExtensionCentre (K := K) (L := L) w a).adicCompletionIntegers L at hx
  letI := AbsoluteValue.completionAlgebra (HeightOneSpectrum.adicAbv K w) a.1 a.2
  let y := (finitePlaceExtensionAdicCompletionRingEquiv (K := K) (L := L) w a).symm x
  have hxy : finitePlaceExtensionAdicCompletionRingEquiv w a y = x :=
    RingEquiv.apply_symm_apply _ x
  have hy : ‖y‖ ≤ 1 := by
    have h := norm_le_one_of_mem_adicCompletionIntegers _ hx
    rw [← hxy, finitePlaceExtensionAdicCompletionRingEquiv_norm] at h
    apply (Real.rpow_le_rpow_iff (norm_nonneg y) zero_le_one
      (finitePlaceExtensionExponent_pos (K := K) (L := L) w a)).mp
    simpa only [Real.one_rpow] using h
  have ht := absolute_trace_norm_le_one (HeightOneSpectrum.adicAbv K w)
    (HeightOneSpectrum.isNonarchimedean_adicAbv K w) (RayClass.adicAbv_isNontrivial w)
    a y hy
  have hc := Algebra.trace_eq_of_equiv_equiv
    (relativeFinitePlaceCompletionAlgEquiv w).toRingEquiv
    (finitePlaceExtensionAdicCompletionRingEquiv (K := K) (L := L) w a)
    (by
      apply RingHom.ext
      intro z
      change finitePlaceAdicCompletionMap K L w
        (finitePlaceExtensionEquivAbove (K := K) (L := L) w a)
        (relativeFinitePlaceCompletionAlgEquiv w z) =
        finitePlaceExtensionAdicCompletionRingEquiv w a
          (AbsoluteValue.completionMap (HeightOneSpectrum.adicAbv K w) a.1 a.2 z)
      rw [← finitePlaceExtensionAdicCompletionMap_eq_finitePlaceAdicCompletionMap]
      change finitePlaceExtensionAdicCompletionRingEquiv w a
        (AbsoluteValue.completionMap (HeightOneSpectrum.adicAbv K w) a.1 a.2
          ((relativeFinitePlaceCompletionAlgEquiv w).symm
            ((relativeFinitePlaceCompletionAlgEquiv w) z))) = _
      rw [AlgEquiv.symm_apply_apply]) y
  rw [hxy] at hc
  apply mem_adicCompletionIntegers_of_norm_le_one
  have hn := relativeFinitePlaceCompletionAlgEquiv_symm_norm w
    (Algebra.trace (w.adicCompletion K)
      ((finitePlaceExtensionCentre (K := K) (L := L) w a).adicCompletion L) x)
  change Algebra.trace (HeightOneSpectrum.adicAbv K w).Completion a.1.Completion y =
    (relativeFinitePlaceCompletionAlgEquiv w).symm
      (Algebra.trace (w.adicCompletion K)
        ((finitePlaceExtensionCentre (K := K) (L := L) w a).adicCompletion L) x) at hc
  rw [← hc] at hn
  exact hn ▸ ht

end DedekindZetaZeroFree.PlaceTraceAdapter

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceBaseChange.CompletionTraceComparison
section






noncomputable section
open scoped NumberField ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField

namespace DedekindZetaZeroFree.PlaceTraceAdapter

variable (F : Type) [Field F] [NumberField F]

def rationalPlace (v : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 ℚ) :=
  finitePlaceBelow (K := ℚ) v

def prime (v : HeightOneSpectrum (𝓞 F)) : Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv (rationalPlace F v)

instance primeFact (v : HeightOneSpectrum (𝓞 F)) : Fact (prime F v).1.Prime :=
  ⟨(prime F v).2⟩

def completionMap (v : HeightOneSpectrum (𝓞 F)) :
    (rationalPlace F v).adicCompletion ℚ →+* v.adicCompletion F :=
  finitePlaceAdicCompletionMap ℚ F (rationalPlace F v) ⟨v, rfl⟩

def rationalCompletionEquiv (v : HeightOneSpectrum (𝓞 F)) :
    (rationalPlace F v).adicCompletion ℚ ≃+* ℚ_[prime F v] := by
  letI : Algebra ℚ ((rationalPlace F v).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPlace F v)
  exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (rationalPlace F v)).toAlgEquiv.toRingEquiv

def padicMap (v : HeightOneSpectrum (𝓞 F)) :
    ℚ_[prime F v] →+* v.adicCompletion F :=
  (completionMap F v).comp
    (rationalCompletionEquiv F v).symm.toRingHom

instance padicAlgebra (v : HeightOneSpectrum (𝓞 F)) :
    Algebra ℚ_[prime F v] (v.adicCompletion F) :=
  (padicMap F v).toAlgebra

instance padicFiniteDimensional (v : HeightOneSpectrum (𝓞 F)) :
    FiniteDimensional ℚ_[prime F v] (v.adicCompletion F) := by
  let w := rationalPlace F v
  letI : Algebra (w.adicCompletion ℚ) (v.adicCompletion F) :=
    (completionMap F v).toAlgebra
  letI : Module.Finite (w.adicCompletion ℚ) (v.adicCompletion F) :=
    finitePlaceAdicCompletionMap_moduleFinite ℚ F w ⟨v, rfl⟩
  letI : Algebra (w.adicCompletion ℚ) ℚ_[prime F v] :=
    (rationalCompletionEquiv F v).toRingHom.toAlgebra
  letI : IsScalarTower (w.adicCompletion ℚ) ℚ_[prime F v] (v.adicCompletion F) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change completionMap F v x =
      completionMap F v ((rationalCompletionEquiv F v).symm
        ((rationalCompletionEquiv F v) x))
    simp
  exact Module.Finite.of_restrictScalars_finite (w.adicCompletion ℚ) ℚ_[prime F v]
    (v.adicCompletion F)

def trace (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletion F →ₗ[ℚ_[prime F v]] ℚ_[prime F v] :=
  Algebra.trace ℚ_[prime F v] (v.adicCompletion F)

def localTrace (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    (rationalPlace F v).adicCompletion ℚ := by
  letI : Algebra ((rationalPlace F v).adicCompletion ℚ) (v.adicCompletion F) :=
    (completionMap F v).toAlgebra
  exact Algebra.trace ((rationalPlace F v).adicCompletion ℚ) (v.adicCompletion F)
    (algebraMap F (v.adicCompletion F) t)

theorem trace_algebraMap (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    trace F v (algebraMap F (v.adicCompletion F) t) =
      rationalCompletionEquiv F v (localTrace F v t) := by
  letI : Algebra ((rationalPlace F v).adicCompletion ℚ) (v.adicCompletion F) :=
    (completionMap F v).toAlgebra
  exact (Algebra.trace_eq_of_ringEquiv (rationalCompletionEquiv F v) (by
    apply RingHom.ext
    intro x
    change completionMap F v ((rationalCompletionEquiv F v).symm
      ((rationalCompletionEquiv F v) x)) = completionMap F v x
    simp) (algebraMap F (v.adicCompletion F) t)).symm

theorem trace_mem_padicIntegers (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) (hx : x ∈ v.adicCompletionIntegers F) :
    trace F v x ∈ Set.range (fun z : ℤ_[prime F v] => (z : ℚ_[prime F v])) := by
  letI : Algebra ((rationalPlace F v).adicCompletion ℚ) (v.adicCompletion F) :=
    (completionMap F v).toAlgebra
  have hxtrace := adic_trace_mem_integers (rationalPlace F v) ⟨v, rfl⟩ x hx
  refine ⟨Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv
    (rationalPlace F v) ⟨_, hxtrace⟩, ?_⟩
  change rationalCompletionEquiv F v
    (Algebra.trace ((rationalPlace F v).adicCompletion ℚ) (v.adicCompletion F) x) =
      trace F v x
  exact Algebra.trace_eq_of_ringEquiv (rationalCompletionEquiv F v) (by
    apply RingHom.ext
    intro z
    change completionMap F v ((rationalCompletionEquiv F v).symm
      ((rationalCompletionEquiv F v) z)) = completionMap F v z
    simp) x

end DedekindZetaZeroFree.PlaceTraceAdapter

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceCharacters.LocalTraceCharacter
section







noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

def localFiniteCharacter (v : HeightOneSpectrum (𝓞 F)) :
    AddChar (v.adicCompletion F) Circle :=
  (rationalPadicCharacter (PlaceTraceAdapter.prime F v)).compAddMonoidHom
    (PlaceTraceAdapter.trace F v).toAddMonoidHom

theorem localFiniteCharacter_apply (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) :
    localFiniteCharacter F v x =
      rationalPadicCharacter (PlaceTraceAdapter.prime F v)
        (PlaceTraceAdapter.trace F v x) := by
  rfl

private theorem continuous_rationalCompletionEquiv_symm
    (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (PlaceTraceAdapter.rationalCompletionEquiv F v).symm := by
  letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ
      (PlaceTraceAdapter.rationalPlace F v)
  have hfun : (PlaceTraceAdapter.rationalCompletionEquiv F v).symm =
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv
        (PlaceTraceAdapter.rationalPlace F v)).symm.toAlgEquiv.toRingEquiv := by
    ext x; rfl
  rw [hfun]
  exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv
    (PlaceTraceAdapter.rationalPlace F v)).symm.continuous_toFun

private theorem continuous_padicMap (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (PlaceTraceAdapter.padicMap F v) := by
  rw [PlaceTraceAdapter.padicMap]
  exact (finitePlaceAdicCompletionMap_continuous ℚ F
      (PlaceTraceAdapter.rationalPlace F v) ⟨v, rfl⟩).comp
    (continuous_rationalCompletionEquiv_symm F v)

theorem continuous_localFiniteCharacter (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (localFiniteCharacter F v : v.adicCompletion F → Circle) := by
  haveI : ContinuousSMul ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) := by
    constructor
    change Continuous (fun x : ℚ_[PlaceTraceAdapter.prime F v] ×
      v.adicCompletion F => PlaceTraceAdapter.padicMap F v x.1 * x.2)
    exact ((continuous_padicMap F v).comp continuous_fst).mul continuous_snd
  have htrace : Continuous (PlaceTraceAdapter.trace F v) :=
    (PlaceTraceAdapter.trace F v).continuous_of_finiteDimensional
  exact (continuous_rationalPadicCharacter (PlaceTraceAdapter.prime F v)).comp htrace

theorem localFiniteCharacter_add (v : HeightOneSpectrum (𝓞 F))
    (x y : v.adicCompletion F) :
    localFiniteCharacter F v (x + y) =
      localFiniteCharacter F v x * localFiniteCharacter F v y :=
  AddChar.map_add_eq_mul _ x y

theorem localFiniteCharacter_eq_one_iff (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) :
    localFiniteCharacter F v x = 1 ↔
      PlaceTraceAdapter.trace F v x ∈
        Set.range (fun z : ℤ_[PlaceTraceAdapter.prime F v] =>
          (z : ℚ_[PlaceTraceAdapter.prime F v])) := by
  rw [localFiniteCharacter_apply]
  exact rationalPadicCharacter_eq_one_iff (PlaceTraceAdapter.prime F v) _

theorem localFiniteCharacter_eq_one_of_mem_integers
    (v : HeightOneSpectrum (𝓞 F)) (a : v.adicCompletion F)
    (ha : a ∈ v.adicCompletionIntegers F) :
    localFiniteCharacter F v a = 1 := by
  rw [localFiniteCharacter_eq_one_iff]
  exact PlaceTraceAdapter.trace_mem_padicIntegers F v a ha

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceBaseChange.LocalDifferentData
section






noncomputable section
open scoped NumberField ValuativeRel nonZeroDivisors
open NumberField IsDedekindDomain LocalFieldTheory
open ValuationTheory.DiscreteValuationField

namespace DedekindZetaZeroFree.TraceBaseChange

variable (F : Type) [Field F] [NumberField F]

def baseRaw (v : HeightOneSpectrum (𝓞 F)) :
    CompleteDVF ℚ_[PlaceTraceAdapter.prime F v] :=
  localCompleteDVF ℚ_[PlaceTraceAdapter.prime F v]

def targetRaw (v : HeightOneSpectrum (𝓞 F)) : CompleteDVF (v.adicCompletion F) :=
  chosenLocalExtensionCompleteDVF ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F)

instance valuationHasExtensionRaw (v : HeightOneSpectrum (𝓞 F)) :
    (baseRaw F v).valuation.HasExtension (targetRaw F v).valuation :=
  chosenLocalExtensionCompleteDVF_hasExtension _ _

def codifferentRaw (v : HeightOneSpectrum (𝓞 F)) :
    Submodule (targetRaw F v).valuationSubring (v.adicCompletion F) :=
  RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule
    (baseRaw F v) (targetRaw F v)

def differentRaw (v : HeightOneSpectrum (𝓞 F)) :
    Ideal (targetRaw F v).valuationSubring :=
  RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable
    (baseRaw F v) (targetRaw F v)

 theorem integer_mem_targetRaw (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    algebraMap F (v.adicCompletion F) (x : F) ∈
      (targetRaw F v).valuation.valuationSubring := by
  letI : IsIntegralClosure (targetRaw F v).valuationSubring
      (baseRaw F v).valuationSubring (v.adicCompletion F) :=
    chosenLocalExtensionCompleteDVF_isIntegralClosure _ _
  have hx : IsIntegral ℤ (x : F) := (IsIntegralClosure.isIntegral ℤ F x).algebraMap
  have h : IsIntegral ℤ (algebraMap F (v.adicCompletion F) (x : F)) := hx.algebraMap
  have h' := h.tower_top (A := (baseRaw F v).valuationSubring)
  obtain ⟨y, hy⟩ :=
    (IsIntegralClosure.isIntegral_iff (A := (targetRaw F v).valuationSubring)).mp h'
  exact hy ▸ y.property

def integerMap (v : HeightOneSpectrum (𝓞 F)) :
    𝓞 F →+* (targetRaw F v).valuationSubring :=
  ((algebraMap F (v.adicCompletion F)).comp (algebraMap (𝓞 F) F)).codRestrict
    (targetRaw F v).valuation.valuationSubring (integer_mem_targetRaw F v)

@[simp] theorem integerMap_coe (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    (integerMap F v x : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (x : F) := rfl

end DedekindZetaZeroFree.TraceBaseChange

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceCharacterConductor
section






noncomputable section

open scoped NumberField ValuativeRel nonZeroDivisors
open NumberField IsDedekindDomain LocalFieldTheory WithZero
open ValuationTheory.DiscreteValuationField

namespace DedekindZetaZeroFree

namespace LocalConductor

variable (F : Type) [Field F] [NumberField F]

def base (v : HeightOneSpectrum (𝓞 F)) :
    CompleteDVF ℚ_[PlaceTraceAdapter.prime F v] :=
  localCompleteDVF ℚ_[PlaceTraceAdapter.prime F v]

def target (v : HeightOneSpectrum (𝓞 F)) : CompleteDVF (v.adicCompletion F) :=
  chosenLocalExtensionCompleteDVF ℚ_[PlaceTraceAdapter.prime F v]
    (v.adicCompletion F)

instance valuationHasExtension (v : HeightOneSpectrum (𝓞 F)) :
    (base F v).valuation.HasExtension (target F v).valuation :=
  chosenLocalExtensionCompleteDVF_hasExtension _ _

private theorem base_ring (v : HeightOneSpectrum (𝓞 F)) (x : ℚ_[PlaceTraceAdapter.prime F v]) :
    x ∈ (LocalConductor.base F v).valuation.valuationSubring ↔ ‖x‖ ≤ 1 := by
  change (LocalConductor.base F v).valuation x ≤ 1 ↔ _
  simp only [LocalConductor.base, localCompleteDVF_valuation_eq]
  exact (LocalFieldTheory.Padic.integer_mem_iff_norm_le_one _ x)
private theorem rational_ring (v : HeightOneSpectrum (𝓞 F)) (x : (PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :
    x ∈ (PlaceTraceAdapter.rationalPlace F v).adicCompletionIntegers ℚ ↔
    ‖PlaceTraceAdapter.rationalCompletionEquiv F v x‖ ≤ 1 := by
  have h := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn (PlaceTraceAdapter.rationalPlace F v)
  constructor
  · intro hx
    exact h.mapsTo hx
  · intro hx
    obtain ⟨y, hy, heq⟩ := h.surjOn hx
    have hxy : y = x := (PlaceTraceAdapter.rationalCompletionEquiv F v).injective heq
    exact hxy ▸ hy

theorem target_integerRing_eq (v : HeightOneSpectrum (𝓞 F)) :
    ((target F v).valuation.valuationSubring : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  letI : (base F v).valuation.HasExtension (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    rw [Subring.mem_comap]
    change algebraMap ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) x ∈ v.adicCompletionIntegers F ↔ _
    have hnorm := finitePlaceAdicCompletionMap_norm_le_one_iff ℚ F
      (PlaceTraceAdapter.rationalPlace F v) ⟨v, rfl⟩
      ((PlaceTraceAdapter.rationalCompletionEquiv F v).symm x)
    have hnorm' : (algebraMap ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) x ∈ v.adicCompletionIntegers F) ↔
        ‖(PlaceTraceAdapter.rationalCompletionEquiv F v).symm x‖ ≤ 1 := by
      exact ⟨fun h => hnorm.mp (norm_le_one_of_mem_adicCompletionIntegers v h),
        fun h => mem_adicCompletionIntegers_of_norm_le_one v (hnorm.mpr h)⟩
    rw [hnorm']
    have hr := rational_ring F v ((PlaceTraceAdapter.rationalCompletionEquiv F v).symm x)
    rw [RingEquiv.apply_symm_apply] at hr
    exact ((⟨fun h => mem_adicCompletionIntegers_of_norm_le_one _ h,
      fun h => norm_le_one_of_mem_adicCompletionIntegers _ h⟩ :
      ‖(PlaceTraceAdapter.rationalCompletionEquiv F v).symm x‖ ≤ 1 ↔
      (PlaceTraceAdapter.rationalCompletionEquiv F v).symm x ∈
        (PlaceTraceAdapter.rationalPlace F v).adicCompletionIntegers ℚ).trans hr).trans
          (base_ring F v x).symm
  have heq := ValuedExtension.valuationSubring_eq_of_finite_separable
    (base F v) (target F v) (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
  exact congrArg (fun R : ValuationSubring (v.adicCompletion F) => (R : Set (v.adicCompletion F))) heq

end LocalConductor

variable (F : Type) [Field F] [NumberField F]

def localCodifferent (v : HeightOneSpectrum (𝓞 F)) :
    Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F) :=
  RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule
    (LocalConductor.base F v) (LocalConductor.target F v)

def localDifferent (v : HeightOneSpectrum (𝓞 F)) :
    Ideal (LocalConductor.target F v).valuationSubring :=
  RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable
    (LocalConductor.base F v) (LocalConductor.target F v)

def localIntegerAnnihilator (v : HeightOneSpectrum (𝓞 F)) :
    Set (v.adicCompletion F) :=
  {y | ∀ a : v.adicCompletion F, a ∈ v.adicCompletionIntegers F →
    localFiniteCharacter F v (y * a) = 1}

theorem localIntegerAnnihilator_eq_codifferent (v : HeightOneSpectrum (𝓞 F)) :
    localIntegerAnnihilator F v =
      (localCodifferent F v : Set (v.adicCompletion F)) := by
  ext y
  change (∀ a, a ∈ v.adicCompletionIntegers F → localFiniteCharacter F v (y*a) = 1) ↔ _
  change (∀ a, a ∈ v.adicCompletionIntegers F → localFiniteCharacter F v (y*a) = 1) ↔ y ∈ localCodifferent F v
  unfold localCodifferent
  rw [RamificationTheory.DiscreteValuationField.ValuedExtension.mem_codifferentSubmodule_iff_trace_mul_integral_of_finite_separable
    (LocalConductor.base F v) (LocalConductor.target F v)]
  have ha (a : v.adicCompletion F) : a ∈ (1 : Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) ↔
      a ∈ v.adicCompletionIntegers F := by
    rw [Submodule.mem_one]
    change (∃ z : (LocalConductor.target F v).valuationSubring, (z : v.adicCompletion F) = a) ↔ _
    change (∃ z : (LocalConductor.target F v).valuationSubring, (z : v.adicCompletion F) = a) ↔ a ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
    rw [← LocalConductor.target_integerRing_eq F v]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun h => ⟨⟨a,h⟩,rfl⟩⟩
  have hb (x : ℚ_[PlaceTraceAdapter.prime F v]) :
      IsIntegral (LocalConductor.base F v).valuationSubring x ↔
        x ∈ Set.range (fun z : ℤ_[PlaceTraceAdapter.prime F v] => (z : ℚ_[PlaceTraceAdapter.prime F v])) := by
    rw [IsIntegrallyClosed.isIntegral_iff]
    change (∃ z : (LocalConductor.base F v).valuationSubring, (z : ℚ_[PlaceTraceAdapter.prime F v]) = x) ↔ _
    have hmem : x ∈ (LocalConductor.base F v).valuation.valuationSubring ↔ ‖x‖ ≤ 1 := by
      change (LocalConductor.base F v).valuation x ≤ 1 ↔ _
      simp only [LocalConductor.base, localCompleteDVF_valuation_eq]
      exact LocalFieldTheory.Padic.integer_mem_iff_norm_le_one _ x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨(z : ℚ_[PlaceTraceAdapter.prime F v]), hmem.mp z.property⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨(z : ℚ_[PlaceTraceAdapter.prime F v]), hmem.mpr z.property⟩, rfl⟩
  simp only [ha, hb, localFiniteCharacter_eq_one_iff, PlaceTraceAdapter.trace]

theorem localDifferent_eq_one_div_codifferent (v : HeightOneSpectrum (𝓞 F)) :
    IsLocalization.coeSubmodule (v.adicCompletion F) (localDifferent F v) =
      1 / localCodifferent F v := by
  exact RamificationTheory.DiscreteValuationField.ValuedExtension.coeSubmodule_differentIdealOfFiniteSeparable_eq_one_div_codifferent
      (LocalConductor.base F v) (LocalConductor.target F v)

theorem localCodifferent_eq_inverse_different (v : HeightOneSpectrum (𝓞 F)) :
    localCodifferent F v =
      1 / IsLocalization.coeSubmodule (v.adicCompletion F) (localDifferent F v) := by
  let A := (LocalConductor.base F v).valuationSubring
  let B := (LocalConductor.target F v).valuationSubring
  letI : IsIntegralClosure B A (v.adicCompletion F) :=
    ValuedExtension.target_valuationSubring_isIntegralClosure_of_finite_separable (LocalConductor.base F v) (LocalConductor.target F v)
  let J : FractionalIdeal B⁰ (v.adicCompletion F) := FractionalIdeal.dual A ℚ_[PlaceTraceAdapter.prime F v] 1
  have hJ : J ≠ 0 := FractionalIdeal.dual_ne_zero _ _ one_ne_zero
  have hcoe : (J : Submodule B (v.adicCompletion F)) = localCodifferent F v :=
    FractionalIdeal.coe_dual_one _ _ _ _
  rw [localDifferent_eq_one_div_codifferent, ← hcoe]
  have h1 := FractionalIdeal.coe_inv_of_ne_zero (v.adicCompletion F) hJ
  rw [IsLocalization.coeSubmodule_top] at h1
  rw [← h1]
  have h2 := FractionalIdeal.coe_inv_of_ne_zero (v.adicCompletion F) (inv_ne_zero hJ)
  rw [IsLocalization.coeSubmodule_top, inv_inv] at h2
  exact h2

theorem localIntegerAnnihilator_eq_inverse_different
    (v : HeightOneSpectrum (𝓞 F)) :
    localIntegerAnnihilator F v =
      ((1 / IsLocalization.coeSubmodule (v.adicCompletion F) (localDifferent F v) :
        Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) :
        Set (v.adicCompletion F)) := by
  rw [localIntegerAnnihilator_eq_codifferent, localCodifferent_eq_inverse_different]

def localDifferentSupport : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}

theorem finite_localDifferentSupport : (localDifferentSupport F).Finite := by
  exact Ideal.finite_factors differentIdeal_ne_bot

namespace LocalConductorProof

variable (v : HeightOneSpectrum (𝓞 F))

private theorem val_prime (hv : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) ((PlaceTraceAdapter.prime F v).1 : v.adicCompletion F) = exp (-1) := by
  let p : ℕ := (PlaceTraceAdapter.prime F v).1
  change (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) (p : v.adicCompletion F) = _
  let w := PlaceTraceAdapter.rationalPlace F v
  letI : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  haveI : Algebra.IsUnramifiedAt ℤ v.asIdeal := not_dvd_differentIdeal_iff.mp hv
  haveI : Algebra.IsUnramifiedAt (𝓞 ℚ) v.asIdeal :=
    Algebra.IsUnramifiedAt.of_restrictScalars ℤ _
  have he : w.asIdeal.ramificationIdx' v.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal v.asIdeal w.ne_bot]
    exact Ideal.ramificationIdx_eq_one v.asIdeal (𝓞 ℚ)
  have hw : w.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    have hh := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm)
      (Rat.HeightOneSpectrum.span_natGenerator w)
    simp only [Ideal.map_span, Set.image_singleton, map_natCast] at hh
    rw [Ideal.map_symm (I := Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) w.asIdeal),
      Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective] at hh
    exact hh.symm
  have hr := w.intValuation_singleton (r := (p : 𝓞 ℚ))
    (by exact_mod_cast (PlaceTraceAdapter.prime F v).2.ne_zero) hw
  have hval := HeightOneSpectrum.intValuation_liesOver w v
    (p : 𝓞 ℚ)
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal v.asIdeal w.ne_bot,
    he, pow_one, hr] at hval
  simp only [map_natCast] at hval
  have hcoe : (p : v.adicCompletion F) =
      ((p : F) : v.adicCompletion F) := by
    apply HeightOneSpectrum.adicCompletion.ext
    change _ = ((WithVal.toVal (v.valuation F) (p : F)) : (v.valuation F).Completion)
    change _ = (UniformSpace.Completion.coeRingHom.comp
      (WithVal.equiv (v.valuation F)).symm.toRingHom) (p : F)
    rw [map_natCast]
    exact map_natCast (HeightOneSpectrum.adicCompletion.equiv F v) p
  rw [hcoe, HeightOneSpectrum.adicCompletion.valued_coe]
  simpa using (v.valuation_of_algebraMap (K := F)
    (p : 𝓞 F)).trans hval.symm
 def baseEquiv : ℤ_[PlaceTraceAdapter.prime F v] ≃+*
    (LocalConductor.base F v).valuationSubring :=
  RingEquiv.restrict (RingEquiv.refl ℚ_[PlaceTraceAdapter.prime F v])
    (PadicInt.subring (PlaceTraceAdapter.prime F v))
    (LocalConductor.base F v).valuation.valuationSubring (by
      intro x
      change ‖x‖ ≤ 1 ↔ (LocalConductor.base F v).valuation x ≤ 1
      simp only [LocalConductor.base, localCompleteDVF_valuation_eq]
      exact (LocalFieldTheory.Padic.integer_mem_iff_norm_le_one _ x).symm)

private theorem target_span (hv : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
    (LocalConductor.target F v).maximalIdeal = Ideal.span {algebraMap ℤ _ (PlaceTraceAdapter.prime F v).1} := by
  let e : (LocalConductor.target F v).valuationSubring ≃+* v.adicCompletionIntegers F :=
    RingEquiv.restrict (RingEquiv.refl (v.adicCompletion F)) _ _ (by
      intro x
      exact Set.ext_iff.mp (LocalConductor.target_integerRing_eq F v) x)
  have hmem : ((PlaceTraceAdapter.prime F v).1 : v.adicCompletion F) ∈
      v.adicCompletionIntegers F := by
    change (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
      ((PlaceTraceAdapter.prime F v).1 : v.adicCompletion F) ≤ 1
    rw [val_prime F v hv]
    simp
  have hu := LocalFieldTheory.DiscreteValuationField.WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
    ((PlaceTraceAdapter.prime F v).1 : v.adicCompletion F) (val_prime F v hv)
  have hg : IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) =
      Ideal.span {((PlaceTraceAdapter.prime F v).1 : v.adicCompletionIntegers F)} := by
    exact hu.is_generator
  have hm := IsLocalRing.map_maximalIdeal_of_surjective e.symm.toRingHom e.symm.surjective
  rw [hg, Ideal.map_span, Set.image_singleton] at hm
  simpa only [map_natCast, map_intCast, Int.cast_natCast] using hm.symm

private theorem base_span : (LocalConductor.base F v).maximalIdeal =
    Ideal.span {((PlaceTraceAdapter.prime F v).1 : (LocalConductor.base F v).valuationSubring)} := by
  have h := IsLocalRing.map_maximalIdeal_of_surjective (baseEquiv F v).toRingHom
    (baseEquiv F v).surjective
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton] at h
  simpa only [map_natCast] using h.symm

end LocalConductorProof

theorem localDifferent_eq_top_of_not_dvd_different
    (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
    localDifferent F v = ⊤ := by
  let A := (LocalConductor.base F v).valuationSubring
  let B := (LocalConductor.target F v).valuationSubring
  letI : Module.Finite A B :=
    ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      (LocalConductor.base F v) (LocalConductor.target F v)
  haveI : Finite (IsLocalRing.ResidueField A) := by
    exact Finite.of_equiv (IsLocalRing.ResidueField ℤ_[PlaceTraceAdapter.prime F v])
      (IsLocalRing.ResidueField.mapEquiv (LocalConductorProof.baseEquiv F v)).toEquiv
  haveI : PerfectField (IsLocalRing.ResidueField A) := inferInstance
  have hmap : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B := by
    change (LocalConductor.base F v).maximalIdeal.map (algebraMap A B) =
      (LocalConductor.target F v).maximalIdeal
    rw [LocalConductorProof.base_span F v, Ideal.map_span, Set.image_singleton, LocalConductorProof.target_span F v hv]
    simp only [map_natCast, map_intCast, Int.cast_natCast]
    rfl
  haveI : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.of_map_maximalIdeal hmap
  haveI : Algebra.IsUnramifiedAt A (IsLocalRing.maximalIdeal B) := inferInstance
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable_eq_top_iff_isUnramifiedAt
    (LocalConductor.base F v) (LocalConductor.target F v)).mpr inferInstance

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RankTwoLattices.BezoutSteinitzEquivalence
section






open scoped nonZeroDivisors

namespace DedekindZetaZeroFree

theorem kp_cusp_ideal_bezout_row
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    ∃ a b u v : K, a ∈ I⁻¹ ∧ b ∈ J⁻¹ ∧ u ∈ I ∧ v ∈ J ∧ a * u + b * v = 1 := by
  obtain ⟨a₀, ha₀, haI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger
    (show I⁻¹ ≠ 0 by simpa using hI)
  let a := algebraMap R K a₀
  have ha : a ∈ I⁻¹ := haI
  have ha' : a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha₀
  have hA : FractionalIdeal.spanSingleton R⁰ a * I ≤ 1 := by
    rw [FractionalIdeal.spanSingleton_mul_le_iff]
    exact (FractionalIdeal.mem_inv_iff hI).mp ha
  obtain ⟨b, hab⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq hA
    (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha') hI) hJ
  have hb : b ∈ J⁻¹ := by
    apply (FractionalIdeal.mem_inv_iff hJ).mpr
    intro y hy
    rw [← hab]
    exact (FractionalIdeal.mem_add _ _ _).mpr
      ⟨0, FractionalIdeal.zero_mem _, b * y, FractionalIdeal.mem_singleton_mul.mpr ⟨y, hy, rfl⟩,
        zero_add _⟩
  have hone : (1 : K) ∈ FractionalIdeal.spanSingleton R⁰ a * I +
      FractionalIdeal.spanSingleton R⁰ b * J := by
    rw [hab]
    exact FractionalIdeal.one_mem_one R⁰
  obtain ⟨x, hx, y, hy, hxy⟩ := (FractionalIdeal.mem_add _ _ _).mp hone
  obtain ⟨u, hu, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
  obtain ⟨v, hv, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hy
  exact ⟨a, b, u, v, ha, hb, hu, hv, hxy⟩

theorem kp_cusp_ideal_steinitz_equiv_of_bezout
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (a b u v : K) (ha : a ∈ I⁻¹) (hb : b ∈ J⁻¹)
    (hu : u ∈ I) (hv : v ∈ J) (hrow : a * u + b * v = 1) :
    ∃ e : (R × (I * J)) ≃ₗ[R] (I × J),
      (∀ (r : R) (t : I * J),
        (e (r, t)).1.1 = algebraMap R K r * u - b * t.1 ∧
        (e (r, t)).2.1 = algebraMap R K r * v + a * t.1) ∧
      (∀ (x : I) (y : J),
        algebraMap R K (e.symm (x, y)).1 = a * x.1 + b * y.1 ∧
        (e.symm (x, y)).2.1 = u * y.1 - v * x.1) := by
  classical
  have hbt (t : I * J) : b * t.1 ∈ I := by
    have h := FractionalIdeal.mul_mem_mul hb t.property
    simpa [mul_left_comm J⁻¹ I J, inv_mul_cancel₀ hJ] using h
  have hat (t : I * J) : a * t.1 ∈ J := by
    have h := FractionalIdeal.mul_mem_mul ha t.property
    simpa [← mul_assoc, inv_mul_cancel₀ hI] using h
  let f : (R × (I * J)) →ₗ[R] (I × J) :=
    { toFun := fun p =>
        (⟨algebraMap R K p.1 * u - b * p.2.1,
          (I : Submodule R K).sub_mem
            (by simpa [Algebra.smul_def] using (I : Submodule R K).smul_mem p.1 hu)
            (hbt p.2)⟩,
         ⟨algebraMap R K p.1 * v + a * p.2.1,
          (J : Submodule R K).add_mem
            (by simpa [Algebra.smul_def] using (J : Submodule R K).smul_mem p.1 hv)
            (hat p.2)⟩)
      map_add' := by
        intro p q
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [map_add] <;> ring
      map_smul' := by
        intro r p
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [Algebra.smul_def, map_mul] <;> ring }
  have hfirst (p : R × (I * J)) :
      a * (f p).1.1 + b * (f p).2.1 = algebraMap R K p.1 := by
    change a * (algebraMap R K p.1 * u - b * p.2.1) +
      b * (algebraMap R K p.1 * v + a * p.2.1) = _
    calc
      _ = algebraMap R K p.1 * (a * u + b * v) := by ring
      _ = _ := by rw [hrow, mul_one]
  have hsecond (p : R × (I * J)) :
      u * (f p).2.1 - v * (f p).1.1 = p.2.1 := by
    change u * (algebraMap R K p.1 * v + a * p.2.1) -
      v * (algebraMap R K p.1 * u - b * p.2.1) = _
    calc
      _ = p.2.1 * (a * u + b * v) := by ring
      _ = _ := by rw [hrow, mul_one]
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hpq
      apply Prod.ext
      · apply IsFractionRing.injective R K
        rw [← hfirst p, ← hfirst q, hpq]
      · apply Subtype.ext
        rw [← hsecond p, ← hsecond q, hpq]
    · rintro ⟨x, y⟩
      have hmem : a * x.1 + b * y.1 ∈ (1 : FractionalIdeal R⁰ K) :=
        (1 : FractionalIdeal R⁰ K).1.add_mem
          ((FractionalIdeal.mem_inv_iff hI).mp ha x.1 x.property)
          ((FractionalIdeal.mem_inv_iff hJ).mp hb y.1 y.property)
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hmem
      have ht : u * y.1 - v * x.1 ∈ I * J := by
        apply (I * J : FractionalIdeal R⁰ K).1.sub_mem
        · exact FractionalIdeal.mul_mem_mul hu y.property
        · change v * x.1 ∈ I * J
          simpa only [mul_comm v] using FractionalIdeal.mul_mem_mul x.property hv
      refine ⟨(r, ⟨u * y.1 - v * x.1, ht⟩), ?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · change algebraMap R K r * u - b * (u * y.1 - v * x.1) = x.1
        rw [hr]
        calc
          _ = x.1 * (a * u + b * v) := by ring
          _ = _ := by rw [hrow, mul_one]
      · change algebraMap R K r * v + a * (u * y.1 - v * x.1) = y.1
        rw [hr]
        calc
          _ = y.1 * (a * u + b * v) := by ring
          _ = _ := by rw [hrow, mul_one]
  let e := LinearEquiv.ofBijective f hbij
  refine ⟨e, ?_, ?_⟩
  · intro r t
    exact ⟨rfl, rfl⟩
  · intro x y
    have he : f (e.symm (x, y)) = (x, y) := e.apply_symm_apply (x, y)
    constructor
    · rw [← hfirst (e.symm (x, y)), he]
    · rw [← hsecond (e.symm (x, y)), he]

theorem kp_cusp_ideal_steinitz_nonempty
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Nonempty ((I × J) ≃ₗ[R] (R × (I * J))) := by
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hrow⟩ := kp_cusp_ideal_bezout_row R K I J hI hJ
  obtain ⟨e, _⟩ := kp_cusp_ideal_steinitz_equiv_of_bezout R K I J hI hJ
    a b u v ha hb hu hv hrow
  exact ⟨e.symm⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RankTwoLattices.SteinitzClassification
section








open scoped nonZeroDivisors

namespace DedekindZetaZeroFree

theorem kp_cusp_class_eq_iff_scalar
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    ClassGroup.mk K (Units.mk0 I hI) = ClassGroup.mk K (Units.mk0 J hJ) ↔
      ∃ c : K, c ≠ 0 ∧ FractionalIdeal.spanSingleton R⁰ c * I = J := by
  refine (ClassGroup.equiv K).injective.eq_iff.symm.trans ?_
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    Units.coe_mapEquiv, RingEquiv.coe_toMulEquiv, RingEquiv.refl_apply,
    QuotientGroup.mk'_eq_mk', mem_principal_ideals_iff,
    Units.ext_iff, Units.val_mul, Units.val_mk0, exists_prop]
  constructor
  · rintro ⟨X, ⟨x, hX⟩, hx⟩
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      simp [X.ne_zero.symm] at hX
    simpa only [hX, mul_comm] using! hx
  · rintro ⟨x, hx, eq_J⟩
    refine ⟨Units.mk0 _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx), ⟨x, rfl⟩, ?_⟩
    simpa only [mul_comm] using! eq_J

private theorem scalar_mul_ideal
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (c : K) (I : FractionalIdeal R⁰ K) :
    (FractionalIdeal.spanSingleton R⁰ c * I : FractionalIdeal R⁰ K).val =
      Submodule.map (LinearMap.mulLeft R c) I.val := by
  change ((FractionalIdeal.spanSingleton R⁰ c * I : FractionalIdeal R⁰ K) : Submodule R K) = _
  rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton]
  ext x
  simp only [Submodule.mem_span_singleton_mul, Submodule.mem_map,
    LinearMap.mulLeft_apply]
  rfl

 theorem coordinate_full
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Submodule.IsFullLattice K (coordinateLattice R K I J) := by
  obtain ⟨a, ha, ha0⟩ := (I : Submodule R K).ne_bot_iff.mp
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr hI)
  obtain ⟨b, hb, hb0⟩ := (J : Submodule R K).ne_bot_iff.mp
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr hJ)
  have : Submodule.IsLattice K (coordinateLattice R K I J) :=
    Submodule.IsLattice.of_fg K ((FractionalIdeal.fg_of_isNoetherianRing le_rfl I).prod
      (FractionalIdeal.fg_of_isNoetherianRing le_rfl J))
  refine ⟨?_⟩
  apply top_unique
  intro x _
  have he1 : ((a, 0) : K × K) ∈ coordinateLattice R K I J :=
    ⟨ha, Submodule.zero_mem _⟩
  have he2 : ((0, b) : K × K) ∈ coordinateLattice R K I J :=
    ⟨Submodule.zero_mem _, hb⟩
  have hx := (Submodule.span K (coordinateLattice R K I J : Set (K × K))).add_mem
    (Submodule.smul_mem _ (x.1 / a) (Submodule.subset_span he1))
    (Submodule.smul_mem _ (x.2 / b) (Submodule.subset_span he2))
  convert hx using 1
  ext <;> simp [div_mul_cancel₀, ha0, hb0]

 def coordinate_full_lattice
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0) : FullLattice R K :=
  ⟨coordinateLattice R K I J, coordinate_full R K I J hI hJ⟩

private theorem determinant_nonzero
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) : determinantIdeal R K M ≠ 0 := by
  intro h
  apply kp_cusp_determinantSubmodule_ne_bot R K M
  exact (congrArg Subtype.val h).trans FractionalIdeal.coe_zero

private theorem determinant_class_map
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M N : FullLattice R K) (g : (K × K) ≃ₗ[K] (K × K))
    (hg : Submodule.map (g.toLinearMap.restrictScalars R) M.val = N.val) :
    determinantClass R K M = determinantClass R K N := by
  apply (kp_cusp_class_eq_iff_scalar R K _ _
    (determinant_nonzero R K M) (determinant_nonzero R K N)).mpr
  refine ⟨LinearMap.det g.toLinearMap, g.isUnit_det'.ne_zero, ?_⟩
  apply FractionalIdeal.coeToSubmodule_injective
  change (FractionalIdeal.spanSingleton R⁰ (LinearMap.det g.toLinearMap) *
    determinantIdeal R K M).val = (determinantIdeal R K N).val
  rw [scalar_mul_ideal]
  exact (kp_cusp_determinantSubmodule_map R K M.val g).symm.trans (by rw [hg]; rfl)

private theorem determinant_coordinate
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (D : FractionalIdeal R⁰ K) (hD : D ≠ 0) :
    determinantClass R K (coordinate_full_lattice R K 1 D one_ne_zero hD) =
      ClassGroup.mk K (Units.mk0 D hD) := by
  unfold determinantClass
  congr 1
  apply Units.ext
  apply FractionalIdeal.coeToSubmodule_injective
  change determinantSubmodule R K (coordinateLattice R K 1 D) = D.val
  simpa only [one_mul] using kp_cusp_determinantSubmodule_coordinateLattice R K 1 D

 noncomputable def coordinate_prod_equiv
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) :
    (I × J) ≃ₗ[R] coordinateLattice R K I J :=
  LinearEquiv.ofBijective
    { toFun := fun p => ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨by
      intro x y h
      have hh := congrArg Subtype.val h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hh))
        (Subtype.ext (congrArg Prod.snd hh)), by
      intro x
      exact ⟨(⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩), rfl⟩⟩

 noncomputable def ring_unit_ideal_equiv
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    R ≃ₗ[R] (1 : FractionalIdeal R⁰ K).val :=
  LinearEquiv.ofBijective
    ({ toFun := fun r => ⟨algebraMap R K r, FractionalIdeal.coe_mem_one R⁰ r⟩
       map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
       map_smul' := fun r x => Subtype.ext (by
         change algebraMap R K (r * x) = r • algebraMap R K x
         simp [Algebra.smul_def]) } :
      R →ₗ[R] (1 : FractionalIdeal R⁰ K).val)
    ⟨by
      intro x y h
      exact IsFractionRing.injective R K (congrArg Subtype.val h), by
      intro x
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff R⁰).mp x.property
      exact ⟨r, Subtype.ext hr⟩⟩

theorem kp_cusp_rank_two_normal_form
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) :
    ∃ (D : FractionalIdeal R⁰ K) (hD : D ≠ 0)
      (g : (K × K) ≃ₗ[K] (K × K)),
      Submodule.map (g.toLinearMap.restrictScalars R) M.val =
        coordinateLattice R K 1 D ∧
      ClassGroup.mk K (Units.mk0 D hD) = determinantClass R K M := by
  obtain ⟨I, J, w, hI, hJ, hcoeff, hdet, hcoords, hproj, e, he⟩ :=
    kp_cusp_line_adapted_ideal_splitting R K M (1, 0) (by simp)
  let D : FractionalIdeal R⁰ K := I * J
  have hD : D ≠ 0 := mul_ne_zero hI hJ
  let N := coordinate_full_lattice R K 1 D one_ne_zero hD
  letI : Submodule.IsFullLattice K M.val := M.property
  letI : Submodule.IsFullLattice K N.val := N.property
  obtain ⟨s⟩ := kp_cusp_ideal_steinitz_nonempty R K I J hI hJ
  let f : M.val ≃ₗ[R] N.val :=
    e.symm.trans (s.trans
      ((LinearEquiv.prodCongr (ring_unit_ideal_equiv R K) (LinearEquiv.refl R D)).trans
        (coordinate_prod_equiv R K 1 D)))
  obtain ⟨g, hg, _⟩ := kp_cusp_full_lattice_equiv_extension R K
    (K × K) (K × K) M.val N.val f
  refine ⟨D, hD, g, hg.2, ?_⟩
  exact (determinant_coordinate R K D hD).symm.trans
    (determinant_class_map R K M N g hg.2).symm

theorem kp_cusp_latticeEquivalent_iff_determinantClass_eq
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M N : FullLattice R K) :
    latticeEquivalent R K M.val N.val ↔
      determinantClass R K M = determinantClass R K N := by
  constructor
  · rintro ⟨g, hg⟩
    exact determinant_class_map R K M N g hg
  · intro h
    obtain ⟨D, hD, g, hg, hcD⟩ := kp_cusp_rank_two_normal_form R K M
    obtain ⟨E, hE, k, hk, hcE⟩ := kp_cusp_rank_two_normal_form R K N
    have hDE := hcD.trans (h.trans hcE.symm)
    obtain ⟨e⟩ := (kp_cusp_fractional_ideal_equiv_iff R K D E hD hE).mpr
      ((kp_cusp_class_eq_iff_scalar R K D E hD hE).mp hDE)
    let P := coordinate_full_lattice R K 1 D one_ne_zero hD
    let Q := coordinate_full_lattice R K 1 E one_ne_zero hE
    letI : Submodule.IsFullLattice K P.val := P.property
    letI : Submodule.IsFullLattice K Q.val := Q.property
    let f : P.val ≃ₗ[R] Q.val := (coordinate_prod_equiv R K 1 D).symm.trans
      ((LinearEquiv.prodCongr (LinearEquiv.refl R (1 : FractionalIdeal R⁰ K)) e).trans
        (coordinate_prod_equiv R K 1 E))
    obtain ⟨l, hl, _⟩ := kp_cusp_full_lattice_equiv_extension R K
      (K × K) (K × K) P.val Q.val f
    have hMP : (latticeSetoid R K).r M P := ⟨g, hg⟩
    have hPQ : (latticeSetoid R K).r P Q := ⟨l, hl.2⟩
    have hNQ : (latticeSetoid R K).r N Q := ⟨k, hk⟩
    exact (latticeSetoid R K).iseqv.trans
      ((latticeSetoid R K).iseqv.trans hMP hPQ)
      ((latticeSetoid R K).iseqv.symm hNQ)

noncomputable def latticeDeterminantClass
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    Quotient (latticeSetoid R K) → ClassGroup R :=
  Quotient.lift (determinantClass R K) (by
    intro M N h
    exact (kp_cusp_latticeEquivalent_iff_determinantClass_eq R K M N).mp h)

@[simp] theorem latticeDeterminantClass_mk
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) :
    latticeDeterminantClass R K (Quotient.mk (latticeSetoid R K) M) =
      determinantClass R K M := by
  rfl

theorem kp_cusp_latticeDeterminantClass_bijective
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    Function.Bijective (latticeDeterminantClass R K) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | h M =>
      induction y using Quotient.inductionOn with
      | h N =>
        apply Quotient.sound
        exact (kp_cusp_latticeEquivalent_iff_determinantClass_eq R K M N).mpr h
  · intro c
    refine ClassGroup.induction K (fun I => ?_) c
    refine ⟨Quotient.mk (latticeSetoid R K)
      (coordinate_full_lattice R K 1 (I : FractionalIdeal R⁰ K) one_ne_zero I.ne_zero), ?_⟩
    rw [latticeDeterminantClass_mk, determinant_coordinate]
    congr 1
    exact Units.ext rfl

theorem kp_cusp_numberField_lattice_quotient_finite
    (F : Type*) [Field F] [NumberField F] :
    Finite (Quotient (latticeSetoid (NumberField.RingOfIntegers F) F)) := by
  letI : Fintype (ClassGroup (NumberField.RingOfIntegers F)) :=
    NumberField.RingOfIntegers.instFintypeClassGroup F
  exact Finite.of_injective (latticeDeterminantClass (NumberField.RingOfIntegers F) F)
    (kp_cusp_latticeDeterminantClass_bijective _ _).1

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RankTwoLattices.RationalLineOrbitClassification
section






open scoped nonZeroDivisors

namespace DedekindZetaZeroFree

theorem kp_cusp_coefficientIdeal_smul
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (v : K × K) (hv : v ≠ 0)
    (c : K) (hc : c ≠ 0) :
    coefficientIdeal R K M (c • v) (smul_ne_zero hc hv) =
      FractionalIdeal.spanSingleton R⁰ c⁻¹ * coefficientIdeal R K M v hv := by
  apply FractionalIdeal.ext
  intro t
  rw [FractionalIdeal.mem_singleton_mul]
  change t • (c • v) ∈ M.val ↔ ∃ s, s • v ∈ M.val ∧ t = c⁻¹ * s
  constructor
  · intro ht
    refine ⟨t * c, ?_, ?_⟩
    · simpa only [mul_smul] using ht
    · field_simp
  · rintro ⟨s, hs, rfl⟩
    rw [smul_smul]
    have he : c⁻¹ * s * c = s := by field_simp
    rw [he]
    exact hs

theorem kp_cusp_lineClass_mk
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (v : K × K) (hv : v ≠ 0) :
    lineClass R K M (Projectivization.mk K v hv) =
      ClassGroup.mk K (Units.mk0 (coefficientIdeal R K M v hv) (by
        intro h
        apply kp_cusp_coefficientSubmodule_ne_bot R K M v hv
        exact (congrArg Subtype.val h).trans FractionalIdeal.coe_zero)) := by
  unfold lineClass
  apply (kp_cusp_class_eq_iff_scalar R K _ _ _ _).mpr
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  refine ⟨(a : K), a.ne_zero, ?_⟩
  have he : (Projectivization.mk K v hv).rep = (a : K) • v := ha.symm
  have hi : coefficientIdeal R K M (Projectivization.mk K v hv).rep
      (Projectivization.mk K v hv).rep_nonzero =
      coefficientIdeal R K M ((a : K) • v) (smul_ne_zero a.ne_zero hv) := by
    apply FractionalIdeal.ext
    intro t
    change t • (Projectivization.mk K v hv).rep ∈ M.val ↔ t • ((a : K) • v) ∈ M.val
    rw [he]
  rw [hi, kp_cusp_coefficientIdeal_smul R K M v hv (a : K) a.ne_zero,
    ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
    mul_inv_cancel₀ a.ne_zero, FractionalIdeal.spanSingleton_one, one_mul]

private theorem cusp_lineClass_map
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M N : FullLattice R K) (g : (K × K) ≃ₗ[K] (K × K))
    (hg : Submodule.map (g.toLinearMap.restrictScalars R) M.val = N.val)
    (q : RationalLine K) :
    lineClass R K N (Projectivization.map g.toLinearMap g.injective q) =
      lineClass R K M q := by
  rw [← Projectivization.mk_rep q, Projectivization.map_mk,
    kp_cusp_lineClass_mk, kp_cusp_lineClass_mk]
  congr 2
  apply FractionalIdeal.ext
  intro t
  change t • g q.rep ∈ N.val ↔ t • q.rep ∈ M.val
  rw [← hg, ← g.map_smul]
  constructor
  · rintro ⟨x, hx, he⟩
    exact g.injective he ▸ hx
  · intro ht
    exact Submodule.mem_map_of_mem ht

private theorem cusp_determinantClass_coordinates
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (v w : K × K) (hd : det₂ K v w ≠ 0)
    (hM : ∀ x : K × K, x ∈ M.val ↔
      ∃ s ∈ I, ∃ t ∈ J, x = s • v + t • w) :
    determinantClass R K M =
      ClassGroup.mk K (Units.mk0 I hI) * ClassGroup.mk K (Units.mk0 J hJ) := by
  have he : determinantIdeal R K M =
      FractionalIdeal.spanSingleton R⁰ (det₂ K v w) * (I * J) :=
    Subtype.ext (kp_cusp_determinantSubmodule_ideal_coordinates R K M.val I J hI hJ v w hd hM)
  rw [← map_mul, ← Units.mk0_mul I J (mul_ne_zero hI hJ)]
  unfold determinantClass
  apply (kp_cusp_class_eq_iff_scalar R K _ _ _ _).mpr
  refine ⟨(det₂ K v w)⁻¹, inv_ne_zero hd, ?_⟩
  rw [he, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
    inv_mul_cancel₀ hd, FractionalIdeal.spanSingleton_one, one_mul]

theorem kp_cusp_lineEquivalent_iff_lineClass_eq
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (q q' : RationalLine K) :
    lineEquivalent R K M.val q q' ↔ lineClass R K M q = lineClass R K M q' := by
  classical
  constructor
  · rintro ⟨g, hg, hq⟩
    rw [← hq, cusp_lineClass_map R K M M g hg]
  · intro hq
    let v := q.rep
    let v' := q'.rep
    obtain ⟨I, J, w, hI, hJ, hIv, hd, hM, _, e, he⟩ :=
      kp_cusp_line_adapted_ideal_splitting R K M v q.rep_nonzero
    obtain ⟨I', J', w', hI', hJ', hIv', hd', hM', _, e', he'⟩ :=
      kp_cusp_line_adapted_ideal_splitting R K M v' q'.rep_nonzero
    have hCI : ClassGroup.mk K (Units.mk0 I hI) = ClassGroup.mk K (Units.mk0 I' hI') := by
      have hi : I = coefficientIdeal R K M v q.rep_nonzero := Subtype.ext hIv
      have hi' : I' = coefficientIdeal R K M v' q'.rep_nonzero := Subtype.ext hIv'
      unfold lineClass at hq
      change ClassGroup.mk K (Units.mk0 (coefficientIdeal R K M v q.rep_nonzero) _) =
        ClassGroup.mk K (Units.mk0 (coefficientIdeal R K M v' q'.rep_nonzero) _) at hq
      simpa only [← hi, ← hi'] using hq
    have hCJ : ClassGroup.mk K (Units.mk0 J hJ) = ClassGroup.mk K (Units.mk0 J' hJ') := by
      have h₁ := cusp_determinantClass_coordinates R K M I J hI hJ v w hd hM
      have h₂ := cusp_determinantClass_coordinates R K M I' J' hI' hJ' v' w' hd' hM'
      rw [hCI] at h₁
      exact mul_left_cancel (h₁.symm.trans h₂)
    obtain ⟨eI⟩ := (kp_cusp_fractional_ideal_equiv_iff R K I I' hI hI').mpr
      ((kp_cusp_class_eq_iff_scalar R K I I' hI hI').mp hCI)
    obtain ⟨eJ⟩ := (kp_cusp_fractional_ideal_equiv_iff R K J J' hJ hJ').mpr
      ((kp_cusp_class_eq_iff_scalar R K J J' hJ hJ').mp hCJ)
    let f := (e.symm.trans (eI.prodCongr eJ)).trans e'
    letI : Submodule.IsFullLattice K M.val := M.property
    obtain ⟨g, ⟨hg, hgM⟩, _⟩ :=
      kp_cusp_full_lattice_equiv_extension R K (K × K) (K × K) M.val M.val f
    refine ⟨g, hgM, ?_⟩
    have hIb : I.val ≠ ⊥ := by
      intro h
      apply hI
      apply Subtype.ext
      exact h.trans FractionalIdeal.coe_zero.symm
    obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff I.val).mp hIb
    let s : I := ⟨t, ht⟩
    have htv : t • v ≠ 0 := smul_ne_zero ht0 q.rep_nonzero
    have hsi : (eI s : K) ≠ 0 := by
      intro hz
      have hsz : eI s = 0 := Subtype.ext hz
      have hs : s = (0 : I.val) := eI.injective (hsz.trans (map_zero eI).symm)
      exact ht0 (congrArg Subtype.val hs)
    have hgv : g (t • v) = (eI s : K) • v' := by
      have h := hg (e (s, (0 : J.val)))
      have hleft : (e (s, (0 : J.val)) : K × K) = t • v := by simpa using he s (0 : J.val)
      have hright : (f (e (s, (0 : J.val))) : K × K) = (eI s : K) • v' := by
        simp only [f, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.prodCongr_apply, map_zero]
        have hz : eJ (0 : J.val) = (0 : J'.val) := map_zero eJ
        rw [hz]
        simpa using he' (eI s) (0 : J'.val)
      rwa [hleft, hright] at h
    have hqv : Projectivization.mk K (t • v) htv = q := by
      rw [← Projectivization.mk_rep q]
      apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
      exact ⟨Units.mk0 t ht0, rfl⟩
    rw [← hqv, Projectivization.map_mk, ← Projectivization.mk_rep q']
    apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
    exact ⟨Units.mk0 (eI s : K) hsi, hgv.symm⟩

private theorem cusp_coordinate_isLattice
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Submodule.IsFullLattice K (coordinateLattice R K I J) := by
  have hn : ∀ L : FractionalIdeal R⁰ K, L ≠ 0 → ∃ t ∈ L, t ≠ (0 : K) := by
    intro L hL
    apply (Submodule.ne_bot_iff L.val).mp
    intro h
    exact hL (Subtype.ext (h.trans FractionalIdeal.coe_zero.symm))
  obtain ⟨s, hs, hs0⟩ := hn I hI
  obtain ⟨t, ht, ht0⟩ := hn J hJ
  have : Submodule.IsLattice K (coordinateLattice R K I J) :=
    Submodule.IsLattice.of_fg K ((FractionalIdeal.fg_of_isNoetherianRing le_rfl I).prod
      (FractionalIdeal.fg_of_isNoetherianRing le_rfl J))
  refine ⟨?_⟩
  apply top_unique
  intro x _
  have h₁ : ((s, 0) : K × K) ∈ coordinateLattice R K I J :=
    ⟨hs, Submodule.zero_mem _⟩
  have h₂ : ((0, t) : K × K) ∈ coordinateLattice R K I J :=
    ⟨Submodule.zero_mem _, ht⟩
  have he : x = (x.1 / s) • (s, 0) + (x.2 / t) • (0, t) := by
    ext <;> simp [hs0, ht0]
  rw [he]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span h₁))
    (Submodule.smul_mem _ _ (Submodule.subset_span h₂))

theorem kp_cusp_lineClass_surjective
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) :
    Function.Surjective (lineClass R K M) := by
  classical
  intro c
  refine ClassGroup.induction K (fun U => ?_) c
  let I : FractionalIdeal R⁰ K := U.val
  have hI : I ≠ 0 := U.ne_zero
  let D := determinantIdeal R K M
  have hD : D ≠ 0 := by
    intro h
    apply kp_cusp_determinantSubmodule_ne_bot R K M
    exact (congrArg Subtype.val h).trans FractionalIdeal.coe_zero
  let J := D * I⁻¹
  have hJ : J ≠ 0 := mul_ne_zero hD (inv_ne_zero hI)
  let N : FullLattice R K :=
    ⟨coordinateLattice R K I J, cusp_coordinate_isLattice R K I J hI hJ⟩
  have hNI : determinantIdeal R K N = D := by
    have h₁ := kp_cusp_determinantSubmodule_coordinateLattice R K I J
    apply Subtype.ext
    change determinantSubmodule R K (coordinateLattice R K I J) = D.val
    rw [h₁]
    have he : I * J = D := by
      dsimp [J]
      rw [mul_comm D, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
    rw [he]
  have hNC : determinantClass R K N = determinantClass R K M := by
    unfold determinantClass
    congr 1
    exact Units.ext hNI
  obtain ⟨g, hg⟩ := (kp_cusp_latticeEquivalent_iff_determinantClass_eq R K N M).mpr hNC
  have hv : ((1, 0) : K × K) ≠ 0 := by simp
  let q := Projectivization.mk K ((1, 0) : K × K) hv
  refine ⟨Projectivization.map g.toLinearMap g.injective q, ?_⟩
  rw [cusp_lineClass_map R K N M g hg, kp_cusp_lineClass_mk]
  have hcoeff : coefficientIdeal R K N ((1, 0) : K × K) hv = I := by
    apply FractionalIdeal.ext
    intro t
    change t • ((1, 0) : K × K) ∈ coordinateLattice R K I J ↔ t ∈ I
    simp [coordinateLattice, Submodule.mem_prod]
  congr 1
  exact Units.ext hcoeff

theorem kp_cusp_lineOrbit_classGroup_equiv
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) :
    ∃ e : Quotient (lineSetoid R K M.val) ≃ ClassGroup R,
      ∀ q : RationalLine K,
        e (Quotient.mk (lineSetoid R K M.val) q) = lineClass R K M q := by
  classical
  let f : Quotient (lineSetoid R K M.val) → ClassGroup R :=
    Quotient.lift (lineClass R K M) (fun q q' h =>
      (kp_cusp_lineEquivalent_iff_lineClass_eq R K M q q').mp h)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro q q' h
      exact Quotient.sound ((kp_cusp_lineEquivalent_iff_lineClass_eq R K M q q').mpr h)
    · intro c
      obtain ⟨q, hq⟩ := kp_cusp_lineClass_surjective R K M c
      exact ⟨Quotient.mk _ q, hq⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

theorem kp_cusp_numberField_finite_lineOrbits
    (F : Type*) [Field F] [NumberField F]
    (M : FullLattice (NumberField.RingOfIntegers F) F) :
    Finite (Quotient (lineSetoid (NumberField.RingOfIntegers F) F M.val)) := by
  obtain ⟨e, _⟩ := kp_cusp_lineOrbit_classGroup_equiv (NumberField.RingOfIntegers F) F M
  exact Finite.of_injective e e.injective

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.PGL.Cusps.ParabolicStabilizers
section








section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspParabolicLattices

abbrev Plane (F : Type*) := Fin 2 → F
abbrev ProjectiveGroup (F : Type*) [Field F] := Matrix.ProjGenLinGroup (Fin 2) F
abbrev IntegralOrder (F : Type*) [Field F] [NumberField F] := NumberField.RingOfIntegers F

def Upper {F : Type*} [Field F] (g : ProjectiveGroup F) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
    Matrix.ProjGenLinGroup.mk A = g ∧ (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0

def TranslationParameter {F : Type*} [Field F] (S : Subgroup (ProjectiveGroup F))
    (x : F) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
    Matrix.ProjGenLinGroup.mk A ∈ S ∧
    (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    (A : Matrix (Fin 2) (Fin 2) F) 0 0 = (A : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
    (A : Matrix (Fin 2) (Fin 2) F) 0 1 = x * (A : Matrix (Fin 2) (Fin 2) F) 0 0

def RatioParameter {F : Type*} [Field F] (S : Subgroup (ProjectiveGroup F))
    (u : Fˣ) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
    Matrix.ProjGenLinGroup.mk A ∈ S ∧
    (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    (A : Matrix (Fin 2) (Fin 2) F) 0 0 = (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1

 theorem diagonal_ne_zero {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (h : A 1 0 = 0) :
    A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  constructor <;> intro hz <;> exact A.det_ne_zero (by simp [Matrix.det_fin_two, h, hz])
private theorem ratio_eq {F : Type*} [Field F]
    (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    A 0 0 / A 1 1 = B 0 0 / B 1 1 := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
  simp
  rw [mul_div_mul_right _ _ (Units.ne_zero u)]
 def representative {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) :=
  Classical.choose (hS g g.property)
private theorem representative_mk {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) :
    Matrix.ProjGenLinGroup.mk (representative S hS g) = g :=
  (Classical.choose_spec (hS g g.property)).1
 theorem representative_upper {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) :
    representative S hS g 1 0 = 0 :=
  (Classical.choose_spec (hS g g.property)).2
 def ratioValue {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) : F :=
  representative S hS g 0 0 / representative S hS g 1 1
private theorem ratioValue_formula {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : Matrix.ProjGenLinGroup.mk A = g) :
    ratioValue S hS g = A 0 0 / A 1 1 :=
  ratio_eq _ _ ((representative_mk S hS g).trans hA.symm)
 theorem ratioValue_one {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) :
    ratioValue S hS 1 = 1 := by
  rw [ratioValue_formula S hS 1 1 (by simp)]
  simp
 theorem ratioValue_mul {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g h : S) :
    ratioValue S hS (g*h) = ratioValue S hS g * ratioValue S hS h := by
  let A := representative S hS g
  let B := representative S hS h
  have hA : A 1 0 = 0 := representative_upper S hS g
  have hB : B 1 0 = 0 := representative_upper S hS h
  rw [ratioValue_formula S hS (g*h) (A*B) (by
    rw [map_mul, representative_mk, representative_mk]; rfl)]
  change (A*B) 0 0 / (A*B) 1 1 = (A 0 0 / A 1 1) * (B 0 0 / B 1 1)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB,
    mul_zero, zero_mul, add_zero, zero_add]
  exact mul_div_mul_comm _ _ _ _

 def upperRatio {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) : S →* Fˣ where
  toFun g := Units.mk0 (ratioValue S hS g) (by
    exact div_ne_zero (diagonal_ne_zero _ (representative_upper S hS g)).1
      (diagonal_ne_zero _ (representative_upper S hS g)).2)
  map_one' := by apply Units.ext; exact ratioValue_one S hS
  map_mul' g h := by apply Units.ext; exact ratioValue_mul S hS g h

private theorem upperRatio_formula {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : Matrix.ProjGenLinGroup.mk A = g)
    (hu : A 1 0 = 0) : A 0 0 = (upperRatio S hS g : F) * A 1 1 := by
  change A 0 0 = ratioValue S hS g * A 1 1
  rw [ratioValue_formula S hS g A hA]
  exact (div_mul_cancel₀ _ (diagonal_ne_zero A hu).2).symm

 def cuspTranslationMatrix {F : Type*} [Field F] (x : F) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [Matrix.det_fin_two])
 theorem translationMatrix_mul {F : Type*} [Field F] (x y : F) :
    cuspTranslationMatrix (x+y) = cuspTranslationMatrix x * cuspTranslationMatrix y := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

 def cuspTranslation {F : Type*} [Field F] : Multiplicative F →* ProjectiveGroup F where
  toFun x := Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix x.toAdd)
  map_one' := by
    change Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix 0) = 1
    have h : cuspTranslationMatrix (0 : F) = 1 := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [cuspTranslationMatrix]
    rw [h, map_one]
  map_mul' x y := by
    change Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix (x.toAdd+y.toAdd)) = _
    rw [translationMatrix_mul, map_mul]

private theorem cuspTranslation_injective {F : Type*} [Field F] :
    Function.Injective (cuspTranslation (F := F)) := by
  intro x y h
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h00 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) F => A 0 0) hu
  have h01 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) F => A 0 1) hu
  simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  change x.toAdd = y.toAdd
  simpa only [h00, Units.val_one, mul_one] using h01

 def cuspTranslationLattice {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F)) : AddSubgroup F :=
  (S.comap cuspTranslation).toAddSubgroup

 def cuspTranslationInclusion {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F)) :
    Multiplicative (cuspTranslationLattice S) →* S where
  toFun x := ⟨cuspTranslation (Multiplicative.ofAdd (x.toAdd : F)), x.toAdd.property⟩
  map_one' := by apply Subtype.ext; exact map_one cuspTranslation
  map_mul' x y := by apply Subtype.ext; exact map_mul cuspTranslation _ _
private theorem cuspTranslationInclusion_injective {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F)) :
    Function.Injective (cuspTranslationInclusion S) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact cuspTranslation_injective (congrArg Subtype.val h)

private theorem cuspTranslationInclusion_formula {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F)) (x : cuspTranslationLattice S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = cuspTranslationInclusion S (Multiplicative.ofAdd x)) :
    A 1 0 = 0 ∧ A 0 0 = A 1 1 ∧ A 0 1 = (x : F) * A 0 0 := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h.symm
  change cuspTranslationMatrix (x : F) * Matrix.GeneralLinearGroup.scalar (Fin 2) u = A at hu
  rw [← hu]
  simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
private theorem ratio_one_translation {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g)
    (g : S) (hg : upperRatio S hS g = 1) :
    ∃ x : F, cuspTranslation (Multiplicative.ofAdd x) = g := by
  obtain ⟨A, hA, hu⟩ := hS g g.property
  have hn : A 1 1 ≠ 0 := by
    intro hz; exact A.det_ne_zero (by simp [Matrix.det_fin_two, hu, hz])
  have hd : A 0 0 = A 1 1 := by
    simpa only [hg, Units.val_one, one_mul] using upperRatio_formula S hS g A hA hu
  refine ⟨A 0 1 / A 1 1, ?_⟩
  change Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix (A 0 1 / A 1 1)) = g
  rw [← hA, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 (A 1 1) hn, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd, hu, hn]

private theorem cuspTranslationInclusion_range {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) :
    (cuspTranslationInclusion S).range = (upperRatio S hS).ker := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Units.ext
    have hf := upperRatio_formula S hS (cuspTranslationInclusion S x)
      (cuspTranslationMatrix (x.toAdd : F)) rfl (by simp [cuspTranslationMatrix])
    simpa [cuspTranslationMatrix] using hf.symm
  · intro hg
    obtain ⟨x, hx⟩ := ratio_one_translation S hS g hg
    have hxm : x ∈ cuspTranslationLattice S := by
      change cuspTranslation (Multiplicative.ofAdd x) ∈ S
      rw [hx]; exact g.property
    refine ⟨Multiplicative.ofAdd ⟨x, hxm⟩, ?_⟩
    apply Subtype.ext
    exact hx

theorem parabolic_exact_sequence
    {F : Type*} [Field F] (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) :
    ∃ (L : AddSubgroup F) (E : Subgroup Fˣ)
      (ι : Multiplicative L →* S) (ρ : S →* E),
      (∀ x : F, x ∈ L ↔ TranslationParameter S x) ∧
      (∀ u : Fˣ, u ∈ E ↔ RatioParameter S u) ∧
      Function.Injective ι ∧ Function.Surjective ρ ∧ ι.range = ρ.ker ∧
      (∀ x : L, ∀ A : Matrix.GeneralLinearGroup (Fin 2) F,
        Matrix.ProjGenLinGroup.mk A = (ι (Multiplicative.ofAdd x) : ProjectiveGroup F) →
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) F) 0 0 = (A : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
        (A : Matrix (Fin 2) (Fin 2) F) 0 1 = (x : F) * (A : Matrix (Fin 2) (Fin 2) F) 0 0) ∧
      (∀ g : S, ∀ A : Matrix.GeneralLinearGroup (Fin 2) F,
        Matrix.ProjGenLinGroup.mk A = (g : ProjectiveGroup F) →
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
        (A : Matrix (Fin 2) (Fin 2) F) 0 0 = ((ρ g : Fˣ) : F) *
          (A : Matrix (Fin 2) (Fin 2) F) 1 1) := by
  let r := upperRatio S hS
  refine ⟨cuspTranslationLattice S, r.range, cuspTranslationInclusion S,
    r.rangeRestrict, ?_, ?_, cuspTranslationInclusion_injective S,
    r.rangeRestrict_surjective, ?_, cuspTranslationInclusion_formula S,
    upperRatio_formula S hS⟩
  · intro x
    constructor
    · intro hx
      refine ⟨cuspTranslationMatrix x, hx, ?_⟩
      simp [cuspTranslationMatrix]
    · rintro ⟨A, hA, hu, hd, hx⟩
      change cuspTranslation (Multiplicative.ofAdd x) ∈ S
      have hn : A 0 0 ≠ 0 := (diagonal_ne_zero A hu).1
      have he : Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix x) =
          Matrix.ProjGenLinGroup.mk A := by
        rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
        refine ⟨Units.mk0 (A 0 0) hn, ?_⟩
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two, hu, hd, hx]
      change Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix x) ∈ S
      rw [he]
      exact hA
  · intro u
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨A, hA, hu⟩ := hS g g.property
      refine ⟨A, hA.symm ▸ g.property, hu, ?_⟩
      rw [← hg]
      exact upperRatio_formula S hS g A hA hu
    · rintro ⟨A, hA, hu, hd⟩
      let g : S := ⟨Matrix.ProjGenLinGroup.mk A, hA⟩
      refine ⟨g, ?_⟩
      apply Units.ext
      apply mul_right_cancel₀ (diagonal_ne_zero A hu).2
      exact (upperRatio_formula S hS g A rfl hu).symm.trans hd
  · rw [cuspTranslationInclusion_range S hS]
    ext g
    simp [r]

end DedekindZetaZeroFree.KPCuspParabolicLattices

end

end

section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspParabolicLattices

variable (F : Type*) [Field F] [NumberField F]

def FullLattice (M : Submodule (IntegralOrder F) (Plane F)) : Prop :=
  Module.Finite (IntegralOrder F) M ∧ Submodule.span F (M : Set (Plane F)) = ⊤

def LatticeAutomorphisms (M : Submodule (IntegralOrder F) (Plane F)) :
    Subgroup (ProjectiveGroup F) :=
  Subgroup.closure {g | ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
    Matrix.ProjGenLinGroup.mk A = g ∧
      ∀ v : Plane F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M}

def StandardCusp : Projectivization F (Plane F) :=
  Projectivization.mk F ![1, 0] (by simp [Matrix.cons_val_zero])

def CuspSubgroup (Γ : Subgroup (ProjectiveGroup F))
    (q : Projectivization F (Plane F)) (σ : ProjectiveGroup F) :
    Subgroup (ProjectiveGroup F) :=
  (Γ ⊓ MulAction.stabilizer (ProjectiveGroup F) q).map (MulAut.conj σ⁻¹).toMonoidHom

def IntegralUnits : Subgroup Fˣ :=
  (Units.map (algebraMap (IntegralOrder F) F).toMonoidHom).range

end DedekindZetaZeroFree.KPCuspParabolicLattices

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FractionalResidues.QuotientModule
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped nonZeroDivisors

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

abbrev fractionalResidueDenominator (m : Ideal R) (I : FractionalIdeal R⁰ K) :
    Submodule R (I : Submodule R K) :=
  Submodule.comap (I : Submodule R K).subtype
    (((m : FractionalIdeal R⁰ K) * I : FractionalIdeal R⁰ K) : Submodule R K)

abbrev fractionalResidueModule (m : Ideal R) (I : FractionalIdeal R⁰ K) :=
  (I : Submodule R K) ⧸ fractionalResidueDenominator m I

theorem fractionalResidue_mul_le (m : Ideal R) (I : FractionalIdeal R⁰ K) :
    (((m : FractionalIdeal R⁰ K) * I : FractionalIdeal R⁰ K) : Submodule R K) ≤
      (I : Submodule R K) := by
  change (m : FractionalIdeal R⁰ K) * I ≤ I
  apply FractionalIdeal.mul_le.mpr
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
  change (algebraMap R K) r * b ∈ (I : Submodule R K)
  simpa only [Algebra.smul_def] using (I : Submodule R K).smul_mem r hb

theorem fractionalResidueModule_isTorsionBySet (m : Ideal R)
    (I : FractionalIdeal R⁰ K) :
    Module.IsTorsionBySet R (fractionalResidueModule m I) (m : Set R) := by
  apply (Module.isTorsionBySet_quotient_iff _ _).mpr
  intro x r hr
  change (r • (x : K)) ∈ (m : FractionalIdeal R⁰ K) * I
  simpa only [Algebra.smul_def] using
    FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩) x.property

noncomputable instance fractionalResidueModuleModule (m : Ideal R)
    (I : FractionalIdeal R⁰ K) : Module (R ⧸ m) (fractionalResidueModule m I) :=
  (fractionalResidueModule_isTorsionBySet m I).module

@[simp] theorem fractionalResidueModule_mk_smul_mk (m : Ideal R)
    (I : FractionalIdeal R⁰ K) (r : R) (x : (I : Submodule R K)) :
    Ideal.Quotient.mk m r •
        Submodule.Quotient.mk (p := fractionalResidueDenominator m I) x =
      Submodule.Quotient.mk (p := fractionalResidueDenominator m I) (r • x) := by
  rw [(fractionalResidueModule_isTorsionBySet m I).mk_smul]
  rfl

end

end DedekindZetaZeroFree.Hecke

end
