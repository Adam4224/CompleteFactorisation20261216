-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0238
public import DZ436.P0367
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Tactic
public import DZ436.P0213

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.Sextic.ArtinCharacter
section






open scoped NumberField Classical
open NumberField IsDedekindDomain AlgebraicNumberTheory.Valuations

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.PrimitiveRay

variable {F : Type} [Field F] [NumberField F]

 theorem six_ne_zero : (6 : F) ≠ 0 := by norm_num

abbrev sexticExtension (u : Fˣ) : IntermediateField F (SeparableClosure F) :=
  KummerTheory.chosenSimpleKummerExtension F 6 six_ne_zero u

instance sexticExtension_finiteDimensional (u : Fˣ) :
    FiniteDimensional F (sexticExtension u) :=
  KummerTheory.chosenSimpleKummerExtension_finiteDimensional F 6 six_ne_zero u

instance sexticExtension_numberField (u : Fˣ) : NumberField (sexticExtension u) :=
  NumberField.of_module_finite F (sexticExtension u)

theorem sexticExtension_isAbelianGalois (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (u : Fˣ) : IsAbelianGalois F (sexticExtension u) :=
  KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F 6 six_ne_zero
    ⟨ζ ^ 2, (mem_primitiveRoots (by decide)).2
      (hζ.pow (by decide) (by decide : 12 = 2 * 6))⟩ u

def sexticRootCharacter (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : F →+* ℂ) (u : Fˣ) :
    (sexticExtension u ≃ₐ[F] sexticExtension u) →* ℂˣ :=
  let hμ : (primitiveRoots 6 F).Nonempty :=
    ⟨ζ ^ 2, (mem_primitiveRoots (by decide)).2
      (hζ.pow (by decide) (by decide : 12 = 2 * 6))⟩
  let descent : rootsOfUnity 6 (sexticExtension u) ≃* rootsOfUnity 6 F :=
    (rootsOfUnityEquivOfPrimitiveRoots (algebraMap F (sexticExtension u)).injective hμ).symm
  let transport : rootsOfUnity 6 (sexticExtension u) →* ℂˣ :=
    (Units.map σ.toMonoidHom).comp ((rootsOfUnity 6 F).subtype.comp descent.toMonoidHom)
  transport.comp ((KummerTheory.nthRootsSubgroupEquivRootsOfUnity
    (sexticExtension u) 6).toMonoidHom.comp
      (KummerTheory.chosenSimpleKummerRootCharacter F 6 six_ne_zero hμ u))

def sexticArtinCharacter (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : F →+* ℂ) (u : Fˣ) : IdeleClassGroup F →ₜ* ℂˣ :=
  letI := sexticExtension_isAbelianGalois ζ hζ u
  let κ : (sexticExtension u ≃ₐ[F] sexticExtension u) →ₜ* ℂˣ :=
    { sexticRootCharacter ζ hζ σ u with
      continuous_toFun := continuous_of_discreteTopology }
  κ.comp (GlobalClassFieldTheory.Reciprocity.globalNormResidueContinuousMonoidHom
    F (sexticExtension u))

theorem sexticArtinCharacter_apply (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : F →+* ℂ) (u : Fˣ) (c : IdeleClassGroup F) :
    sexticArtinCharacter ζ hζ σ u c =
      sexticRootCharacter ζ hζ σ u
        (letI := sexticExtension_isAbelianGalois ζ hζ u
         GlobalClassFieldTheory.Reciprocity.globalNormResidueContinuousMonoidHom
           F (sexticExtension u) c) := rfl

theorem sexticArtinCharacter_pow_six (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : F →+* ℂ) (u : Fˣ) (c : IdeleClassGroup F) :
    sexticArtinCharacter ζ hζ σ u c ^ 6 = 1 := by
  rw [sexticArtinCharacter_apply]
  unfold sexticRootCharacter
  simp only [MonoidHom.comp_apply]
  rw [← map_pow]
  rw [show ((rootsOfUnity 6 F).subtype _) ^ 6 = 1 from
    (mem_rootsOfUnity _ _).mp (Subtype.property _), map_one]

theorem sexticArtinCharacter_prime_eq_inverse_arithmetic
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (σ : F →+* ℂ)
    (u : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
    sexticArtinCharacter ζ hζ σ u
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) (IdeleGroup.finitePrimeIdele v)) =
      (sexticRootCharacter ζ hζ σ u
        (letI := sexticExtension_isAbelianGalois ζ hζ u
         GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
           (K := F) (L := sexticExtension u) v))⁻¹ := by
  letI := sexticExtension_isAbelianGalois ζ hζ u
  rw [sexticArtinCharacter_apply]
  change sexticRootCharacter ζ hζ σ u
    (GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom F (sexticExtension u)
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) (IdeleGroup.finitePrimeIdele v))) = _
  have he := DFunLike.congr_fun
    (GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
      (K := F) (L := sexticExtension u)) (IdeleGroup.finitePrimeIdele v)
  change GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom F (sexticExtension u) _ = _ at he
  rw [he]
  simp only [GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin,
    GlobalClassFieldTheory.Reciprocity.arithmeticGlobalArtinMonoidHom_apply, map_inv, inv_inv]

private theorem valuation_six (v : HeightOneSpectrum (𝓞 F))
    (hSix : (Ideal.absNorm v.asIdeal).Coprime 6) : v.valuation F (6 : F) = 1 := by
  change v.valuation F (algebraMap (𝓞 F) F (6 : 𝓞 F)) = 1
  apply (v.valuation_eq_one_iff_notMem (K := F)).mpr
  intro h6
  have he := Nat.gcd_eq_gcd_ab (Ideal.absNorm v.asIdeal) 6
  rw [hSix.gcd_eq_one] at he
  have he' : (1 : 𝓞 F) = (Ideal.absNorm v.asIdeal : 𝓞 F) *
      (Nat.gcdA (Ideal.absNorm v.asIdeal) 6 : 𝓞 F) +
      6 * (Nat.gcdB (Ideal.absNorm v.asIdeal) 6 : 𝓞 F) := by exact_mod_cast he
  apply v.isPrime.ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  rw [he']
  exact v.asIdeal.add_mem
    (v.asIdeal.mul_mem_right _ (Ideal.absNorm_mem v.asIdeal))
    (v.asIdeal.mul_mem_right _ h6)

private theorem frob_congruence {E : Type} [Field E] [NumberField E]
    [Algebra F E] [IsAbelianGalois F E] (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension (HeightOneSpectrum.adicAbv F v) E)
    (g : E ≃ₐ[F] E)
    (hg : IsArithFrobAt (𝓞 F) g (finitePlaceExtensionCentre (K := F) (L := E) v w).asIdeal)
    (b : E) (hb : w.val b = 1) (hgb : w.val (g b) = 1) :
    w.val (g b - b ^ Ideal.absNorm v.asIdeal) < 1 := by
  let W := finitePlaceExtensionCentre (K := F) (L := E) v w
  have hbW : W.valuation E b ≤ 1 := by
    have hm : b ∈ finitePlaceExtensionValuationSubring (K := F) (L := E) v w := by
      change w.val b ≤ 1
      exact hb.le
    rw [finitePlaceExtensionValuationSubring_eq_localization,
      W.valuationSubringAtPrime_eq_valuationSubring] at hm
    exact hm
  obtain ⟨n, d, hnd⟩ := W.exists_primeCompl_mul_eq_of_integer b hbW
  have hd : w.val (algebraMap (𝓞 E) E d.val) = 1 := by
    have hn : d.val ∉ W.asIdeal := d.property
    have hle := ringOfIntegers_mem_finitePlaceExtensionValuationSubring (K := F) (L := E) v w d.val
    change w.val (d.val : E) ≤ 1 at hle
    have hnot : ¬ w.val (d.val : E) < 1 := by
      rw [← mem_finitePlaceExtensionCentreIdeal_iff]
      exact hn
    exact le_antisymm hle (le_of_not_gt hnot)
  have hcon (a : 𝓞 E) : w.val (g (a : E) - (a : E)^Ideal.absNorm v.asIdeal) < 1 := by
    have h := hg a
    have hover := finitePlaceExtensionCentre_liesOver (K := F) (L := E) v w
    rw [← hover.over] at h
    have hcard : Nat.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [hcard] at h
    have h' := (mem_finitePlaceExtensionCentreIdeal_iff (K := F) (L := E) v w ((NumberField.RingOfIntegers.mapAlgEquiv g) a - a ^ Ideal.absNorm v.asIdeal)).mp h
    exact h'
  have he : (g b - b ^ Ideal.absNorm v.asIdeal) * (d.val : E)^Ideal.absNorm v.asIdeal =
      (g (n : E) - (n : E)^Ideal.absNorm v.asIdeal) +
        g b * ((d.val : E)^Ideal.absNorm v.asIdeal - g (d.val : E)) := by
    have hgnd := congrArg g hnd
    simp only [map_mul] at hgnd
    have hpow := congrArg (fun x : E => x ^ Ideal.absNorm v.asIdeal) hnd
    rw [mul_pow] at hpow
    linear_combination hgnd - hpow
  have hna := LubinTate.Valuations.strong_triangle_of_nonarchimedean w.val (finitePlaceExtension_nonarchimedean (K := F) (L := E) v w)
  have hlt : w.val ((g b - b ^ Ideal.absNorm v.asIdeal) * (d.val : E)^Ideal.absNorm v.asIdeal) < 1 := by
    rw [he]
    apply lt_of_le_of_lt (hna _ _) (max_lt (hcon n) ?_)
    rw [map_mul, hgb, one_mul, AbsoluteValue.map_sub]
    exact hcon d.val
  simpa only [map_mul, map_pow, hd, one_pow, mul_one] using hlt

theorem sexticArtinCharacter_prime (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : F →+* ℂ) (u : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hSix : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hu : v.valuation F (u : F) = 1) :
    ∃ j : Fin 6,
      v.valuation F ((u : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
        (ζ ^ 2) ^ j.val) < 1 ∧
      (sexticArtinCharacter ζ hζ σ u
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
          (IdeleGroup.finitePrimeIdele v)) : ℂ) = (σ ((ζ ^ 2) ^ j.val))⁻¹ := by
  have hn := valuation_six v hSix
  let hμ : (primitiveRoots 6 F).Nonempty := ⟨ζ^2, (mem_primitiveRoots (by decide)).2 (hζ.pow (by decide) (by decide : 12 = 2 * 6))⟩
  letI := sexticExtension_isAbelianGalois ζ hζ u
  let w := chosenFinitePlaceExtension (L := sexticExtension u) v
  let W := finitePlaceExtensionCentre (K := F) (L := sexticExtension u) v w
  let g := GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin (K := F) (L := sexticExtension u) v
  let beta := KummerTheory.chosenSimpleKummerRootUnit F 6 six_ne_zero u
  let descent : rootsOfUnity 6 (sexticExtension u) ≃* rootsOfUnity 6 F := (rootsOfUnityEquivOfPrimitiveRoots (algebraMap F (sexticExtension u)).injective hμ).symm
  let r := descent (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (sexticExtension u) 6 (KummerTheory.chosenSimpleKummerRootCharacter F 6 six_ne_zero hμ u g))
  have hr : Units.map (algebraMap F (sexticExtension u)).toMonoidHom r.val = KummerTheory.rootQuotient (K := F) (L := sexticExtension u) beta g := by
    have he := (rootsOfUnityEquivOfPrimitiveRoots (algebraMap F (sexticExtension u)).injective hμ).apply_symm_apply (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (sexticExtension u) 6 (KummerTheory.chosenSimpleKummerRootCharacter F 6 six_ne_zero hμ u g))
    have he' := congrArg (fun z : rootsOfUnity 6 (sexticExtension u) => z.val) he
    change Units.map (algebraMap F (sexticExtension u)).toMonoidHom r.val = (KummerTheory.chosenSimpleKummerRootCharacter F 6 six_ne_zero hμ u g).val at he'
    rw [KummerTheory.chosenSimpleKummerRootCharacter_apply F 6 six_ne_zero hμ u g] at he'
    exact he'
  have hrpow : (r.val : F)^6 = 1 := by
    have hh := (mem_rootsOfUnity _ _).mp r.property
    exact congrArg Units.val hh
  obtain ⟨j, hj, hjr⟩ := (hζ.pow (by decide) (by decide : 12 = 2 * 6)).eq_pow_of_pow_eq_one hrpow
  refine ⟨⟨j,hj⟩, ?_, ?_⟩
  · have hunram := KummerTheory.chosenSimpleKummerExtension_isUnramifiedAt_at_all_finitePlacesAbove_of_valuation_eq_one (K := F) 6 six_ne_zero hμ u v hu hn W (finitePlaceBelow_finitePlaceExtensionCentre v w)
    have hg : IsArithFrobAt (𝓞 F) g W.asIdeal := by
      dsimp only [g]
      rw [ClassFieldTheory.GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt (K := F) (L := sexticExtension u) v W (finitePlaceExtensionCentre_liesOver v w) hunram]
      exact IsArithFrobAt.arithFrobAt (𝓞 F) (sexticExtension u ≃ₐ[F] sexticExtension u) W.asIdeal
    have hbeta : (beta : sexticExtension u)^6 = algebraMap F (sexticExtension u) (u : F) := congrArg Units.val (KummerTheory.chosenSimpleKummerRootUnit_pow F 6 six_ne_zero u)
    have huabs : HeightOneSpectrum.adicAbv F v (u : F) = 1 := by
      simp only [HeightOneSpectrum.adicAbv_def, hu]
      simp
    have hbabs : w.val (beta : sexticExtension u) = 1 := by
      apply (pow_eq_one_iff_of_nonneg (w.val.nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp
      rw [← map_pow, hbeta, w.property, huabs]
    have hgbabs : w.val (g (beta : sexticExtension u)) = 1 := by
      apply (pow_eq_one_iff_of_nonneg (w.val.nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp
      rw [← map_pow, ← map_pow, hbeta, AlgEquiv.commutes, w.property, huabs]
    have hc := frob_congruence v w g hg (beta : sexticExtension u) hbabs hgbabs
    have hq : Ideal.absNorm v.asIdeal = 6 * ((Ideal.absNorm v.asIdeal - 1) / 6) + 1 := by
      have hd := AlgebraicNumberTheory.PowerResidueSymbols.dvd_absNorm_sub_one_of_primitiveRoots F v 6 hμ hSix
      have he := Nat.mul_div_cancel' hd
      have hnq := HeightOneSpectrum.one_lt_absNorm v
      change 6 * ((Ideal.absNorm v.asIdeal - 1) / 6) = Ideal.absNorm v.asIdeal - 1 at he
      omega
    have hroot : g (beta : sexticExtension u) = algebraMap F (sexticExtension u) (r.val : F) * (beta : sexticExtension u) := by
      have he := congrArg Units.val hr
      change algebraMap F (sexticExtension u) (r.val : F) = g (beta : sexticExtension u) / (beta : sexticExtension u) at he
      exact (eq_div_iff (Units.ne_zero beta)).mp he |>.symm
    have he : g (beta : sexticExtension u) - (beta : sexticExtension u)^Ideal.absNorm v.asIdeal =
        algebraMap F (sexticExtension u) ((r.val : F) - (u : F)^((Ideal.absNorm v.asIdeal - 1)/6)) * (beta : sexticExtension u) := by
      rw [hroot]
      conv_lhs => rhs; arg 2; rw [hq]
      rw [pow_add, pow_one, pow_mul, hbeta, map_sub, map_pow]
      ring
    rw [he, map_mul, hbabs, mul_one, w.property, AbsoluteValue.map_sub, ← hjr] at hc
    rw [HeightOneSpectrum.adicAbv_def] at hc
    exact (WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp (by exact_mod_cast hc)
  · rw [sexticArtinCharacter_prime_eq_inverse_arithmetic]
    have hval : (sexticRootCharacter ζ hζ σ u g : ℂ) = σ (r.val : F) := rfl
    rw [Units.val_inv_eq_inv_val, hval, hjr]

private theorem normResidue_unramified (E : Type) [Field E] [NumberField E]
    [Algebra F E] [IsAbelianGalois F E] (v : HeightOneSpectrum (𝓞 F))
    (hunram : ChosenFinitePlaceIsUnramified (K := F) (L := E) v)
    (t : (v.adicCompletion F)ˣ) (ht : t ∈ (v.adicCompletionIntegers F).units) :
    GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom F E
      (IdeleGroup.finitePlaceIdeleClass v t) = 1 := by
  apply GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom_finitePlaceIdeleClass_eq_one_of_localArtin_eq_one
    (K := F) (L := E) v t
  rw [← MonoidHom.mem_ker, GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_ker]
  exact adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
    (K := F) (L := E) v hunram ht

theorem sexticArtinCharacter_unramified (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : F →+* ℂ) (u : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hSix : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hu : v.valuation F (u : F) = 1)
    (t : (v.adicCompletion F)ˣ)
    (ht : t ∈ (v.adicCompletionIntegers F).units) :
    sexticArtinCharacter ζ hζ σ u (IdeleGroup.finitePlaceIdeleClass v t) = 1 := by
  let hμ : (primitiveRoots 6 F).Nonempty :=
    ⟨ζ ^ 2, (mem_primitiveRoots (by decide)).2
      (hζ.pow (by decide) (by decide : 12 = 2 * 6))⟩
  letI := sexticExtension_isAbelianGalois ζ hζ u
  have hunram := KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
    (K := F) 6 six_ne_zero hμ u v hu (valuation_six v hSix)
  rw [sexticArtinCharacter_apply]
  change sexticRootCharacter ζ hζ σ u
    (GlobalClassFieldTheory.Reciprocity.globalNormResidueMonoidHom F (sexticExtension u)
      (IdeleGroup.finitePlaceIdeleClass v t)) = 1
  rw [normResidue_unramified (sexticExtension u) v hunram t ht, map_one]

end DedekindZetaZeroFree.PrimitiveRay

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.LocalNorms.ArtinComparison
section






set_option maxRecDepth 2048

namespace DedekindZetaZeroFree.RMKummerLocalNormArtin
noncomputable section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain

theorem continuous_of_open_kernel {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [ContinuousMul H]
    (f : G →* H) (h : IsOpen (f.ker : Set G)) : Continuous f := by
  apply continuous_of_continuousAt_one f
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [h.mem_nhds (by simp)] with x hx
  change f x = 1 at hx
  simpa only [map_one] using hx

theorem arithmeticLocalArtin_ker (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) :
    (GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom F E v).ker =
      ClassFieldTheory.finitePlaceTensorNormSubgroup F E v := by
  ext t
  simp only [MonoidHom.mem_ker,
    GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply,
    inv_eq_one]
  rw [GlobalClassFieldTheory.Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm,
    ← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup (K := F) (L := E) v]
  rfl

theorem arithmeticLocalArtin_continuous (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom F E v) := by
  apply continuous_of_open_kernel
  rw [arithmeticLocalArtin_ker]
  change IsOpen ((_root_.localTensorNorm (K := F) (L := E) v).range : Set (v.adicCompletion F)ˣ)
  rw [finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup (K := F) (L := E) v]
  exact chosenFinitePlaceLocalNormSubgroup_isOpen (K := F) (L := E) v

theorem normConductorArtin_local (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin F E
      ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F
        (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F E)).symm
        (QuotientGroup.mk'
          (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
            (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F E)).congruenceSubgroup
          (IdeleGroup.finitePlaceIdeleClass v t))) =
      GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom F E v t := by
  unfold ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin
    ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
    GlobalClassFieldTheory.IdealClassFieldTheory.idealRayClassArtinMap
  simp only [MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply,
    GlobalClassFieldTheory.IdealClassFieldTheory.rayClassToNormQuotient_mk]
  exact DFunLike.congr_fun
    (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass
      (K := F) (L := E) v) t

theorem transported_normConductorArtin_local (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    (m : ClassFieldTheory.RayClassModulus F)
    (hm : m = ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F E)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    (hm.symm ▸ ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin F E :
      ClassFieldTheory.RayClassGroup m →* (E ≃ₐ[F] E))
      ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F m).symm
        (QuotientGroup.mk'
          (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F m).congruenceSubgroup
          (IdeleGroup.finitePlaceIdeleClass v t))) =
      GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom F E v t := by
  subst m
  exact normConductorArtin_local F E v t

end
end DedekindZetaZeroFree.RMKummerLocalNormArtin

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.EisensteinIntegers.PrimaryGenerators
section






namespace DedekindZetaZeroFree.Eisenstein

theorem existsUnique_primaryGenerator (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (A : I3 E) :
    ∃! x : R E, Ideal.span {x} = (A : Ideal (R E)) ∧ red3 E x = 1 := by
  haveI : IsPrincipalIdealRing (R E) := IsCyclotomicExtension.Rat.three_pid E
  classical
  obtain ⟨hA_ne, hA3⟩ := (mem_I3 E (A : Ideal (R E))).mp A.2
  set g : R E := Submodule.IsPrincipal.generator (A : Ideal (R E)) with hg
  have hspan : Ideal.span {g} = (A : Ideal (R E)) :=
    Submodule.IsPrincipal.span_singleton_generator (A : Ideal (R E))
  have hg_ne : g ≠ 0 := by
    intro h0
    refine hA_ne ?_
    rw [← hspan, h0]
    simp
  have hunit : IsUnit (red3 E g) := by
    rw [isUnit_red3_iff_span_sup_m3_eq_top, hspan, hA3]
  obtain ⟨u, hu, huniq⟩ := existsUnique_unit_mul_red3_eq_one E g hunit
  refine ⟨(u : R E) * g, ⟨?_, hu⟩, ?_⟩
  · rw [Ideal.span_singleton_mul_left_unit u.isUnit, hspan]
  · rintro y ⟨hy_span, hy_red⟩
    have hassoc : Associated g y :=
      Ideal.span_singleton_eq_span_singleton.mp (by rw [hspan, hy_span])
    obtain ⟨u', hu'⟩ := hassoc
    have hu'_red : red3 E ((u' : R E) * g) = 1 := by
      rw [mul_comm, hu', hy_red]
    have : u' = u := huniq u' hu'_red
    rw [← hu', this, mul_comm]

noncomputable def primaryGenerator (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (A : I3 E) : R E :=
  Classical.choose (existsUnique_primaryGenerator E A)

theorem primaryGenerator_ne_zero (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (A : I3 E) :
    primaryGenerator E A ≠ 0 := by
  intro h0
  obtain ⟨hspan, -⟩ := (Classical.choose_spec (existsUnique_primaryGenerator E A)).1
  obtain ⟨hA_ne, -⟩ := (mem_I3 E (A : Ideal (R E))).mp A.2
  refine hA_ne ?_
  rw [← hspan, Ideal.span_singleton_eq_bot]
  exact h0

@[simp] theorem span_primaryGenerator (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (A : I3 E) :
    Ideal.span {primaryGenerator E A} = (A : Ideal (R E)) :=
  (Classical.choose_spec (existsUnique_primaryGenerator E A)).1.1

@[simp] theorem red3_primaryGenerator (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (A : I3 E) :
    red3 E (primaryGenerator E A) = 1 :=
  (Classical.choose_spec (existsUnique_primaryGenerator E A)).1.2

@[simp] theorem primaryGenerator_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] :
    primaryGenerator E 1 = 1 := by
  refine ((Classical.choose_spec (existsUnique_primaryGenerator E 1)).2 1 ?_).symm
  exact ⟨by simp, by simp⟩

@[simp] theorem primaryGenerator_mul (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (A B : I3 E) :
    primaryGenerator E (A * B) = primaryGenerator E A * primaryGenerator E B := by
  refine ((Classical.choose_spec (existsUnique_primaryGenerator E (A * B))).2 _ ?_).symm
  refine ⟨?_, ?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton, span_primaryGenerator, span_primaryGenerator]
    rfl
  · rw [map_mul, red3_primaryGenerator, red3_primaryGenerator, one_mul]

theorem span_mem_I3_of_red3_eq_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (x : R E)
    (hx : x ≠ 0) (hx3 : red3 E x = 1) :
    Ideal.span {x} ∈ I3 E := by
  rw [mem_I3]
  refine ⟨?_, ?_⟩
  · intro h
    exact hx (Ideal.span_singleton_eq_bot.mp h)
  · rw [← isUnit_red3_iff_span_sup_m3_eq_top, hx3]
    exact isUnit_one

def primaryPrincipalIdeal (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (x : R E)
    (hx : x ≠ 0) (hx3 : red3 E x = 1) : I3 E :=
  ⟨Ideal.span {x}, span_mem_I3_of_red3_eq_one E x hx hx3⟩

@[simp] theorem primaryGenerator_primaryPrincipalIdeal (E : Type)
    [Field E] [NumberField E] [IsCyclotomicExtension {3} ℚ E]
    (x : R E) (hx : x ≠ 0) (hx3 : red3 E x = 1) :
    primaryGenerator E (primaryPrincipalIdeal E x hx hx3) = x := by
  refine ((Classical.choose_spec
    (existsUnique_primaryGenerator E (primaryPrincipalIdeal E x hx hx3))).2 x ?_).symm
  exact ⟨rfl, hx3⟩

theorem eq_of_span_eq_of_red3_eq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (x y : R E)
    (hxy : Ideal.span {x} = Ideal.span {y})
    (hx : Ideal.span {x} ≠ ⊥) (hx3 : IsUnit (red3 E x))
    (hxy3 : red3 E x = red3 E y) :
    x = y := by
  obtain ⟨u, hu⟩ :=
    (Ideal.span_singleton_eq_span_singleton.mp hxy).symm
  have hx3y : IsUnit (red3 E y) := by rw [← hxy3]; exact hx3
  have hu_red : red3 E (u : R E) = 1 := by
    have h : red3 E y * red3 E (u : R E) = red3 E y * 1 := by
      rw [mul_one, ← map_mul, hu, hxy3]
    exact (hx3y.mul_right_inj).mp h
  have hu_one : u = 1 := unit_eq_one_of_red3_eq_one E u hu_red
  rw [← hu, hu_one, Units.val_one, mul_one]

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Cubic.JacobiPrimaryGeneratorValue
section








namespace DedekindZetaZeroFree.Eisenstein

theorem mem_I3_of_sup_span_six_eq_top (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E)) (hq0 : q ≠ ⊥)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    q ∈ I3 E := by
  refine (mem_I3 E q).mpr ⟨hq0, ?_⟩
  apply top_unique
  rw [← hq6]
  apply sup_le_sup_left
  apply Ideal.span_singleton_le_span_singleton.mpr
  exact ⟨2, by norm_num⟩

def q3 (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E)) (hq0 : q ≠ ⊥)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) : I3 E :=
  ⟨q, mem_I3_of_sup_span_six_eq_top E q hq0 hq6⟩

theorem span_Jq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    Ideal.span {Jq E ω hω q hq0 hqp hq6} = q := by
  have hmem : Jq E ω hω q hq0 hqp hq6 ∈ q :=
    jacobiSum_ρq_mem E ω hω q hq0 hqp hq6
  have hle : Ideal.span {Jq E ω hω q hq0 hqp hq6} ≤ q :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  obtain ⟨B, hB⟩ := (Ideal.dvd_iff_le.mpr hle : q ∣ Ideal.span {Jq E ω hω q hq0 hqp hq6})
  have habsP : Ideal.absNorm (Ideal.span {Jq E ω hω q hq0 hqp hq6}) = residueCard E q hq0 :=
    absNorm_span_Jq E ω hω q hq0 hqp hq6
  have habsq : Ideal.absNorm q = residueCard E q hq0 := by
    letI := residueFintype E q hq0
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_eq_fintype_card
  have habs_eq : Ideal.absNorm (Ideal.span {Jq E ω hω q hq0 hqp hq6}) = Ideal.absNorm q :=
    habsP.trans habsq.symm
  have hprod : Ideal.absNorm q * Ideal.absNorm B = Ideal.absNorm q := by
    rw [← map_mul, ← hB]
    exact habs_eq
  have hAne : Ideal.absNorm q ≠ 0 := fun h => hq0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hB1 : Ideal.absNorm B = 1 :=
    Nat.mul_left_cancel (Nat.pos_of_ne_zero hAne) (by rw [mul_one]; exact hprod)
  have hBtop : B = ⊤ := Ideal.absNorm_eq_one_iff.mp hB1
  rw [hB, hBtop, Ideal.mul_top]

theorem Jq_eq_neg_primaryGenerator (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    Jq E ω hω q hq0 hqp hq6 = -primaryGenerator E (q3 E q hq0 hq6) := by
  have hspan : Ideal.span {Jq E ω hω q hq0 hqp hq6} = q :=
    span_Jq E ω hω q hq0 hqp hq6
  have hspanPG : Ideal.span {primaryGenerator E (q3 E q hq0 hq6)} = q := by
    rw [span_primaryGenerator]
    rfl
  have hxy : Ideal.span {-(Jq E ω hω q hq0 hqp hq6)} =
      Ideal.span {primaryGenerator E (q3 E q hq0 hq6)} := by
    rw [Ideal.span_singleton_neg, hspan, hspanPG]
  have hx0 : Ideal.span {-(Jq E ω hω q hq0 hqp hq6)} ≠ ⊥ := by
    rw [Ideal.span_singleton_neg, hspan]
    exact hq0
  have hred : red3 E (-(Jq E ω hω q hq0 hqp hq6)) = 1 := by
    rw [map_neg, red3_Jq]
    simp
  have hx3unit : IsUnit (red3 E (-(Jq E ω hω q hq0 hqp hq6))) := by
    rw [hred]
    exact isUnit_one
  have hred3eq : red3 E (-(Jq E ω hω q hq0 hqp hq6)) =
      red3 E (primaryGenerator E (q3 E q hq0 hq6)) := by
    rw [hred, red3_primaryGenerator]
  exact neg_eq_iff_eq_neg.mp (eq_of_span_eq_of_red3_eq E (-(Jq E ω hω q hq0 hqp hq6))
    (primaryGenerator E (q3 E q hq0 hq6)) hxy hx0 hx3unit hred3eq)

theorem jacobiSum_ρqC_eq_neg_primaryGenerator (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (ι : E →+* ℂ) (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    letI := residueFintype E q hq0
    jacobiSum (ρqC E ω hω ι q hq0 hqp hq6) (ρqC E ω hω ι q hq0 hqp hq6) =
      -ιR E ι (primaryGenerator E (q3 E q hq0 hq6)) := by
  letI := residueFintype E q hq0
  have h := jacobiSum_ringHomComp (ρq E ω hω q hq0 hqp hq6) (ρq E ω hω q hq0 hqp hq6)
    (ιR E ι)
  simp only [ρqC]
  rw [h, show jacobiSum (ρq E ω hω q hq0 hqp hq6) (ρq E ω hω q hq0 hqp hq6) =
      Jq E ω hω q hq0 hqp hq6 from rfl,
    Jq_eq_neg_primaryGenerator E ω hω q hq0 hqp hq6]
  simp

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.EisensteinAngularFractionalCharacter
section








namespace DedekindZetaZeroFree.Eisenstein

theorem angular_mem_circle (z : ℂˣ) :
    z.val / (‖z.val‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_div,
    Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.ne_zero)]

theorem angular_unit_mul (z w : ℂˣ) :
    (z * w).val / (‖(z * w).val‖ : ℂ) =
      (z.val / (‖z.val‖ : ℂ)) * (w.val / (‖w.val‖ : ℂ)) := by
  simp only [Units.val_mul, norm_mul, Complex.ofReal_mul]
  exact (div_mul_div_comm _ _ _ _).symm

noncomputable def archimedeanAngular : ℂˣ →* Circle where
  toFun z := ⟨z.val / (‖z.val‖ : ℂ), angular_mem_circle z⟩
  map_one' := Circle.ext (by simp)
  map_mul' z w := Circle.ext (angular_unit_mul z w)

@[simp] theorem archimedeanAngular_apply (z : ℂˣ) :
    (archimedeanAngular z : ℂ) = z.val / (‖z.val‖ : ℂ) := rfl

theorem continuous_archimedeanAngular : Continuous archimedeanAngular := by
  apply Continuous.subtype_mk
  exact Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FractionalIdealPairBoxCount
section







noncomputable section
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree
namespace KPChamberLattice

open NumberField Module

private theorem lattice_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ s : Set E, (∀ x ∈ s, x ∈ Submodule.span ℤ (Set.range b) ∧ ‖x‖ ≤ R) →
        s.Finite ∧ (s.ncard : ℝ) ≤ C * R ^ Fintype.card ι := by
  classical
  let L := b.equivFunL.toContinuousLinearMap
  let A : ℝ := ‖L‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(2 * A + 3) ^ Fintype.card ι, by positivity, ?_⟩
  intro R hR s hs
  let N : ℤ := ⌈A * R⌉
  let t := Fintype.piFinset (fun _ : ι => Finset.Icc (-N) N)
  let f : E → ι → ℤ := fun x i => ⌊b.repr x i⌋
  have hrepr (x : E) (hx : x ∈ s) (i : ι) : (f x i : ℝ) = b.repr x i := by
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ x).mp (hs x hx).1 i
    simpa [f, ← hz] using (Int.floor_intCast (R := ℝ) z)
  have hf : Set.MapsTo f s (t : Set (ι → ℤ)) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hb : |b.repr x i| ≤ A * R := by
      calc
        |b.repr x i| = ‖L x i‖ := by simp [L, Basis.equivFunL_apply, Real.norm_eq_abs]
        _ ≤ ‖L x‖ := norm_le_pi_norm _ _
        _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        _ ≤ A * R := mul_le_mul (by dsimp [A]; linarith) (hs x hx).2
          (norm_nonneg _) (le_of_lt hA)
    have hn : A * R ≤ (N : ℝ) := Int.le_ceil _
    simp only [Finset.mem_Icc]
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_neg, hrepr x hx i]
      linarith [(abs_le.mp hb).1]
    · apply (Int.cast_le (R := ℝ)).mp
      rw [hrepr x hx i]
      exact (abs_le.mp hb).2.trans hn
  have hinj : Set.InjOn f s := by
    intro x hx y hy hxy
    apply b.ext_elem
    intro i
    rw [← hrepr x hx i, ← hrepr y hy i, congrFun hxy i]
  have hN : 0 ≤ N := Int.ceil_nonneg (mul_nonneg hA.le (by linarith))
  have hc : ((Finset.Icc (-N) N).card : ℝ) ≤ (2 * A + 3) * R := by
    have he := Int.card_Icc_of_le (-N) N (by omega)
    have he' : ((Finset.Icc (-N) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
      have heR : ((Finset.Icc (-N) N).card : ℝ) = (N : ℝ) + 1 - -(N : ℝ) := by exact_mod_cast he
      linarith
    rw [he']
    have hn : (N : ℝ) < A * R + 1 := Int.ceil_lt_add_one _
    nlinarith
  refine ⟨Set.Finite.of_injOn hf hinj t.finite_toSet, ?_⟩
  calc
    (s.ncard : ℝ) ≤ ((t : Set (ι → ℤ)).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard_of_injOn f hf hinj t.finite_toSet
    _ = ((Finset.Icc (-N) N).card : ℝ) ^ Fintype.card ι := by
      rw [Set.ncard_coe_finset]
      dsimp only [t]
      rw [Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Nat.cast_pow]
    _ ≤ ((2 * A + 3) * R) ^ Fintype.card ι :=
      pow_le_pow_left₀ (by positivity) hc _
    _ = (2 * A + 3) ^ Fintype.card ι * R ^ Fintype.card ι := mul_pow _ _ _

open scoped Classical in
private theorem mixed_norm_bound (F : Type*) [Field F] [NumberField F]
    (x : F) (R : ℝ) (hR : 0 ≤ R) (hx : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ R) :
    ‖mixedEmbedding F x‖ ≤ R := by
  classical
  apply norm_prod_le_iff.mpr
  constructor
  · apply pi_norm_le_iff_of_nonneg hR |>.mpr
    intro w
    rw [← mixedEmbedding.normAtPlace_apply_of_isReal w.prop,
      mixedEmbedding.normAtPlace_apply, ← InfinitePlace.norm_embedding_eq]
    exact hx _
  · apply pi_norm_le_iff_of_nonneg hR |>.mpr
    intro w
    rw [← mixedEmbedding.normAtPlace_apply_of_isComplex w.prop,
      mixedEmbedding.normAtPlace_apply, ← InfinitePlace.norm_embedding_eq]
    exact hx _

def idealPairBox (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (R : ℝ) : Set (F × F) :=
  {p | p.1 ∈ J ∧ p.2 ∈ J ∧
    ∀ φ : F →+* ℂ, ‖φ p.1‖ ≤ R ∧ ‖φ p.2‖ ≤ R}

end KPChamberLattice

open NumberField Module KPChamberLattice

theorem kp_chamber_lattice_box_count (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0) :
    ∃ C_J : ℝ, 0 < C_J ∧ ∀ R : ℝ, 1 ≤ R →
      (KPChamberLattice.idealPairBox F J R).Finite ∧
      ((KPChamberLattice.idealPairBox F J R).ncard : ℝ) ≤
        C_J * R ^ (2 * Module.finrank ℚ F) := by
  classical
  let I : (FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)ˣ :=
    (isUnit_iff_ne_zero.mpr hJ).unit
  have hI : (I : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J :=
    IsUnit.unit_spec _
  let b := mixedEmbedding.fractionalIdealLatticeBasis F I
  let B := b.prod b
  have hd : Fintype.card (Module.Free.ChooseBasisIndex ℤ I ⊕
      Module.Free.ChooseBasisIndex ℤ I) = 2 * Module.finrank ℚ F := by
    rw [Fintype.card_sum, ← Module.finrank_eq_card_basis b, mixedEmbedding.finrank]
    omega
  obtain ⟨C, hC, hbound⟩ := lattice_count B
  refine ⟨C, hC, ?_⟩
  intro R hR
  let s : Set (F × F) := {p | p.1 ∈ J ∧ p.2 ∈ J ∧
      ∀ φ : F →+* ℂ, ‖φ p.1‖ ≤ R ∧ ‖φ p.2‖ ≤ R}
  let f : F × F → mixedEmbedding.mixedSpace F × mixedEmbedding.mixedSpace F :=
    fun p => (mixedEmbedding F p.1, mixedEmbedding F p.2)
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Prod.ext
    · exact mixedEmbedding_injective F (congrArg Prod.fst hpq)
    · exact mixedEmbedding_injective F (congrArg Prod.snd hpq)
  have hspan (x : F) (hx : x ∈ J) :
      mixedEmbedding F x ∈ Submodule.span ℤ (Set.range b) := by
    apply (mixedEmbedding.mem_span_fractionalIdealLatticeBasis F I).mpr
    exact ⟨x, by simpa [hI] using hx, rfl⟩
  have him : ∀ x ∈ f '' s,
      x ∈ Submodule.span ℤ (Set.range B) ∧ ‖x‖ ≤ R := by
    rintro _ ⟨p, hp, rfl⟩
    constructor
    · apply (B.mem_span_iff_repr_mem ℤ (f p)).mpr
      intro i
      cases i with
      | inl i =>
        simpa [B, Basis.prod_repr_inl, f] using
          (b.mem_span_iff_repr_mem ℤ _).mp (hspan p.1 hp.1) i
      | inr i =>
        simpa [B, Basis.prod_repr_inr, f] using
          (b.mem_span_iff_repr_mem ℤ _).mp (hspan p.2 hp.2.1) i
    · apply norm_prod_le_iff.mpr
      exact ⟨mixed_norm_bound F p.1 R (by linarith) (fun φ => (hp.2.2 φ).1),
        mixed_norm_bound F p.2 R (by linarith) (fun φ => (hp.2.2 φ).2)⟩
  obtain ⟨hfin, hc⟩ := hbound R hR (f '' s) him
  have hsfin : s.Finite := Set.Finite.of_injOn (Set.mapsTo_image f s) hinj.injOn hfin
  refine ⟨hsfin, ?_⟩
  change (s.ncard : ℝ) ≤ _
  rw [Set.ncard_image_of_injective s hinj, hd] at hc
  exact hc

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.Conductors.ArithmeticFrobenius
section






namespace DedekindZetaZeroFree.KummerConductorFrobenius
noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

theorem normConductorArtin_prime (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsAbelianGalois F L]
    (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus
      F L).finitePart.support)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.LiesOver v.asIdeal) :
    ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin F L
      (ClassFieldTheory.rayClassOfFinitePrime
        (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F L) v hv) =
      ClassFieldTheory.arithmeticFrobeniusAt (K := F) w := by
  rw [ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin_prime]
  apply ClassFieldTheory.GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
    v w hw
  exact (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus_unramifiedOutside
    F L).1 v hv w.asIdeal inferInstance hw

theorem transport_prime {F : Type} [Field F] [NumberField F]
    {G : Type} [Monoid G] {a b : ClassFieldTheory.RayClassModulus F}
    (h : a = b) (f : ClassFieldTheory.RayClassGroup b →* G)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ a.finitePart.support) :
    (h.symm ▸ f) (ClassFieldTheory.rayClassOfFinitePrime a v hv) =
      f (ClassFieldTheory.rayClassOfFinitePrime b v (h ▸ hv)) := by
  subst b
  rfl

end
end DedekindZetaZeroFree.KummerConductorFrobenius

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.QuadraticRootComplexCharacter
section






namespace DedekindZetaZeroFree
noncomputable section

def rmKummerPrimitiveTwo (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) : (primitiveRoots 2 F).Nonempty :=
  ⟨h12.choose ^ 6, (mem_primitiveRoots (by decide)).2
    (((mem_primitiveRoots (by decide)).1 h12.choose_spec).pow
      (by decide) (by decide : 12 = 6 * 2))⟩

theorem rmKummerTwo_ne_zero (F : Type) [Field F] [NumberField F] : (2 : F) ≠ 0 := by
  norm_num

def rmKummerComplexEmbedding (F : Type) [Field F] [NumberField F] : F →+* ℂ :=
  Classical.choice inferInstance

def rmKummerQuadraticRootsComplexEquiv (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) :
    rootsOfUnity 2 F ≃* rootsOfUnity 2 ℂ :=
  rootsOfUnityEquivOfPrimitiveRoots (rmKummerComplexEmbedding F).injective
    (rmKummerPrimitiveTwo F h12)

def rmKummerQuadraticRootsDescent (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (E : Type*) [Field E] [Algebra F E] :
    rootsOfUnity 2 E ≃* rootsOfUnity 2 F :=
  (rootsOfUnityEquivOfPrimitiveRoots (algebraMap F E).injective
    (rmKummerPrimitiveTwo F h12)).symm

def rmKummerQuadraticRootsComplexMap (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (E : Type*) [Field E] [Algebra F E] :
    rootsOfUnity 2 E →* ℂˣ :=
  (rootsOfUnity 2 ℂ).subtype.comp
    (((rmKummerQuadraticRootsDescent F h12 E).trans
      (rmKummerQuadraticRootsComplexEquiv F h12)).toMonoidHom)

theorem rmKummerQuadraticRootsComplexMap_injective (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (E : Type*) [Field E] [Algebra F E] :
    Function.Injective (rmKummerQuadraticRootsComplexMap F h12 E) := by
  intro z w h
  apply ((rmKummerQuadraticRootsDescent F h12 E).trans
    (rmKummerQuadraticRootsComplexEquiv F h12)).injective
  exact Subtype.ext h

theorem rmKummerQuadraticRootsComplexMap_pow_two (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (E : Type*) [Field E] [Algebra F E]
    (z : rootsOfUnity 2 E) : (rmKummerQuadraticRootsComplexMap F h12 E z) ^ 2 = 1 := by
  exact (((rmKummerQuadraticRootsDescent F h12 E).trans
    (rmKummerQuadraticRootsComplexEquiv F h12)) z).property

end
end DedekindZetaZeroFree

end
