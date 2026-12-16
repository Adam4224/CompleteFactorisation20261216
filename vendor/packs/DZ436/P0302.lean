-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0288
public import DZ436.P0294
public import DZ436.P0278
public import DZ436.P0272
public import DZ436.P0296
public import DZ436.P0261
public import DZ436.P0259
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import Mathlib
public import DZ436.P0277
public import DZ436.P0290
public import DZ436.P0280
public import DZ436.P0284
public import DZ436.P0256
public import DZ436.P0266
public import DZ436.P0279
public import DZ436.P0287
public import DZ436.P0268
public import DZ436.P0254

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalMellin.TestFunctionPole
section








section

namespace DedekindZetaZeroFree.KPRankOneTestFunctionMellinPole

open MeasureTheory ValuativeRel
open scoped ValuativeRel WithZero Topology

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def integerBall (π : Kˣ) (n : ℤ) : Set K :=
  {x | ∃ t : 𝒪[K], x = ((π ^ n : Kˣ) : K) * (t : K)}

def IsTailCutoff (φ : K → ℂ) (n₀ : ℤ) : Prop :=
  ∀ y : Kˣ, n₀ ≤ KPCubicExpansion.valuationExponent K y → φ (y : K) = φ 0

def IsSupportCutoff (φ : K → ℂ) (nmin : ℤ) : Prop :=
  ∀ y : Kˣ, KPCubicExpansion.valuationExponent K y < nmin → φ (y : K) = 0

private lemma exponent_nonneg_iff (y : Kˣ) :
    0 ≤ KPCubicExpansion.valuationExponent K y ↔ (y : K) ∈ 𝒪[K] := by
  let iso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hne : iso (valuation K (y : K)) ≠ 0 := by
    exact (map_ne_zero_iff iso iso.injective).mpr ((Valuation.ne_zero_iff _).mpr y.ne_zero)
  rw [Valuation.mem_integer_iff]
  rw [← map_le_map_iff iso, map_one]
  rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [KPCubicExpansion.valuationExponent]
  dsimp [iso] at *
  omega
private lemma exponent_inv (y : Kˣ) :
    KPCubicExpansion.valuationExponent K y⁻¹ = -KPCubicExpansion.valuationExponent K y := by
  have h := KPCubicExpansion.valuationExponent_mul y y⁻¹
  simpa [KPCubicExpansion.valuationExponent] using h
private lemma ball_units_iff (π y : Kˣ)
    (hπ : valuation K (π : K) = ValuativeRel.uniformizer K) (n : ℤ) :
    (y : K) ∈ integerBall K π n ↔ n ≤ KPCubicExpansion.valuationExponent K y := by
  have hv : KPCubicExpansion.valuationExponent K (y * (π^n)⁻¹) =
      KPCubicExpansion.valuationExponent K y - n := by
    rw [KPCubicExpansion.valuationExponent_mul, exponent_inv,
      KPCubicExpansion.valuationExponent_zpow, KPCubicExpansion.valuationExponent_uniformizer π hπ]
    ring
  constructor
  · rintro ⟨t, ht⟩
    have hm : ((y * (π^n)⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
      rw [Units.val_mul, ht]
      convert t.property using 1
      rw [mul_comm _ (t : K), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have h := (exponent_nonneg_iff K _).mpr hm
    rw [hv] at h
    omega
  · intro hn
    have hm : ((y * (π^n)⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
      apply (exponent_nonneg_iff K _).mp
      rw [hv]
      omega
    refine ⟨⟨_, hm⟩, ?_⟩
    simp [Units.val_mul, mul_assoc, mul_comm, mul_left_comm]
    exact mul_inv_cancel₀ (zpow_ne_zero n π.ne_zero)

private lemma exponent_value (y : Kˣ) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (y : K)) =
      WithZero.exp (-KPCubicExpansion.valuationExponent K y) := by
  have hn : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (y : K)) ≠ 0 := by
    exact (map_ne_zero_iff _ (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective).mpr
      ((Valuation.ne_zero_iff _).mpr y.ne_zero)
  simp only [KPCubicExpansion.valuationExponent, neg_neg, WithZero.exp_log hn]
private lemma exists_tail (φ : K → ℂ) (hlc : IsLocallyConstant φ) :
    ∃ n : ℤ, IsTailCutoff K φ n := by
  obtain ⟨γ, hγ, hsub⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp (hlc.eventually_eq 0)
  let iso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hne : iso γ ≠ 0 := (map_ne_zero_iff iso iso.injective).mpr hγ
  refine ⟨-(iso γ).log + 1, ?_⟩
  intro y hy
  apply hsub
  change valuation K (y : K) < γ
  rw [← map_lt_map_iff iso]
  rw [exponent_value K y, ← WithZero.exp_log hne, WithZero.exp_lt_exp]
  omega

private lemma exists_lower (φ : K → ℂ) (hc : HasCompactSupport φ) :
    ∃ n : ℤ, IsSupportCutoff K φ n := by
  let iso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  let U : ℤ → Set K := fun n => {x | valuation K x < iso.symm (WithZero.exp n)}
  have hopen : ∀ n, IsOpen (U n) := by
    intro n
    simpa only [ValuativeRel.restrict_lt_orderMonoidIso, U] using
      (valuation K).isOpen_ball
        ((ValueGroupWithZero.orderMonoidIso (valuation K)) (iso.symm (WithZero.exp n)))
  have hcover : ∀ x ∈ tsupport φ, ∃ n, x ∈ U n := by
    intro x hx
    by_cases hz : x = 0
    · refine ⟨0, ?_⟩
      simp [U, hz]
    · let y := Units.mk0 x hz
      refine ⟨-KPCubicExpansion.valuationExponent K y + 1, ?_⟩
      change valuation K (y : K) < iso.symm _
      rw [← map_lt_map_iff iso, OrderMonoidIso.apply_symm_apply, exponent_value K y,
        WithZero.exp_lt_exp]
      omega
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hopen (fun x hx => Set.mem_iUnion.mpr (hcover x hx))
  obtain ⟨N, hN⟩ := (s.finite_toSet.bddAbove).exists_ge (0 : ℤ)
  refine ⟨-N, ?_⟩
  intro y hy
  by_contra hn
  have hmem : (y : K) ∈ tsupport φ := subset_closure hn
  have hcov := hs hmem
  obtain ⟨n, hn, hxy⟩ := Set.mem_iUnion₂.mp hcov
  have hnN : n ≤ N := hN.2 n hn
  change valuation K (y : K) < iso.symm (WithZero.exp n) at hxy
  rw [← map_lt_map_iff iso, OrderMonoidIso.apply_symm_apply, exponent_value K y,
      WithZero.exp_lt_exp] at hxy
  omega

theorem exists_cutoffs (φ : K → ℂ) (hφlc : IsLocallyConstant φ)
    (hφcs : HasCompactSupport φ) (π : Kˣ)
    (hπ : valuation K (π : K) = ValuativeRel.uniformizer K) :
    ∃ nmin n₀ : ℤ, nmin ≤ n₀ ∧ IsSupportCutoff K φ nmin ∧
      IsTailCutoff K φ n₀ ∧ ∀ x ∈ integerBall K π n₀, φ x = φ 0 := by
  obtain ⟨nl, hl⟩ := exists_lower K φ hφcs
  obtain ⟨nt, ht⟩ := exists_tail K φ hφlc
  refine ⟨nl, max nl nt, le_max_left _ _, hl, ?_, ?_⟩
  · intro y hy
    exact ht y (le_trans (le_max_right _ _) hy)
  · intro x hx
    by_cases hz : x = 0
    · simp [hz]
    · exact ht (Units.mk0 x hz)
        (le_trans (le_max_right _ _) ((ball_units_iff K π (Units.mk0 x hz) hπ _).mp hx))

end
end DedekindZetaZeroFree.KPRankOneTestFunctionMellinPole

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ConductorShellSubstitution
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralShell

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPTameTransposeKernelUnfolding

variable (F : Type) [Field F] [NumberField F]
  (q : HeightOneSpectrum (𝓞 F))
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]

theorem conductor_shell_haar_substitution
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (g : LocalField F q → ℂ) :
    (∫ x in conductorOneShell F q π, g x ∂μ) =
      (residueCardinality (LocalField F q) : ℂ) *
        (∫ u in KPTameGauss.integerUnitShell (LocalField F q),
          g (-u / (π : LocalField F q)) ∂μ) := by
  let K := LocalField F q
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hπK : e (valuation K (π : K)) = WithZero.exp (-1 : ℤ) := hπ
  let a : K := -(π : K)
  have ha : a ≠ 0 := neg_ne_zero.mpr π.ne_zero
  have hunit : KPTameGauss.integerUnitShell K = {u | valuation K u = 1} := by
    ext u
    simp only [KPTameGauss.integerUnitShell, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, rfl, hu⟩
      exact (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp hu
    · intro hu
      exact ⟨⟨u, hu.le⟩, rfl,
        (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr hu⟩
  have hball (x : K) : x ∈ KPTameJacquetTestDuality.expandingBall F q π 1 ↔
      valuation K ((π : K) * x) ≤ 1 := by
    change (∃ o : 𝒪[K], x = ((π ^ 1 : Kˣ) : K)⁻¹ * o) ↔ _
    simp only [pow_one]
    constructor
    · rintro ⟨o, rfl⟩
      simpa only [← mul_assoc, mul_inv_cancel₀ π.ne_zero, one_mul] using (show valuation K (o : K) ≤ 1 from o.property)
    · intro hx
      exact ⟨⟨(π : K) * x, hx⟩, by simp [← mul_assoc]⟩
  have hpre : (fun x : K => a * x) ⁻¹' KPTameGauss.integerUnitShell K =
      conductorOneShell F q π := by
    ext x
    rw [Set.mem_preimage, hunit]
    change valuation K (a * x) = 1 ↔
      x ∈ KPTameJacquetTestDuality.expandingBall F q π 1 ∧ ¬ valuation K x ≤ 1
    rw [hball]
    have heq : valuation K (a * x) = 1 ↔ e (valuation K (a * x)) = 1 := by
      constructor
      · intro h; rw [h, map_one]
      · intro h
        apply e.injective
        change e (valuation K (a * x)) = e 1
        rwa [map_one]
    rw [heq]
    have hle : valuation K ((π : K) * x) ≤ 1 ↔
        e (valuation K ((π : K) * x)) ≤ 1 := by
      rw [← e.map_one]
      exact e.toOrderIso.le_iff_le.symm
    have hle' : valuation K x ≤ 1 ↔ e (valuation K x) ≤ 1 := by
      rw [← e.map_one]
      exact e.toOrderIso.le_iff_le.symm
    rw [hle, hle']
    simp only [a, Valuation.map_mul, Valuation.map_neg, map_mul, hπK]
    by_cases hy : e (valuation K x) = 0
    · simp [hy]
    · rw [← WithZero.exp_log hy]
      simp only [← WithZero.exp_add, WithZero.exp_eq_one,
        WithZero.exp_le_one_iff]
      omega
  have habs : IntrinsicHaarScaling.abs K a = (residueCardinality K : ℝ)⁻¹ := by
    change (if a = 0 then 0 else (IntrinsicHaarScaling.residueCard K : ℝ) ^
      WithZero.log (e (valuation K a))) = _
    rw [if_neg ha]
    have hv : e (valuation K a) = WithZero.exp (-1 : ℤ) := by
      simpa only [a, Valuation.map_neg] using hπK
    rw [hv, WithZero.log_exp, zpow_neg_one]
    rfl
  have H := (Homeomorph.mulLeft₀ a ha).measurableEmbedding.setIntegral_map
    (μ := μ) (fun u : K => g (-u / (π : K))) (KPTameGauss.integerUnitShell K)
  change (∫ u in KPTameGauss.integerUnitShell K, g (-u / (π : K))
    ∂Measure.map (fun x : K => a * x) μ) =
      ∫ x in (fun x : K => a * x) ⁻¹' KPTameGauss.integerUnitShell K,
        g (-(a * x) / (π : K)) ∂μ at H
  rw [IntrinsicHaarScaling.map_mul K μ a ha, habs,
    Measure.restrict_smul, integral_smul_measure, hpre] at H
  have hg (x : K) : -(a * x) / (π : K) = x := by
    dsimp [a]
    rw [neg_mul, neg_neg, mul_comm, mul_div_cancel_right₀ _ π.ne_zero]
  simp only [hg] at H
  rw [← H]
  have hq : 0 < (residueCardinality K : ℝ) := by
    dsimp [residueCardinality]
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField (valuation K).integer))
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le), inv_inv]
  exact RCLike.real_smul_eq_coe_mul _ _

end DedekindZetaZeroFree.KPTameTransposeLiteralShell

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Cubic.UniformizerFirstResiduePhase
section







noncomputable section

namespace DedekindZetaZeroFree.KPTameTransposeLiteralShell
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPTameTransposeLiteral
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

theorem residueShellIntegrand_eq_tame_phase
    (π : (LocalField F q)ˣ)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (κ : MulChar (RawResidue F q) ℂ)
    (hκ : RawPiFirstOrientation F ζ hζ q π κ)
    (p : KPTameCompact.O F q) (hp : (p : LocalField F q) = π)
    (j : ZMod 3) (u : (KPTameCompact.O F q)ˣ) :
    KPTameGauss.residueShellIntegrand κ
      (AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp ψ)) p j
      ((KPTameCompact.unitInclusion F q) u) =
    (ordinaryIota F ζ hζ
      (KPHilbert.B3 F ζ hζ (Sum.inr q) π
        ((KPTameCompact.unitInclusion F q) u)) : ℂ) ^ j.val *
      (ψ (Multiplicative.ofAdd
        (((KPTameCompact.unitInclusion F q) u : LocalField F q) /
          (π : LocalField F q))) : ℂ) := by
  have hu : ((KPTameCompact.unitInclusion F q) u : LocalField F q) ∈
      ((valuation (LocalField F q)).integer : Subring (LocalField F q)) :=
    (u : KPTameCompact.O F q).property
  simp only [KPTameGauss.residueShellIntegrand, dif_pos hu]
  rw [hp]
  change κ (IsLocalRing.residue (KPTameCompact.O F q) (u : KPTameCompact.O F q)) ^ j.val * _ = _
  rw [hκ u]
  rfl

theorem isClosed_integerUnitShell :
    IsClosed (KPTameGauss.integerUnitShell (LocalField F q)) := by
  have he : KPTameGauss.integerUnitShell (LocalField F q) =
      {u | valuation (LocalField F q) u = 1} := by
    ext u
    constructor
    · rintro ⟨u, rfl, hu⟩
      exact (Valuation.integer.integers (valuation (LocalField F q))).isUnit_iff_valuation_eq_one.mp hu
    · intro hu
      exact ⟨⟨u, hu.le⟩, rfl,
        (Valuation.integer.integers (valuation (LocalField F q))).isUnit_iff_valuation_eq_one.mpr hu⟩
  rw [he]
  letI : TopologicalSpace (ValueGroupWithZero (LocalField F q)) := WithZeroTopology.topologicalSpace
  letI : T5Space (ValueGroupWithZero (LocalField F q)) := WithZeroTopology.t5Space
  exact (isClosed_singleton (x := (1 : ValueGroupWithZero (LocalField F q)))).preimage
    (IsValuativeTopology.continuous_valuation (R := LocalField F q))

theorem measurable_integerUnitShell :
    MeasurableSet (KPTameGauss.integerUnitShell (LocalField F q)) :=
  (isClosed_integerUnitShell F q).measurableSet

end DedekindZetaZeroFree.KPTameTransposeLiteralShell

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.GaussianExistence
section







noncomputable section

open scoped ContDiff

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

private theorem real_gaussian_decay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) (ha : 0 < a) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E ↦ Real.exp (-a * ‖x‖ ^ 2)) x‖ ≤ C := by
  have ht : Function.HasTemperateGrowth (fun x : E ↦ -a * ‖x‖ ^ 2) := by fun_prop
  obtain ⟨m, C, hC, hb⟩ := ht.norm_iteratedFDeriv_le_uniform n
  have hc1 : 1 ≤ max C 1 := le_max_right _ _
  obtain ⟨P, hP, hbound⟩ := DedekindZetaZeroFree.thetaPolynomialGaussianAbsorption
    (k + m * n) a ha
  refine ⟨(n.factorial : ℝ) * (max C 1) ^ n * P, ?_⟩
  intro x
  have hu : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hD1 : 1 ≤ max C 1 * (1 + ‖x‖) ^ m := one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hu)
  have hderiv : ‖iteratedFDeriv ℝ n (fun x : E ↦ Real.exp (-a * ‖x‖ ^ 2)) x‖ ≤
      (n.factorial : ℝ) * Real.exp (-a * ‖x‖ ^ 2) *
        (max C 1 * (1 + ‖x‖) ^ m) ^ n := by
    apply norm_iteratedFDeriv_comp_le (N := ∞) Real.contDiff_exp ht.1 (by simp) x
    · intro i hi
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    · intro i hi hin
      calc ‖iteratedFDeriv ℝ i (fun x : E ↦ -a * ‖x‖ ^ 2) x‖
        ≤ C * (1 + ‖x‖) ^ m := hb i hin x
        _ ≤ max C 1 * (1 + ‖x‖) ^ m := by gcongr; exact le_max_left _ _
        _ ≤ (max C 1 * (1 + ‖x‖) ^ m) ^ i := by
          simpa using pow_le_pow_right₀ hD1 hi
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E ↦ Real.exp (-a * ‖x‖ ^ 2)) x‖
    ≤ ‖x‖ ^ k * ((n.factorial : ℝ) * Real.exp (-a * ‖x‖ ^ 2) *
        (max C 1 * (1 + ‖x‖) ^ m) ^ n) := mul_le_mul_of_nonneg_left hderiv (by positivity)
    _ ≤ (1 + ‖x‖) ^ k * ((n.factorial : ℝ) * Real.exp (-a * ‖x‖ ^ 2) *
        (max C 1 * (1 + ‖x‖) ^ m) ^ n) := by gcongr; linarith
    _ = (n.factorial : ℝ) * (max C 1) ^ n *
        ((1 + ‖x‖) ^ (k + m * n) * Real.exp (-a * ‖x‖ ^ 2)) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (n.factorial : ℝ) * (max C 1) ^ n *
        (P * Real.exp (-(a / 2) * ‖x‖ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (hbound ‖x‖ (norm_nonneg _)) (by positivity)
    _ ≤ (n.factorial : ℝ) * (max C 1) ^ n * P := by
      have he : Real.exp (-(a / 2) * ‖x‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      calc _ ≤ (n.factorial : ℝ) * (max C 1) ^ n * (P * 1) := by gcongr
           _ = _ := by ring

theorem exists_gaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) (ha : 0 < a) :
    ∃ f : SchwartzMap E ℂ, ∀ x, f x = latticeGaussian a x := by
  let g : SchwartzMap E ℝ := {
    toFun := fun x ↦ Real.exp (-a * ‖x‖ ^ 2)
    smooth' := Real.contDiff_exp.comp
      (show Function.HasTemperateGrowth (fun x : E ↦ -a * ‖x‖ ^ 2) from by fun_prop).1
    decay' := real_gaussian_decay a ha }
  refine ⟨SchwartzMap.postcompCLM Complex.ofRealCLM g, ?_⟩
  intro x
  change (Real.exp (-a * ‖x‖ ^ 2) : ℂ) = latticeGaussian a x
  simp [latticeGaussian]

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGL.ChartDensity
section






noncomputable section
open MeasureTheory Topology
open scoped Manifold ContDiff

namespace DedekindZetaZeroFree.PGLExponential
open PGLComplex

theorem coordinate_change_density
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [ν.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph V V)
    (he : DifferentiableOn ℝ e e.source) (w : V → ENNReal) :
    Measure.map e.symm ((ν.withDensity w).restrict e.target) =
      (ν.withDensity (fun x => ENNReal.ofReal |(fderiv ℝ e x).det| * w (e x))).restrict e.source := by
  have hm : AEMeasurable e.symm ((ν.withDensity w).restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply_of_aemeasurable hm hs]
  have hd : ∀ x ∈ e.source, HasFDerivAt e (fderiv ℝ e x) x := fun x hx =>
    ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt
  have himage : e.symm ⁻¹' s ∩ e.target = e '' (s ∩ e.source) := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      exact ⟨e.symm y, ⟨hy, e.map_target hyt⟩, e.right_inv hyt⟩
    · rintro ⟨x, ⟨hxs, hxe⟩, rfl⟩
      exact ⟨by simpa only [Set.mem_preimage, e.left_inv hxe] using hxs, e.map_source hxe⟩
  have hpre : MeasurableSet (e.symm ⁻¹' s ∩ e.target) := by
    rw [himage]
    exact measurable_image_of_fderivWithin (hs.inter e.open_source.measurableSet)
      (fun x hx => (hd x hx.2).hasFDerivWithinAt)
      (e.injOn.mono Set.inter_subset_right)
  rw [Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage hs),
    withDensity_apply w hpre, Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter e.open_source.measurableSet), himage]
  apply lintegral_image_eq_lintegral_abs_det_fderiv_mul ν
      (hs.inter e.open_source.measurableSet)
      (fun x hx => ((he x hx.2).differentiableAt (e.open_source.mem_nhds hx.2)).hasFDerivAt.hasFDerivWithinAt)
      (e.injOn.mono Set.inter_subset_right)

local instance chartBorel : BorelSpace Group := ⟨rfl⟩
local instance chartGroupTopology : IsTopologicalGroup Group := inferInstanceAs
  (IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

theorem translated_chart_haar_density (μ : Measure Group) [μ.IsHaarMeasure]
    (g : Group) (c : ℝ)
    (haffine : Measure.map affineChart.symm (μ.restrict affineTarget) =
      (volume.withDensity (fun x : Coordinates =>
        ENNReal.ofReal (c / ‖delta x‖ ^ 4))).restrict affineSource) :
    Measure.map (affineChart.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).symm
        (μ.restrict (affineChart.trans
          (Homeomorph.mulLeft g).toOpenPartialHomeomorph).target) =
      (volume.withDensity (fun x : Coordinates =>
        ENNReal.ofReal (c / ‖delta x‖ ^ 4))).restrict affineSource := by
  rw [← haffine]
  set Tg := affineChart.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph with hTg
  set φ : Group → Group := fun h => g⁻¹ * h with hφ
  have hAT : MeasurableSet affineTarget := by
    rw [← affineChart_target]; exact affineChart.open_target.measurableSet
  have hmeas : Measurable φ := (Homeomorph.mulLeft g⁻¹).continuous.measurable
  have hsource : Tg.target = φ ⁻¹' affineTarget := by
    have h1 := translatedAffineChart_source g
    rw [translatedAffineChart] at h1
    rw [OpenPartialHomeomorph.symm_source] at h1
    rw [hTg, hφ]
    exact h1
  have hB : Measure.map φ (μ.restrict (φ ⁻¹' affineTarget)) = μ.restrict affineTarget := by
    rw [← Measure.restrict_map hmeas hAT]
    rw [hφ, map_mul_left_eq_self μ g⁻¹]
  have hae : Tg.symm =ᵐ[μ.restrict (φ ⁻¹' affineTarget)] (affineChart.symm ∘ φ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (hAT.preimage hmeas)]
    filter_upwards with h hh
    rw [Function.comp_apply]
    change translatedAffineChart g h = affineChart.symm (g⁻¹ * h)
    rw [translatedAffineChart_apply g h hh, affineChart_symm_apply _ hh]
  rw [hsource, Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable]
  · rw [hB]
  · rw [hB, ← affineChart_target]
    exact affineChart.continuousOn_symm.aemeasurable affineChart.open_target.measurableSet
  · exact hmeas.aemeasurable

theorem coordinate_pullback_trans {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (e : OpenPartialHomeomorph X Y) (f : OpenPartialHomeomorph Y Z) (μ : Measure Z) :
    Measure.map (e.trans f).symm (μ.restrict (e.trans f).target) =
      Measure.map e.symm ((Measure.map f.symm (μ.restrict f.target)).restrict e.target) := by
  have hf : AEMeasurable f.symm (μ.restrict f.target) :=
    f.continuousOn_symm.aemeasurable f.open_target.measurableSet
  rw [Measure.restrict_map_of_aemeasurable hf e.open_target.measurableSet,
    Measure.restrict_restrict₀ (hf.nullMeasurableSet_preimage e.open_target.measurableSet)]
  have ht : f.symm ⁻¹' e.target ∩ f.target = (e.trans f).target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact Set.inter_comm _ _
  rw [ht]
  have hf' : AEMeasurable f.symm (μ.restrict (e.trans f).target) :=
    hf.mono_measure (Measure.restrict_mono (by rw [OpenPartialHomeomorph.trans_target]; exact Set.inter_subset_left) le_rfl)
  have he : AEMeasurable e.symm (Measure.map f.symm (μ.restrict (e.trans f).target)) := by
    rw [← ht, ← Measure.restrict_restrict₀ (hf.nullMeasurableSet_preimage e.open_target.measurableSet),
      ← Measure.restrict_map_of_aemeasurable hf e.open_target.measurableSet]
    exact e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  rw [AEMeasurable.map_map_of_aemeasurable he hf']
  rfl
theorem coordinate_pullback_restrict {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (μ : Measure Y)
    (s : Set X) (hs : MeasurableSet s) (hss : s ⊆ e.source) :
    (Measure.map e.symm (μ.restrict e.target)).restrict s =
      Measure.map e.symm (μ.restrict (e '' s)) := by
  have he : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  rw [Measure.restrict_map_of_aemeasurable he hs,
    Measure.restrict_restrict₀ (he.nullMeasurableSet_preimage hs)]
  congr 1
  exact congrArg μ.restrict (by rw [Set.inter_comm, ← e.image_eq_target_inter_inv_preimage hss])

theorem coordinate_pullback_support {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (μ : Measure Y) :
    (Measure.map e.symm (μ.restrict e.target)).restrict e.source =
      Measure.map e.symm (μ.restrict e.target) := by
  rw [coordinate_pullback_restrict e μ e.source e.open_source.measurableSet Set.Subset.rfl,
    e.image_source_eq_target]

theorem coordinate_pullback_inverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (μ : Measure Y) :
    Measure.map e (Measure.map e.symm (μ.restrict e.target)) = μ.restrict e.target := by
  have he : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  have hf : AEMeasurable e (Measure.map e.symm (μ.restrict e.target)) := by
    rw [← coordinate_pullback_support e μ]
    exact e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [AEMeasurable.map_map_of_aemeasurable hf he]
  have hh : (e ∘ e.symm) =ᵐ[μ.restrict e.target] id := by
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
    exact e.right_inv hy
  rw [Measure.map_congr hh, Measure.map_id]

theorem coordinate_overlap_pullback {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (E : OpenPartialHomeomorph X Z) (P : OpenPartialHomeomorph Y Z) (μ : Measure Z) :
    Measure.map (E.trans P.symm).symm
        ((Measure.map P.symm (μ.restrict P.target)).restrict (E.trans P.symm).target) =
      (Measure.map E.symm (μ.restrict E.target)).restrict (E.trans P.symm).source := by
  rw [coordinate_pullback_trans]
  change Measure.map E.symm ((Measure.map P ((Measure.map P.symm (μ.restrict P.target)).restrict P.source)).restrict E.target) = _
  rw [coordinate_pullback_support, coordinate_pullback_inverse,
    Measure.restrict_restrict E.open_target.measurableSet]
  rw [coordinate_pullback_restrict E μ _ (E.trans P.symm).open_source.measurableSet
    (by rw [OpenPartialHomeomorph.trans_source]; exact Set.inter_subset_left)]
  congr 1
  congr 1
  rw [OpenPartialHomeomorph.trans_source]
  ext z
  constructor
  · rintro ⟨hzE, hzP⟩
    exact ⟨E.symm z, ⟨E.map_target hzE, by simpa only [Set.mem_preimage, E.right_inv hzE, OpenPartialHomeomorph.symm_source] using hzP⟩, E.right_inv hzE⟩
  · rintro ⟨x, ⟨hxE, hxP⟩, rfl⟩
    exact ⟨E.map_source hxE, hxP⟩

end DedekindZetaZeroFree.PGLExponential

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.InverseSpectrumEulerDerivatives
section






noncomputable section
open MeasureTheory Filter
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor.InverseSpectrumEuler

def line (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
def integrand (b : ℂ → ℂ) (j : ℕ) (c x t : ℝ) : ℂ :=
  (x : ℂ) ^ (-line c t) * (-line c t) ^ j * b (line c t)

private lemma integrand_norm (b : ℂ → ℂ)
    (j : ℕ) (c x t : ℝ) (hx : 0 < x) :
    ‖integrand b j c x t‖ =
      x ^ (-c) * ‖(-line c t) ^ j * b (line c t)‖ := by
  unfold integrand
  rw [mul_assoc, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [line, Complex.mul_re]

private lemma integrand_integrable (c : ℝ) (b : ℂ → ℂ)
    (hb : ∀ j : ℕ, Integrable (fun t : ℝ => (-line c t) ^ j * b (line c t)))
    (j : ℕ) (x : ℝ) (hx : 0 < x) : Integrable (integrand b j c x) := by
  refine (Integrable.const_mul (hb j).norm (x ^ (-c))).mono' ?_ ?_
  · have hcont : Continuous (fun t : ℝ => (x : ℂ) ^ (-line c t)) :=
      (show Continuous (fun t : ℝ => -line c t) by unfold line; fun_prop).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    convert (hcont.aestronglyMeasurable.mul (hb j).aestronglyMeasurable) using 1
    funext t
    simp [integrand, mul_assoc]
  · exact Eventually.of_forall fun t => (integrand_norm b j c x t hx).le

private lemma integrand_deriv (b : ℂ → ℂ)
    (j : ℕ) (c x t : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => integrand b j c y t)
      ((x : ℂ)⁻¹ * integrand b (j + 1) c x t) x := by
  have hd := (Complex.hasStrictDerivAt_cpow_const (c := -line c t)
    (Complex.ofReal_mem_slitPlane.mpr hx)).hasDerivAt.comp_ofReal
  convert (hd.mul_const ((-line c t) ^ j)).mul_const (b (line c t)) using 1
  · rfl
  · rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    simp only [integrand, pow_succ, div_eq_mul_inv]
    ring

theorem hasDerivAt_weighted (c : ℝ) (b : ℂ → ℂ)
    (hb : ∀ j : ℕ, Integrable (fun t : ℝ =>
      (-((c : ℂ) + (t : ℂ) * Complex.I)) ^ j * b ((c : ℂ) + (t : ℂ) * Complex.I)))
    (j : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (mellinInv c (fun s => (-s) ^ j * b s))
      ((x : ℂ)⁻¹ * mellinInv c (fun s => (-s) ^ (j + 1) * b s) x) x := by
  have hweight := hb (j + 1)
  let K : ℝ := max ((x / 2) ^ (-c - 1)) ((x + 1) ^ (-c - 1))
  have hbound : Integrable (fun t => K *
      ‖(-line c t) ^ (j + 1) * b (line c t)‖) := hweight.norm.const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y => integrand b j c y)
    (F' := fun y t => (y : ℂ)⁻¹ * integrand b (j + 1) c y t)
    (s := Set.Ioo (x / 2) (x + 1)) (bound := fun t => K *
      ‖(-line c t) ^ (j + 1) * b (line c t)‖)
    (Ioo_mem_nhds (by linarith : x / 2 < x) (by linarith : x < x + 1))
    (eventually_of_mem (Ioi_mem_nhds hx) (fun y hy =>
      (integrand_integrable c b hb j y hy).aestronglyMeasurable))
    (integrand_integrable c b hb j x hx)
    ((integrand_integrable c b hb (j + 1) x hx).const_mul _).aestronglyMeasurable
    (Eventually.of_forall (fun t y hy => by
      have hypos : 0 < y := lt_trans (by positivity : 0 < x / 2) hy.1
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hypos,
        integrand_norm b (j + 1) c y t hypos]
      have heq : y⁻¹ * y ^ (-c) = y ^ (-c - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hypos]
        congr 1
        ring
      rw [← mul_assoc, heq]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rcases le_total (-c - 1) 0 with he | he
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x / 2) hy.1.le he).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hypos.le hy.2.le he).trans (le_max_right _ _))) hbound
    (Eventually.of_forall (fun t y hy => integrand_deriv b j c y t
      (lt_trans (by positivity : 0 < x / 2) hy.1)))
  have hkey := key.2.const_mul (((1 / (2 * Real.pi)) : ℝ) : ℂ)
  simp only [integral_const_mul] at hkey
  change HasDerivAt (fun y => mellinInv c (fun s => (-s) ^ j * b s) y) _ x
  convert hkey using 1
  · funext y
    simp [mellinInv, integrand, line, RCLike.real_smul_eq_coe_mul, mul_assoc]
  · simp [mellinInv, integrand, line, RCLike.real_smul_eq_coe_mul, mul_assoc, mul_left_comm]

private lemma inverse_smooth (c : ℝ) (b : ℂ → ℂ)
    (hb : ∀ j : ℕ, Integrable (fun t : ℝ => (-line c t) ^ j * b (line c t))) :
    ∀ (k j : ℕ), ContDiffOn ℝ (k : ℕ∞ω)
      (mellinInv c (fun s => (-s) ^ j * b s)) (Set.Ioi 0) := by
  have hd : ∀ j : ℕ, DifferentiableOn ℝ
      (mellinInv c (fun s => (-s) ^ j * b s)) (Set.Ioi 0) :=
    fun j x hx => (hasDerivAt_weighted c b hb j x hx).differentiableAt.differentiableWithinAt
  intro k
  induction k with
  | zero => intro j; exact contDiffOn_zero.mpr (hd j).continuousOn
  | succ k ih =>
    intro j
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hd j, by simp, ?_⟩
    have hinv : ContDiffOn ℝ (k : ℕ∞ω) (fun x : ℝ => (x : ℂ)⁻¹) (Set.Ioi 0) := by
      apply ContDiffOn.inv Complex.ofRealCLM.contDiff.contDiffOn
      intro x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    exact (hinv.mul (ih (j + 1))).congr fun x hx =>
      (hasDerivAt_weighted c b hb j x hx).deriv

theorem contDiffOn_weighted (c : ℝ) (b : ℂ → ℂ)
    (hb : ∀ j : ℕ, Integrable (fun t : ℝ =>
      (-((c : ℂ) + (t : ℂ) * Complex.I)) ^ j * b ((c : ℂ) + (t : ℂ) * Complex.I)))
    (j : ℕ) : ContDiffOn ℝ ∞ (mellinInv c (fun s => (-s) ^ j * b s)) (Set.Ioi 0) := by
  exact contDiffOn_infty.mpr fun k => inverse_smooth c b hb k j

theorem EulerIter_eq_mellinInv (c : ℝ) (b : ℂ → ℂ)
    (hb : ∀ j : ℕ, Integrable (fun t : ℝ =>
      (-((c : ℂ) + (t : ℂ) * Complex.I)) ^ j * b ((c : ℂ) + (t : ℂ) * Complex.I)))
    (j : ℕ) (x : ℝ) (hx : 0 < x) :
    DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter j (mellinInv c b) x =
      mellinInv c (fun s => (-s) ^ j * b s) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter_succ_of_pos j _ x hx]
    have heq : DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter j (mellinInv c b) =ᶠ[nhds x]
        mellinInv c (fun s => (-s) ^ j * b s) :=
      eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => ih y hy)
    rw [heq.deriv_eq, (hasDerivAt_weighted c b hb j x hx).deriv]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]

end DedekindZetaZeroFree.LargeSieve.Vendor.InverseSpectrumEuler

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.LogLocalizedEulerJets
section






noncomputable section
open scoped ContDiff
open DedekindZetaZeroFree.LargeSieve DedekindZetaZeroFree.LargeSieve.Vendor
namespace DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets

def localized (χ ψ K : ℝ → ℂ) (scale : ℝ) (p : ℝ × ℝ) : ℂ :=
  χ p.1 * ψ p.2 * K (scale * Real.exp ((p.1+p.2)/2))

def mixed (i j : ℕ) (H : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  iteratedDeriv i (fun u => iteratedDeriv j (fun v => H (u,v)) y) x

def jet (R : ℝ) (H : ℝ × ℝ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
    sSup {v : ℝ | ∃ x ∈ Set.Icc (-R) R, ∃ y ∈ Set.Icc (-R) R,
      v = ‖mixed i j H x y‖}
private lemma euler_smooth (K : ℝ → ℂ) (hK : ContDiffOn ℝ ∞ K (Set.Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (EulerIter n K) (Set.Ioi 0) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    have hd : ContDiffOn ℝ ∞ (deriv (EulerIter n K)) (Set.Ioi 0) :=
      ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hh : ContDiffOn ℝ ∞ (fun x : ℝ => (x : ℂ) * deriv (EulerIter n K) x) (Set.Ioi 0) :=
      Complex.ofRealCLM.contDiff.contDiffOn.mul hd
    apply hh.congr
    intro x hx
    exact EulerIter_succ_of_pos n K x hx
private lemma log_smooth (K : ℝ → ℂ) (hK : ContDiffOn ℝ ∞ K (Set.Ioi 0))
    (scale : ℝ) (hs : 0 < scale) : ContDiff ℝ ∞ (fun u : ℝ => K (scale * Real.exp (u / 2))) := by
  apply hK.comp_contDiff
  · fun_prop
  · intro u; exact mul_pos hs (Real.exp_pos _)
private lemma log_deriv (K : ℝ → ℂ) (hK : ContDiffOn ℝ ∞ K (Set.Ioi 0))
    (scale : ℝ) (hs : 0 < scale) (u : ℝ) :
    deriv (fun v : ℝ => K (scale * Real.exp (v / 2))) u =
      (2 : ℂ)⁻¹ * EulerIter 1 K (scale * Real.exp (u / 2)) := by
  have hp : 0 < scale * Real.exp (u / 2) := mul_pos hs (Real.exp_pos _)
  have hkd := (hK.contDiffAt (isOpen_Ioi.mem_nhds hp)).differentiableAt (by simp)
  have he : HasDerivAt (fun v : ℝ => scale * Real.exp (v / 2))
      (scale * Real.exp (u / 2) / 2) u := by
    convert ((Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul scale using 1
    · rfl
    · ring
  have hchain : deriv (fun v : ℝ => K (scale * Real.exp (v / 2))) u =
      (scale * Real.exp (u / 2) / 2) • deriv K (scale * Real.exp (u / 2)) :=
    (hkd.hasDerivAt.scomp u he).deriv
  rw [hchain, EulerIter_succ_of_pos 0 K _ hp]
  simp only [EulerIter_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring
private lemma log_iterated (K : ℝ → ℂ) (hK : ContDiffOn ℝ ∞ K (Set.Ioi 0))
    (scale : ℝ) (hs : 0 < scale) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => K (scale * Real.exp (u / 2))) =
      fun u => (2 : ℂ)⁻¹ ^ n * EulerIter n K (scale * Real.exp (u / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    rw [deriv_const_mul_field, log_deriv _ (euler_smooth K hK n) scale hs]
    have he : EulerIter 1 (EulerIter n K) = EulerIter (n + 1) K := by
      funext x
      simp [EulerIter]
    rw [he]
    ring
private lemma smooth_iter (L : ℝ → ℂ) (hL : ContDiff ℝ ∞ L) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n L) := by
  induction n with
  | zero => exact hL
  | succ n ih =>
    rw [iteratedDeriv_succ]
    rw [← contDiffOn_univ]
    exact ih.contDiffOn.deriv_of_isOpen isOpen_univ (by simp)
private lemma mixed_formula (χ ψ L : ℝ → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) (hL : ContDiff ℝ ∞ L)
    (i j : ℕ) (x y : ℝ) :
    mixed i j (fun p => χ p.1 * ψ p.2 * L (p.1 + p.2)) x y =
      ∑ l ∈ Finset.range (j+1), ∑ k ∈ Finset.range (i+1),
        (j.choose l : ℂ) * (i.choose k : ℂ) * iteratedDeriv k χ x * iteratedDeriv l ψ y *
          iteratedDeriv ((i-k)+(j-l)) L (x+y) := by
  have hinner : ∀ u : ℝ,
      iteratedDeriv j (fun v : ℝ => χ u * ψ v * L (u+v)) y =
        ∑ l ∈ Finset.range (j+1), (j.choose l : ℂ) * iteratedDeriv l ψ y *
          (χ u * iteratedDeriv (j-l) L (u+y)) := by
    intro u
    rw [show (fun v : ℝ => χ u * ψ v * L (u+v)) =
        fun v => χ u * (ψ v * L (u+v)) by funext v; ring]
    rw [iteratedDeriv_const_mul_field]
    have hh : ContDiff ℝ ∞ (fun v : ℝ => L (u+v)) := by
      exact hL.comp (contDiff_const.add contDiff_id)
    rw [iteratedDeriv_fun_mul (hψ.of_le (by simp)).contDiffAt
      (hh.of_le (by simp)).contDiffAt]
    simp only [iteratedDeriv_comp_const_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  unfold mixed
  simp_rw [hinner]
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro l hl
    rw [iteratedDeriv_const_mul_field]
    have hLj : ContDiff ℝ ∞ (iteratedDeriv (j-l) L) := smooth_iter L hL (j-l)
    have hh : ContDiff ℝ ∞ (fun u : ℝ => iteratedDeriv (j-l) L (u+y)) :=
      hLj.comp (contDiff_id.add contDiff_const)
    rw [iteratedDeriv_fun_mul (hχ.of_le (by simp)).contDiffAt
      (hh.of_le (by simp)).contDiffAt]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [iteratedDeriv_comp_add_const]
    have hadd : iteratedDeriv (i-k) (iteratedDeriv (j-l) L) = iteratedDeriv ((i-k)+(j-l)) L := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [hadd]
    ring
  · intro l hl
    have hLj : ContDiff ℝ ∞ (iteratedDeriv (j-l) L) := smooth_iter L hL (j-l)
    exact ((contDiff_const.mul (hχ.mul (hLj.comp (contDiff_id.add contDiff_const)))).of_le (by simp)).contDiffAt
private lemma log_iter_bound (K : ℝ → ℂ) (hK : ContDiffOn ℝ ∞ K (Set.Ioi 0))
    (R c scale B : ℝ) (hc : 0 < c) (hs : 0 < scale) (hB : 0 ≤ B)
    (hbound : ∀ j ≤ 4, ∀ x : ℝ, 0 < x → ‖DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter j K x‖ ≤ B * Real.rpow x (-c))
    (n : ℕ) (hn : n ≤ 4) (u : ℝ) (hu : -2*R ≤ u) :
    ‖iteratedDeriv n (fun v : ℝ => K (scale * Real.exp (v/2))) u‖ ≤
      B * Real.rpow scale (-c) * Real.exp (c*R) := by
  rw [log_iterated K hK scale hs, norm_mul]
  have hnorm : ‖(2 : ℂ)⁻¹ ^ n‖ ≤ 1 := by
    rw [norm_pow, norm_inv]
    norm_num
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hp : 0 < scale * Real.exp (u/2) := mul_pos hs (Real.exp_pos _)
  have he : Real.exp ((u/2)*(-c)) ≤ Real.exp (c*R) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ ≤ B * Real.rpow (scale * Real.exp (u/2)) (-c) := by
      exact mul_le_of_le_one_left (norm_nonneg _) hnorm |>.trans (hbound n hn _ hp)
    _ = B * Real.rpow scale (-c) * Real.exp ((u/2)*(-c)) := by
      have hp : Real.rpow (scale * Real.exp (u/2)) (-c) =
          Real.rpow scale (-c) * Real.exp ((u/2)*(-c)) := by
        calc
          _ = Real.rpow scale (-c) * Real.rpow (Real.exp (u/2)) (-c) :=
            Real.mul_rpow hs.le (Real.exp_pos (u/2)).le
          _ = _ := congrArg (fun z : ℝ => Real.rpow scale (-c) * z) (Real.exp_mul (u/2) (-c)).symm
      rw [hp]
      ring
    _ ≤ B * Real.rpow scale (-c) * Real.exp (c*R) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hB (Real.rpow_nonneg hs.le _))
private lemma mixed_bound (χ ψ L : ℝ → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) (hL : ContDiff ℝ ∞ L)
    (R T : ℝ) (hT : 0 ≤ T) (Aχ Aψ : ℕ → ℝ)
    (haχ : ∀ n, 0 ≤ Aχ n) (haψ : ∀ n, 0 ≤ Aψ n)
    (hboundχ : ∀ n, ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv n χ x‖ ≤ Aχ n)
    (hboundψ : ∀ n, ∀ y ∈ Set.Icc (-R) R, ‖iteratedDeriv n ψ y‖ ≤ Aψ n)
    (hboundL : ∀ n ≤ 4, ∀ u, -2*R ≤ u → ‖iteratedDeriv n L u‖ ≤ T)
    (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) (x y : ℝ)
    (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
    ‖mixed i j (fun p => χ p.1 * ψ p.2 * L (p.1+p.2)) x y‖ ≤
      (∑ l ∈ Finset.range (j+1), ∑ k ∈ Finset.range (i+1),
        ‖(j.choose l : ℂ)‖ * ‖(i.choose k : ℂ)‖ * Aχ k * Aψ l) * T := by
  rw [mixed_formula χ ψ L hχ hψ hL]
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l hl
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  simp only [norm_mul]
  have hu : -2*R ≤ x+y := by have := hx.1; have := hy.1; linarith
  have hn : i-k+(j-l) ≤ 4 := by omega
  have hχb := hboundχ k x hx
  have hψb := hboundψ l y hy
  have hLb := hboundL _ hn _ hu
  have hχ0 := haχ k
  have hψ0 := haψ l
  gcongr <;> first | positivity | assumption

theorem uniform_jet_bound
    (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (χ ψ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → ℂ) (B : ℝ),
      ContDiffOn ℝ ∞ K (Set.Ioi 0) → 0 ≤ B →
      (∀ j ≤ 4, ∀ x : ℝ, 0 < x → ‖EulerIter j K x‖ ≤ B * Real.rpow x (-c)) →
      ∀ scale : ℝ, 0 < scale →
        jet R (localized χ ψ K scale) ≤ C * B * Real.rpow scale (-c) := by
  have hbχ : ∀ n : ℕ, ∃ A : ℝ, ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv n χ x‖ ≤ A := by
    intro n
    exact isCompact_Icc.exists_bound_of_continuousOn
      (hχ.continuous_iteratedDeriv n (by simp)).continuousOn
  have hbψ : ∀ n : ℕ, ∃ A : ℝ, ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv n ψ x‖ ≤ A := by
    intro n
    exact isCompact_Icc.exists_bound_of_continuousOn
      (hψ.continuous_iteratedDeriv n (by simp)).continuousOn
  choose Aχ haχ using hbχ
  choose Aψ haψ using hbψ
  let Pχ := fun n => |Aχ n| + 1
  let Pψ := fun n => |Aψ n| + 1
  have hPχ : ∀ n, 0 ≤ Pχ n := by intro n; dsimp [Pχ]; positivity
  have hPψ : ∀ n, 0 ≤ Pψ n := by intro n; dsimp [Pψ]; positivity
  have hbPχ : ∀ n, ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv n χ x‖ ≤ Pχ n := by
    intro n x hx; exact (haχ n x hx).trans (by dsimp [Pχ]; have := le_abs_self (Aχ n); linarith)
  have hbPψ : ∀ n, ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv n ψ x‖ ≤ Pψ n := by
    intro n x hx; exact (haψ n x hx).trans (by dsimp [Pψ]; have := le_abs_self (Aψ n); linarith)
  let A := fun i j : ℕ => ∑ l ∈ Finset.range (j+1), ∑ k ∈ Finset.range (i+1),
        ‖(j.choose l : ℂ)‖ * ‖(i.choose k : ℂ)‖ * Pχ k * Pψ l
  let C := (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, A i j) * Real.exp (c*R) + 1
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j; exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hPχ k)) (hPψ l)
  have hsum : 0 ≤ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, A i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro K B hK hB hbound scale hs
  let L := fun u : ℝ => K (scale * Real.exp (u/2))
  have hL : ContDiff ℝ ∞ L := log_smooth K hK scale hs
  let T := B * Real.rpow scale (-c) * Real.exp (c*R)
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hB (Real.rpow_nonneg hs.le _)) (Real.exp_pos _).le
  have hbL : ∀ n ≤ 4, ∀ u, -2*R ≤ u → ‖iteratedDeriv n L u‖ ≤ T :=
    fun n hn u hu => log_iter_bound K hK R c scale B hc hs hB hbound n hn u hu
  have hjet : jet R (localized χ ψ K scale) ≤
      (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, A i j) * T := by
    unfold jet
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hin : i ≤ 2 := by simp only [Finset.mem_range] at hi; omega
    have hjn : j ≤ 2 := by simp only [Finset.mem_range] at hj; omega
    apply csSup_le
    · exact ⟨‖mixed i j (localized χ ψ K scale) 0 0‖,
        0, ⟨by linarith, hR.le⟩, 0, ⟨by linarith, hR.le⟩, rfl⟩
    · intro v hv
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      exact mixed_bound χ ψ L hχ hψ hL R T hT Pχ Pψ hPχ hPψ hbPχ hbPψ hbL
        i j hin hjn x y hx hy
  apply hjet.trans
  dsimp [C, T]
  have hp : 0 ≤ B * Real.rpow scale (-c) := mul_nonneg hB (Real.rpow_nonneg hs.le _)
  have hr : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, A i j) *
      (B * Real.rpow scale (-c) * Real.exp (c*R)) =
      ((∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, A i j) * Real.exp (c*R)) *
        (B * Real.rpow scale (-c)) := by ring
  apply le_of_eq_of_le hr
  have he : ((∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, A i j) * Real.exp (c*R)) *
      (B * Real.rpow scale (-c)) ≤
      (((∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, A i j) * Real.exp (c*R)) + 1) *
        (B * Real.rpow scale (-c)) := mul_le_mul_of_nonneg_right (by linarith) hp
  convert he using 1
  simp only [← Real.rpow_eq_pow]
  ring
end DedekindZetaZeroFree.LargeSieve.Vendor.LogLocalizedJets

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.SmoothAnnularWeight
section






/-
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/DirichletL/QuadraticSieve/InitialBound.lean
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/InitialBound.lean.
Source: github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/DirichletL/QuadraticSieve/InitialBound.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve.Vendor

noncomputable section

open scoped NumberField Classical ContDiff

def annularWeightBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def annularWeight (t : ℝ) : ℝ := annularWeightBump t

@[simp] theorem annularWeightBump_rIn : annularWeightBump.rIn = (1 / 2 : ℝ) := rfl

@[simp] theorem annularWeightBump_rOut : annularWeightBump.rOut = (1 : ℝ) := rfl

theorem annularWeight_contDiff : ContDiff ℝ ∞ annularWeight := by
  exact annularWeightBump.contDiff

theorem annularWeight_hasCompactSupport : HasCompactSupport annularWeight := by
  exact annularWeightBump.hasCompactSupport

theorem annularWeight_nonneg (t : ℝ) : 0 ≤ annularWeight t := by
  exact annularWeightBump.nonneg' t

theorem annularWeight_le_one (t : ℝ) : annularWeight t ≤ 1 := by
  exact annularWeightBump.le_one (x := t)

theorem annularWeight_eq_one {t : ℝ} (h₁ : 1 ≤ t) (h₂ : t ≤ 2) :
    annularWeight t = 1 := by
  refine annularWeightBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff, annularWeightBump_rIn]
  exact ⟨by linarith, by linarith⟩

theorem annularWeight_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    annularWeight t = 0 := by
  refine annularWeightBump.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonpos (by linarith), annularWeightBump_rOut]
  linarith

theorem annularWeight_eq_zero_of_ge {t : ℝ} (ht : 5 / 2 ≤ t) :
    annularWeight t = 0 := by
  refine annularWeightBump.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonneg (by linarith), annularWeightBump_rOut]
  linarith

end

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.MellinConverseAxisInversion
section






namespace DedekindZetaZeroFree

open MeasureTheory
open scoped FourierTransform

theorem mellin_converse_axis_inversion
    (c : ℝ) (g : ℝ → ℂ) (G : ℂ → ℂ)
    (hc : 1 < c) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mellin : MellinConvergent g (-(c : ℂ)))
    (hG_int : Integrable (fun t : ℝ => G ((c : ℂ) + t * Complex.I)))
    (hG_cont : Continuous (fun t : ℝ => G ((c : ℂ) + t * Complex.I)))
    (hg_inv : ∀ x : ℝ, 0 < x → g x = mellinInv (-c) (fun z : ℂ => G (-z)) x) :
    ∀ t : ℝ, mellin g (-((c : ℂ) + t * Complex.I)) = G ((c : ℂ) + t * Complex.I) := by
  classical
  let p : ℝ → ℂ := fun u => Real.exp (c * u) • g (Real.exp (-u))
  let F : ℝ → ℂ := fun y => G ((c : ℂ) - (2 * Real.pi * y : ℝ) * Complex.I)
  have hp_int : Integrable p := by
    have h : Integrable (fun u : ℝ => Real.exp u •
        ((Real.exp u : ℂ) ^ (-(c : ℂ) - 1) • g (Real.exp u))) :=
      (integrable_comp_exp _).mpr hg_mellin
    have hpoint (u : ℝ) : Real.exp u •
        ((Real.exp u : ℂ) ^ (-(c : ℂ) - 1) • g (Real.exp u)) =
        Real.exp (-(c * u)) • g (Real.exp u) := by
      have hexp : (-(c : ℂ) - 1) = ((-c - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hexp, ← Complex.ofReal_cpow (le_of_lt (Real.exp_pos _)), ← Real.exp_mul]
      rw [← smul_assoc, Complex.real_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      have hsum : u + u * (-c - 1) = -(c * u) := by ring
      rw [hsum]
      rfl
    have hh : Integrable (fun u : ℝ => Real.exp (-(c * u)) • g (Real.exp u)) := by
      convert h using 1
      funext u
      exact (hpoint u).symm
    convert hh.comp_neg using 1
    funext u
    simp only [p, neg_mul, neg_neg]
    congr 2 <;> ring
  have hF_int : Integrable F := by
    have h := hG_int.comp_mul_right' (show -(2 * Real.pi) ≠ 0 by simp)
    convert h using 1
    funext y
    simp only [F]
    congr 1
    push_cast
    ring
  have hp_eq (u : ℝ) : p u = 𝓕⁻ F u := by
    dsimp only [p]
    rw [hg_inv _ (Real.exp_pos _), mellinInv_eq_fourierInv _ _ (Real.exp_pos _)]
    simp only [Real.log_exp, neg_neg]
    have hline : (fun y : ℝ => G (-((-c : ℝ) + 2 * Real.pi * y * Complex.I))) = F := by
      funext y
      simp only [F]
      congr 1
      push_cast
      ring
    rw [hline]
    have hpow : (↑(Real.exp (-u)) : ℂ) ^ (↑c : ℂ) = ↑(Real.exp (-(c * u))) := by
      rw [← Complex.ofReal_cpow (le_of_lt (Real.exp_pos _)), ← Real.exp_mul]
      congr 2
      ring
    rw [Complex.ofReal_neg, neg_neg, hpow, ← smul_assoc]
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hF_cont : Continuous F := by
    have h := hG_cont.comp (show Continuous (fun y : ℝ => y * -(2 * Real.pi)) by fun_prop)
    convert h using 1
    funext y
    simp only [F, Function.comp_apply]
    congr 1
    push_cast
    ring
  have hfour_int : Integrable (𝓕 F) := by
    have heq : (𝓕 F) = fun u => p (-u) := by
      funext u
      simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using (hp_eq (-u)).symm
    rw [heq]
    exact hp_int.comp_neg
  have hFF (u : ℝ) : 𝓕 p u = F u := by
    rw [funext hp_eq]
    exact hF_int.fourier_fourierInv_eq hfour_int hF_cont.continuousAt
  intro t
  rw [mellin_eq_fourier]
  have harg : (-((c : ℂ) + ↑t * Complex.I)).im / (2 * Real.pi) = -t / (2 * Real.pi) := by
    simp
  rw [harg]
  have hp_rw : (fun u : ℝ => Real.exp (-(-((c : ℂ) + ↑t * Complex.I)).re * u) •
      g (Real.exp (-u))) = p := by
    funext u
    simp only [p, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im,
      zero_mul, sub_zero, add_zero, neg_neg]
  rw [hp_rw, hFF]
  simp only [F]
  have hscale : 2 * Real.pi * (-t / (2 * Real.pi)) = -t := by
    field_simp
  rw [hscale]
  simp

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactAverages.AveragedKernels
section






noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel
open MeasureTheory Set Filter Topology

private theorem conjugation_saturation_compact
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [CompactSpace K] (π : K → G) (hπ : Continuous π)
    {f : G → ℝ} (hf : HasCompactSupport f) :
    IsCompact ((fun p : K × G => π p.1 * p.2 * (π p.1)⁻¹) ''
      (univ ×ˢ tsupport f)) :=
  (isCompact_univ.prod hf).image (by fun_prop)

theorem averaged_support_subset
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    (π : K → G) (hπ : Continuous π) (μ : Measure K)
    {f : G → ℝ} (hf : HasCompactSupport f) :
    tsupport (fun a : G => ∫ k, f ((π k)⁻¹ * a * π k) ∂μ) ⊆
      (fun p : K × G => π p.1 * p.2 * (π p.1)⁻¹) '' (univ ×ˢ tsupport f) := by
  apply closure_minimal
  · intro a ha
    by_contra h
    apply ha
    apply integral_eq_zero_of_ae
    filter_upwards with k
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact h ⟨(k, (π k)⁻¹ * a * π k), ⟨mem_univ _, ht⟩, by simp [mul_assoc]⟩
  · exact (conjugation_saturation_compact π hπ hf).isClosed

theorem averaged_hasCompactSupport
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    (π : K → G) (hπ : Continuous π) (μ : Measure K)
    {f : G → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun a : G => ∫ k, f ((π k)⁻¹ * a * π k) ∂μ) :=
  (conjugation_saturation_compact π hπ hf).of_isClosed_subset isClosed_closure
    (averaged_support_subset π hπ μ hf)

theorem averaged_continuous
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (π : K → G) (hπ : Continuous π) (μ : Measure K) [IsFiniteMeasure μ]
    {f : G → ℝ} (hf : Continuous f) :
    Continuous (fun a : G => ∫ k, f ((π k)⁻¹ * a * π k) ∂μ) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support isCompact_univ
    (by exact (hf.comp (((hπ.comp continuous_snd).inv.mul continuous_fst).mul
      (hπ.comp continuous_snd))).continuousOn)
    (by simp)

theorem conjugation_saturation_shrinks
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [CompactSpace K]
    (π : K → G) (hπ : Continuous π) {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ U ∈ 𝓝 (1 : G), ∀ k a, a ∈ U → π k * a * (π k)⁻¹ ∈ O := by
  have hc : Continuous (fun p : G × K => π p.2 * p.1 * (π p.2)⁻¹) := by fun_prop
  have he : ∀ᶠ a in 𝓝 (1 : G), ∀ k ∈ (univ : Set K), π k * a * (π k)⁻¹ ∈ O :=
    isCompact_univ.eventually_forall_of_forall_eventually (by
      intro k _
      have ht := (hc.continuousAt (x := (1, k))).preimage_mem_nhds
        (show O ∈ 𝓝 (π k * 1 * (π k)⁻¹) by simpa using hO)
      exact ht)
  refine ⟨_, he, ?_⟩
  intro k a ha
  exact ha k (mem_univ k)

theorem averaged_integrable_parameter
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (π : K → G) (hπ : Continuous π) (μ : Measure K) [IsFiniteMeasure μ]
    {f : G → ℝ} (hf : Continuous f) (a : G) :
    Integrable (fun k => f ((π k)⁻¹ * a * π k)) μ := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact HasCompactSupport.of_compactSpace _

theorem averaged_conjugation_invariant
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]
    (π : K →* G) (μ : Measure K) [μ.IsMulLeftInvariant]
    (f : G → ℝ) (k : K) (a : G) :
    (∫ u, f ((π u)⁻¹ * ((π k)⁻¹ * a * π k) * π u) ∂μ) =
      ∫ u, f ((π u)⁻¹ * a * π u) ∂μ := by
  have he (u : K) : (π u)⁻¹ * ((π k)⁻¹ * a * π k) * π u =
      (π (k * u))⁻¹ * a * π (k * u) := by simp [mul_assoc]
  simp_rw [he]
  exact integral_mul_left_eq_self (μ := μ)
    (fun u => f ((π u)⁻¹ * a * π u)) k

theorem averaged_mass
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (π : K → G) (hπ : Continuous π)
    (μG : Measure G) [μG.IsHaarMeasure]
    (μK : Measure K) [IsProbabilityMeasure μK]
    (hmap : ∀ k, Measure.map (fun a => (π k)⁻¹ * a * π k) μG = μG)
    {f : G → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ a, (∫ k, f ((π k)⁻¹ * a * π k) ∂μK) ∂μG) = ∫ a, f a ∂μG := by
  let S : Set G := (fun p : K × G => π p.1 * p.2 * (π p.1)⁻¹) ''
    (univ ×ˢ tsupport f)
  have hS : IsCompact S := conjugation_saturation_compact π hπ hs
  have hc : Continuous (fun p : G × K => f ((π p.2)⁻¹ * p.1 * π p.2)) := by fun_prop
  have hsup : HasCompactSupport (fun p : G × K => f ((π p.2)⁻¹ * p.1 * π p.2)) := by
    apply (hS.prod isCompact_univ).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hS.prod isCompact_univ).isClosed
    intro p hp
    refine ⟨?_, mem_univ _⟩
    exact ⟨(p.2, (π p.2)⁻¹ * p.1 * π p.2),
      ⟨mem_univ _, subset_tsupport _ hp⟩, by simp [mul_assoc]⟩
  have hi := hc.integrable_of_hasCompactSupport (μ := μG.prod μK) hsup
  rw [integral_integral_swap hi]
  have he (k : K) : (∫ a, f ((π k)⁻¹ * a * π k) ∂μG) = ∫ a, f a ∂μG := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun a : G => (π k)⁻¹ * a * π k) μG)
      hf.aestronglyMeasurable, hmap k]
  simp_rw [he]
  simp

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SmoothCompactTorusExpansion
section






section

namespace DedekindZetaZeroFree

noncomputable section
open scoped BigOperators
open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def shiftDiff {d : Type*} [Fintype d] (f : C(UnitAddTorus d, ℂ)) (a : d → ℝ) : C(UnitAddTorus d, ℂ) :=
  ⟨fun t => f (t + fun i => (a i : UnitAddCircle)) - f t, by fun_prop⟩
private lemma diff_bounds {d : Type*} [Fintype d] (f : C(UnitAddTorus d, ℂ)) (a : d → ℝ) (N : ℕ) (C : ℝ)
    (hf : ContDiff ℝ (N + 1 : ℕ) (fun x : d → ℝ => f (fun i => (x i : UnitAddCircle))))
    (hb : ∀ k ≤ N+1, ∀ x : d → ℝ, ‖iteratedFDeriv ℝ k (fun y : d → ℝ => f (fun i => (y i : UnitAddCircle))) x‖ ≤ C) :
    ContDiff ℝ (N : ℕ) (fun x : d → ℝ => shiftDiff f a (fun i => (x i : UnitAddCircle))) ∧
    (∀ k ≤ N, ∀ x : d → ℝ, ‖iteratedFDeriv ℝ k (fun y : d → ℝ => shiftDiff f a (fun i => (y i : UnitAddCircle))) x‖ ≤ C * ‖a‖) := by
  let F := fun x : d → ℝ => f (fun i => (x i : UnitAddCircle))
  have heq : (fun x : d → ℝ => shiftDiff f a (fun i => (x i : UnitAddCircle))) = (fun x => F (x+a)) - F := by
    funext x
    change f (fun i => (x i : UnitAddCircle) + (a i : UnitAddCircle)) - _ = _
    simp [F, AddCircle.coe_add, Pi.add_apply]
  have ht : ContDiff ℝ (N+1 : ℕ) (fun x => F (x+a)) := hf.comp (contDiff_id.add contDiff_const)
  rw [heq]
  constructor
  · exact (ht.sub hf).of_le (by exact_mod_cast Nat.le_succ N)
  intro k hk x
  rw [iteratedFDeriv_sub (ht.of_le (by exact_mod_cast (show k ≤ N+1 by omega))) (hf.of_le (by exact_mod_cast (show k ≤ N+1 by omega)))]
  simp only [Pi.sub_apply, iteratedFDeriv_comp_add_right]
  have hh := (convex_univ : Convex ℝ (Set.univ : Set (d → ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := iteratedFDeriv ℝ k F) (C := C)
    (fun y _ => (hf.differentiable_iteratedFDeriv (by exact_mod_cast (show k < N+1 by omega))).differentiableAt)
    (fun y _ => by rw [norm_fderiv_iteratedFDeriv]; exact hb (k+1) (by omega) y)
    (Set.mem_univ x) (Set.mem_univ (x+a))
  simpa only [add_sub_cancel_left] using hh
private lemma fourier_shift {d : Type*} [Fintype d] [DecidableEq d]
    (n : d → ℤ) (i : d) (hi : n i ≠ 0) (t : UnitAddTorus d) :
    UnitAddTorus.mFourier (-n) (t + fun j => (((Pi.single i (1 / 2 / (-(n i) : ℝ)) : d → ℝ) j : ℝ) : UnitAddCircle)) = - UnitAddTorus.mFourier (-n) t := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, Pi.add_apply]
  have h : ∀ j ∈ Finset.univ, fourier (-(n j)) (t j + (((Pi.single i (1 / 2 / (-(n i) : ℝ)) : d → ℝ) j) : UnitAddCircle)) =
      if j = i then -fourier (-(n j)) (t j) else fourier (-(n j)) (t j) := by
    intro j hj
    split_ifs with hji
    · subst j
      rw [Pi.single_eq_same]
      simpa only [Int.cast_neg] using fourier_add_half_inv_index (neg_ne_zero.mpr hi) (by norm_num : (0:ℝ)<1) (t i)
    · simp [Pi.single_eq_of_ne hji, hji]
  rw [Finset.prod_congr rfl h]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => fourier (-(n j)) (t j)) (Finset.mem_univ i)]
  simp only [ite_true, neg_mul]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]
private lemma coeff_diff {d : Type*} [Fintype d] [DecidableEq d]
    (f : C(UnitAddTorus d, ℂ)) (n : d → ℤ) (i : d) (hi : n i ≠ 0) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ ‖UnitAddTorus.mFourierCoeff (shiftDiff f (Pi.single i (1/2/(-(n i) : ℝ)))) n‖ := by
  let a : d → ℝ := Pi.single i (1/2/(-(n i) : ℝ))
  let z : UnitAddTorus d := fun j => (a j : UnitAddCircle)
  have hInt (g : C(UnitAddTorus d, ℂ)) : Integrable (fun t => UnitAddTorus.mFourier (-n) t * g t) :=
    (by fun_prop : Continuous (fun t => UnitAddTorus.mFourier (-n) t * g t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hshift : (∫ t, UnitAddTorus.mFourier (-n) t * f (t+z)) = - UnitAddTorus.mFourierCoeff f n := by
    have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus d))) (fun t => UnitAddTorus.mFourier (-n) t * f t) z
    change (∫ t, UnitAddTorus.mFourier (-n) (t + fun j => ((Pi.single i (1/2/(-(n i) : ℝ)) : d → ℝ) j : UnitAddCircle)) * f (t+z)) = _ at h
    simp only [fourier_shift n i hi, neg_mul, integral_neg, UnitAddTorus.mFourierCoeff, smul_eq_mul] at h ⊢
    linear_combination -h
  have hcoef : UnitAddTorus.mFourierCoeff (shiftDiff f a) n = -2 * UnitAddTorus.mFourierCoeff f n := by
    simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul, shiftDiff, ContinuousMap.coe_mk, mul_sub]
    change (∫ t, UnitAddTorus.mFourier (-n) t * f (t+z) - UnitAddTorus.mFourier (-n) t * f t) = _
    have h1 : Integrable (fun t => UnitAddTorus.mFourier (-n) t * f (t+z)) := hInt ⟨fun t => f (t+z), by fun_prop⟩
    rw [integral_sub h1 (hInt f), hshift]
    simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul]
    ring
  rw [hcoef, norm_mul]
  norm_num
  linarith [norm_nonneg (UnitAddTorus.mFourierCoeff f n)]
private lemma shift_norm_le {d : Type*} [Fintype d] [DecidableEq d]
    (n : d → ℤ) (i : d) (hi : n i ≠ 0) :
    ‖(Pi.single i (1/2/(-(n i) : ℝ)) : d → ℝ)‖ ≤ (max 1 |(n i : ℝ)|)⁻¹ := by
  have hn : (n i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hab : 1 ≤ |(n i : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |n i| by cases lt_or_gt_of_ne hi with | inl h => rw [abs_of_neg h]; omega | inr h => rw [abs_of_pos h]; omega)
  rw [max_eq_right hab, Pi.norm_single, norm_div, Real.norm_eq_abs, norm_neg, Real.norm_eq_abs]
  norm_num
  rw [div_eq_mul_inv]
  nlinarith [inv_nonneg.mpr (abs_nonneg (n i : ℝ))]
private lemma coeff_bound {d : Type*} [Fintype d] (f : C(UnitAddTorus d, ℂ)) (n : d → ℤ) (C : ℝ)
    (hb : ∀ x : d → ℝ, ‖f (fun i => (x i : UnitAddCircle))‖ ≤ C) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ C := by
  have ht : ∀ t : UnitAddTorus d, ‖f t‖ ≤ C := by
    intro t
    have hs : ∀ i, ∃ x : ℝ, (x : UnitAddCircle) = t i := fun i => QuotientAddGroup.mk_surjective (t i)
    choose x hx using hs
    simpa only [hx] using hb x
  have hm : ∀ t : UnitAddTorus d, ‖UnitAddTorus.mFourier (-n) t‖ = 1 := by
    intro t
    simp [UnitAddTorus.mFourier, norm_prod, fourier_apply, Circle.norm_coe]
  simpa only [UnitAddTorus.mFourierCoeff, smul_eq_mul, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
      (Filter.Eventually.of_forall (fun t => by simpa only [norm_mul, hm t, one_mul] using ht t))
private lemma coeff_list {d : Type*} [Fintype d] [DecidableEq d]
    (l : List d) (f : C(UnitAddTorus d, ℂ)) (C : ℝ) (hC : 0 ≤ C)
    (hf : ContDiff ℝ (l.length : ℕ) (fun x : d → ℝ => f (fun i => (x i : UnitAddCircle))))
    (hb : ∀ k ≤ l.length, ∀ x : d → ℝ, ‖iteratedFDeriv ℝ k (fun y : d → ℝ => f (fun i => (y i : UnitAddCircle))) x‖ ≤ C)
    (n : d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ C * (l.map (fun i => (max 1 |(n i : ℝ)|)⁻¹)).prod := by
  induction l generalizing f C with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    exact coeff_bound f n C (fun x => by simpa only [norm_iteratedFDeriv_zero] using hb 0 (by simp) x)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    by_cases hi : n i = 0
    · simp only [hi, Int.cast_zero, abs_zero, max_eq_left zero_le_one, inv_one, one_mul]
      exact ih f C hC (hf.of_le (by simp only [List.length_cons]; exact_mod_cast Nat.le_succ l.length))
        (fun k hk x => hb k (by simp only [List.length_cons]; omega) x)
    · let a : d → ℝ := Pi.single i (1/2/(-(n i) : ℝ))
      obtain ⟨hfd, hbd⟩ := diff_bounds f a l.length C hf hb
      have hh := ih (shiftDiff f a) (C * ‖a‖) (mul_nonneg hC (norm_nonneg _)) hfd hbd
      calc
        ‖UnitAddTorus.mFourierCoeff f n‖ ≤ ‖UnitAddTorus.mFourierCoeff (shiftDiff f a) n‖ := coeff_diff f n i hi
        _ ≤ (C * ‖a‖) * (l.map (fun j => (max 1 |(n j : ℝ)|)⁻¹)).prod := hh
        _ ≤ (C * (max 1 |(n i : ℝ)|)⁻¹) * (l.map (fun j => (max 1 |(n j : ℝ)|)⁻¹)).prod := by
          gcongr
          · exact List.prod_nonneg (fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; positivity)
          · exact shift_norm_le n i hi
        _ = _ := by ring

theorem compactTorus_mFourierCoeff_decay_of_deriv_bound
    {d : Type*} [Fintype d] (f : C(UnitAddTorus d, ℂ)) (C : ℝ)
    (hC : 0 ≤ C)
    (hf : ContDiff ℝ (2 * Fintype.card d : ℕ)
      (fun x : d → ℝ => f (fun i => (x i : UnitAddCircle))))
    (hbound : ∀ k ≤ 2 * Fintype.card d, ∀ x : d → ℝ,
      ‖iteratedFDeriv ℝ k
        (fun y : d → ℝ => f (fun i => (y i : UnitAddCircle))) x‖ ≤ C) :
    ∀ n : d → ℤ, ‖UnitAddTorus.mFourierCoeff f n‖ ≤
      C * ∏ i : d, ((max 1 |(n i : ℝ)|) ^ 2)⁻¹ := by
  classical
  intro n
  let l := Finset.univ.toList ++ (Finset.univ : Finset d).toList
  have hlen : l.length = 2 * Fintype.card d := by simp [l]; omega
  have hh := coeff_list l f C hC (by simpa only [hlen] using hf) (by simpa only [hlen] using hbound) n
  convert hh using 1
  simp only [l, List.map_append, List.prod_append, Finset.prod_map_toList]
  rw [← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [pow_two, mul_inv]

end
end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree

noncomputable section
open scoped BigOperators

private lemma max_inv_sq_le_four (x : ℝ) :
    ((max 1 |x|) ^ 2)⁻¹ ≤ 4 * ((1 + |x|) ^ 2)⁻¹ := by
  set m : ℝ := max 1 |x| with hm_def
  have hm1 : (1 : ℝ) ≤ m := le_max_left _ _
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le one_pos hm1
  have hm2pos : (0 : ℝ) < m ^ 2 := by positivity
  have hle : 1 + |x| ≤ 2 * m := by
    rcases lt_or_ge |x| 1 with h | h
    · rw [hm_def, max_eq_left (le_of_lt h)]; linarith
    · rw [hm_def, max_eq_right h]; linarith
  have hpos2 : (0 : ℝ) < (1 + |x|) ^ 2 := by positivity
  have hsq : (1 + |x|) ^ 2 ≤ 4 * m ^ 2 := by
    have hnn : (0 : ℝ) ≤ 2 * m := by positivity
    nlinarith [hle, abs_nonneg x, hnn, hmpos]
  have key : (1 : ℝ) / (m ^ 2) ≤ 4 / (1 + |x|) ^ 2 := by
    rw [div_le_div_iff₀ hm2pos hpos2]
    linarith [hsq]
  simpa [hm_def, div_eq_mul_inv] using key

theorem compactTorus_product_decay_comparison
    {d : Type*} [Fintype d] (x : d → ℝ) :
    (∏ i : d, ((max 1 |x i|) ^ 2)⁻¹) ≤
      (4 : ℝ) ^ Fintype.card d * ∏ i : d, ((1 + |x i|) ^ 2)⁻¹ := by
  calc (∏ i : d, ((max 1 |x i|) ^ 2)⁻¹)
      ≤ ∏ i : d, (4 * ((1 + |x i|) ^ 2)⁻¹) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact inv_nonneg.mpr (sq_nonneg _)
        · intro i _
          exact max_inv_sq_le_four (x i)
    _ = (4 : ℝ) ^ Fintype.card d * ∏ i : d, ((1 + |x i|) ^ 2)⁻¹ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end
end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1000000

private lemma summable_int_inv_one_add_abs_sq :
    Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h
  apply Summable.of_nat_of_neg
  · simpa using hnat
  · simpa using hnat

private lemma summable_mul_prod_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))]
  refine ⟨fun a => hg.mul_left (f a), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

private lemma summable_pi_prod_of_equiv {d d' : Type*} [Fintype d] [Fintype d'] (e : d ≃ d')
    (w : ℤ → ℝ) (h : Summable (fun m : d' → ℤ => ∏ i : d', w (m i))) :
    Summable (fun n : d → ℤ => ∏ i : d, w (n i)) := by
  let φ : (d → ℤ) ≃ (d' → ℤ) :=
    { toFun := fun n => fun i' => n (e.symm i')
      invFun := fun m => fun i => m (e i)
      left_inv := by intro n; funext i; simp
      right_inv := by intro m; funext i'; simp }
  have h1 : Summable ((fun m : d' → ℤ => ∏ i : d', w (m i)) ∘ φ) :=
    (Equiv.summable_iff φ).mpr h
  have hfun : (fun n : d → ℤ => ∏ i : d, w (n i)) =
      (fun m : d' → ℤ => ∏ i : d', w (m i)) ∘ φ := by
    funext n
    show ∏ i : d, w (n i) = ∏ i' : d', w (n (e.symm i'))
    exact (Equiv.prod_comp e.symm (fun i : d => w (n i))).symm
  rw [hfun]
  exact h1

private lemma summable_pi_prod_of_summable {d : Type*} [Fintype d] (w : ℤ → ℝ)
    (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n) :
    Summable (fun n : d → ℤ => ∏ i : d, w (n i)) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun d _ => Summable (fun n : d → ℤ => ∏ i : d, w (n i))) ?_ ?_ ?_ d
  · intro α β inst e ih
    letI : Fintype α := Fintype.ofEquiv β e.symm
    exact summable_pi_prod_of_equiv e.symm w ih
  · exact Summable.of_finite
  · intro α _ ih
    have hmain : Summable (fun p : ℤ × (α → ℤ) => w p.1 * ∏ i : α, w (p.2 i)) :=
      summable_mul_prod_of_nonneg hw ih hw0 (fun m => Finset.prod_nonneg fun i _ => hw0 _)
    let φ : (Option α → ℤ) ≃ ℤ × (α → ℤ) :=
      { toFun := fun n => (n none, fun i => n (some i))
        invFun := fun p => fun o => o.elim p.1 p.2
        left_inv := by intro n; funext o; cases o <;> rfl
        right_inv := by intro p; cases p; rfl }
    have h1 : Summable ((fun p : ℤ × (α → ℤ) => w p.1 * ∏ i : α, w (p.2 i)) ∘ φ) :=
      (Equiv.summable_iff φ).mpr hmain
    have hfun : (fun n : Option α → ℤ => ∏ i : Option α, w (n i)) =
        (fun p : ℤ × (α → ℤ) => w p.1 * ∏ i : α, w (p.2 i)) ∘ φ := by
      funext n
      show ∏ i : Option α, w (n i) = w (n none) * ∏ i : α, w (n (some i))
      exact Fintype.prod_option (fun i => w (n i))
    rw [hfun]
    exact h1

theorem compactTorus_summable_product_decay
    {d : Type*} [Fintype d] :
    Summable (fun n : d → ℤ => ∏ i : d, ((1 + |(n i : ℝ)|) ^ 2)⁻¹) := by
  exact summable_pi_prod_of_summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹)
    summable_int_inv_one_add_abs_sq (fun _ => inv_nonneg.mpr (sq_nonneg _))

end
end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree

noncomputable section
open scoped BigOperators
open Filter Set

def compactTorusLift {d : Type*} (f : UnitAddTorus d → ℂ) : (d → ℝ) → ℂ :=
  fun x => f (fun i => (x i : UnitAddCircle))

theorem compactTorus_parametric_mFourier {d P : Type*} [Fintype d]
    [TopologicalSpace P] [CompactSpace P]
    (f : P → C(UnitAddTorus d, ℂ))
    (hcontinuous : Continuous (fun z : P × UnitAddTorus d => f z.1 z.2))
    (hregular : ∀ p, ContDiff ℝ (2 * (Fintype.card d + 1) : ℕ)
      (compactTorusLift (f p)))
    (hderivatives : ∀ k ≤ 2 * (Fintype.card d + 1),
      Continuous (fun z : P × (d → ℝ) =>
        iteratedFDeriv ℝ k (compactTorusLift (f z.1)) z.2))
    (hbounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : P) (k : ℕ),
      k ≤ 2 * (Fintype.card d + 1) → ∀ t : d → ℝ,
      ‖iteratedFDeriv ℝ k (compactTorusLift (f p)) t‖ ≤ C) :
    (∃ b : (d → ℤ) → ℝ, Summable b ∧ (∀ n, 0 ≤ b n) ∧
      ∀ p n, ‖UnitAddTorus.mFourierCoeff (f p) n‖ ≤ b n) ∧
    (∀ p, Summable (UnitAddTorus.mFourierCoeff (f p))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      (∑' n : d → ℤ, ‖UnitAddTorus.mFourierCoeff (f p) n‖) ≤ C) ∧
    TendstoUniformly
      (fun s : Finset (d → ℤ) => fun z : P × UnitAddTorus d =>
        ∑ n ∈ s, UnitAddTorus.mFourierCoeff (f z.1) n *
          UnitAddTorus.mFourier n z.2)
      (fun z : P × UnitAddTorus d => f z.1 z.2) atTop ∧
    TendstoLocallyUniformly
      (fun s : Finset (d → ℤ) => fun p : P =>
        ∑ n ∈ s, UnitAddTorus.mFourierCoeff (f p) n • UnitAddTorus.mFourier n)
      f atTop := by
  have hmajorant : ∃ b : (d → ℤ) → ℝ, Summable b ∧ (∀ n, 0 ≤ b n) ∧
      ∀ p n, ‖UnitAddTorus.mFourierCoeff (f p) n‖ ≤ b n := by
    classical
    obtain ⟨C, hC, hCbound⟩ := hbounded
    let A : ℝ := C * (4 : ℝ) ^ Fintype.card d
    let w : (d → ℤ) → ℝ :=
      fun n => ∏ i : d, ((1 + |(n i : ℝ)|) ^ 2)⁻¹
    have hA : 0 ≤ A := mul_nonneg hC (pow_nonneg (by norm_num) _)
    have hw : Summable w := compactTorus_summable_product_decay
    refine ⟨fun n => A * w n, hw.mul_left A, ?_, ?_⟩
    · intro n
      exact mul_nonneg hA (Finset.prod_nonneg (fun i _ =>
        inv_nonneg.mpr (sq_nonneg _)))
    · intro p n
      have horder : 2 * Fintype.card d ≤ 2 * (Fintype.card d + 1) := by omega
      have hf : ContDiff ℝ (2 * Fintype.card d : ℕ) (compactTorusLift (f p)) :=
        (hregular p).of_le (by exact_mod_cast horder)
      have hdecay := compactTorus_mFourierCoeff_decay_of_deriv_bound (f p) C hC hf
        (fun k hk x => hCbound p k (hk.trans horder) x) n
      calc
        ‖UnitAddTorus.mFourierCoeff (f p) n‖ ≤
            C * ∏ i : d, ((max 1 |(n i : ℝ)|) ^ 2)⁻¹ := hdecay
        _ ≤ C * ((4 : ℝ) ^ Fintype.card d * w n) :=
          mul_le_mul_of_nonneg_left
            (compactTorus_product_decay_comparison (fun i => (n i : ℝ))) hC
        _ = A * w n := (mul_assoc _ _ _).symm
  obtain ⟨b, hb, hbpos, hbound⟩ := hmajorant
  have hn : ∀ p, Summable (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff (f p) n‖) :=
    fun p => hb.of_nonneg_of_le (fun n => norm_nonneg _) (hbound p)
  have hs : ∀ p, Summable (UnitAddTorus.mFourierCoeff (f p)) :=
    fun p => (hn p).of_norm
  refine ⟨⟨b, hb, hbpos, hbound⟩, hs, ⟨∑' n, b n, tsum_nonneg hbpos, ?_⟩, ?_, ?_⟩
  · intro p
    exact (hn p).tsum_le_tsum (hbound p) hb
  · have h := tendstoUniformly_tsum hb (fun n (z : P × UnitAddTorus d) =>
      calc
        ‖UnitAddTorus.mFourierCoeff (f z.1) n * UnitAddTorus.mFourier n z.2‖
          ≤ ‖UnitAddTorus.mFourierCoeff (f z.1) n‖ * ‖UnitAddTorus.mFourier n‖ := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((UnitAddTorus.mFourier n).norm_coe_le_norm z.2) (norm_nonneg _)
        _ = ‖UnitAddTorus.mFourierCoeff (f z.1) n‖ := by
          rw [UnitAddTorus.mFourier_norm, mul_one]
        _ ≤ b n := hbound z.1 n)
    convert h using 1
    ext z
    simpa only [smul_eq_mul] using
      (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (hs z.1) z.2).tsum_eq.symm
  · have h := tendstoUniformly_tsum hb (fun n (p : P) =>
      calc
        ‖UnitAddTorus.mFourierCoeff (f p) n • UnitAddTorus.mFourier n‖
          = ‖UnitAddTorus.mFourierCoeff (f p) n‖ := by
            rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
        _ ≤ b n := hbound p n)
    have heq : (fun p => ∑' n, UnitAddTorus.mFourierCoeff (f p) n •
        UnitAddTorus.mFourier n) = f := by
      funext p
      exact (UnitAddTorus.hasSum_mFourier_series_of_summable (hs p)).tsum_eq
    rw [heq] at h
    exact h.tendstoLocallyUniformly

end
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.UpperRootTranslationsAndSectionDetermination
section






open scoped NumberField Valued Topology
open NumberField IsDedekindDomain ValuativeRel
namespace DedekindZetaZeroFree.KPActualScalarBinding
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneOpenCellKernel
open KPRankOneCenterInducedDiagonalComparison KPRankOneReverseRegulatorShells KPActualScalarBinding
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F)) (S : ActualKPBinding F ζ hζ q)
variable (P : Polarization S.heisenberg) [DecidableEq S.D]
private theorem upper_shift_coordinate (x s : LocalField F q) :
    openCoordinate F ζ hζ q x * nLift F ζ hζ q s = openCoordinate F ζ hζ q (x+s) := by
  simp only [openCoordinate, mul_assoc, nLift, ← KPPGLLocalCover.N_add]

theorem shifted_profile_lc (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ)
    (s : LocalField F q) : IsLocallyConstant (fun x => φ (x+s)) :=
  hφ.comp_continuous (continuous_id.add continuous_const)

theorem shifted_profile_compact (φ : LocalField F q → ℂ) (hcφ : HasCompactSupport φ)
    (s : LocalField F q) : HasCompactSupport (fun x => φ (x+s)) :=
  hcφ.comp_homeomorph (Homeomorph.addRight s)

theorem actual_pure_upper_shift
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (s : LocalField F q) :
    centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus (additiveParameter F q r)
      (nLift F ζ hζ q s)
      (actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P) rep hrep d φ hφ hcφ r) =
    actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P) rep hrep d
      (fun x => φ (x+s)) (shifted_profile_lc F q φ hφ s)
      (shifted_profile_compact F q φ hcφ s) r := by
  apply centerSection_open_cell_ext F ζ hζ q S.heisenberg S.borel .plus
    (additiveParameter F q r)
  · intro x
    apply (centerCoordinates S.heisenberg rep hrep).injective
    change centerCoordinates S.heisenberg rep hrep
      ((actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P) rep hrep d φ hφ hcφ r).val
        (openCoordinate F ζ hζ q x * nLift F ζ hζ q s)) = _
    rw [upper_shift_coordinate]
    rw [(actualSection_spec F ζ hζ q S.heisenberg S.borel P (S.openCell P)
      rep hrep d φ hφ hcφ r).1 (x+s)]
    exact ((actualSection_spec F ζ hζ q S.heisenberg S.borel P (S.openCell P)
      rep hrep d (fun x => φ (x+s)) _ _ r).1 x).symm
  · intro g hg
    change (actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
      rep hrep d φ hφ hcφ r).val (g * nLift F ζ hζ q s) = 0
    apply (actualSection_spec F ζ hζ q S.heisenberg S.borel P (S.openCell P)
      rep hrep d φ hφ hcφ r).2
    rintro ⟨b,x,he⟩
    have hn : nLift F ζ hζ q s * nLift F ζ hζ q (-s) = 1 := by
      rw [nLift, nLift, ← KPPGLLocalCover.N_add]; simp [KPPGLLocalCover.N]
    apply hg
    refine ⟨b,x-s,?_⟩
    have h := congrArg (fun a : Cover F ζ hζ q => a*nLift F ζ hζ q (-s)) he
    simpa [mul_assoc, hn, upper_shift_coordinate, sub_eq_add_neg] using h
  · exact (actualSection_spec F ζ hζ q S.heisenberg S.borel P (S.openCell P)
      rep hrep d (fun x => φ (x+s)) _ _ r).2
 abbrev K := LocalField F q
 abbrev G := Cover F ζ hζ q
open KPJacquetBruhatCharts KPLocalSmoothRepresentation
 def mu (s : K F q) : KPRankOneInduction.GL2 F q :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,1;-1,-s] (by simp [Matrix.det_fin_two])
private theorem proj_mu (s : K F q) :
    projection F ζ hζ q (openCoordinate F ζ hζ q s) = Matrix.ProjGenLinGroup.mk (mu F q s) := by
  have hp : projection F ζ hζ q (signedWeyl F ζ hζ q) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (K F q)) := by
    change Matrix.ProjGenLinGroup.mk (signedWeylRaw F ζ hζ q).g = _
    rw [signedWeyl_matrix]
  have hn : projection F ζ hζ q (nLift F ζ hζ q s) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (K F q) s) := rfl
  have hm : (KubotaRankTwo.w (K F q))⁻¹ * KubotaRankTwo.n (K F q) s = mu F q s := by
    apply inv_mul_eq_of_eq_mul
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.coe_w, KubotaRankTwo.coe_n, mu, Matrix.mul_apply]
  rw [openCoordinate, map_mul, map_inv, hp, hn, ← map_inv, ← map_mul, hm]
private theorem omega_signed_factor (x : G F ζ hζ q) (hx : x ∈ omega F ζ hζ q) :
    ∃ b : Borel F ζ hζ q, x = b.val * openCoordinate F ζ hζ q
      (omegaCoordinate F ζ hζ q ⟨x,hx⟩) := by
  let s := omegaCoordinate F ζ hζ q ⟨x,hx⟩
  have hb : x * (openCoordinate F ζ hζ q s)⁻¹ ∈ Borel F ζ hζ q := by
    obtain ⟨A,hA,hc⟩ := hx
    have hs : s = A 1 1 / A 1 0 := omegaCoordinate_eq F ζ hζ q ⟨x,⟨A,hA,hc⟩⟩ A hA
    refine ⟨A * (mu F q s)⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_inv, proj_mu, hA]
    · have hi : (mu F q s)⁻¹ = Matrix.GeneralLinearGroup.mkOfDetNeZero
          !![-s,-1;1,0] (by simp [Matrix.det_fin_two]) := by
        apply inv_eq_of_mul_eq_one_right
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mu, Matrix.mul_apply]
      rw [hi]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
      field_simp
      ring
  exact ⟨⟨_,hb⟩, by simp [s, mul_assoc]⟩

private theorem nonzero_near_zero (U : Set (K F q)) (hU : U ∈ nhds 0) :
    ∃ y : K F q, y ∈ U ∧ y ≠ 0 := by
  obtain ⟨γ,hγ,hsub⟩ := (IsValuativeTopology.hasBasis_nhds_zero' (K F q)).mem_iff.mp hU
  obtain ⟨δ,hδ,hδ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation (K F q))
  obtain ⟨y,hy⟩ := ValuativeRel.valuation_surjective (min γ 1 * valuation (K F q) δ)
  have hp : 0 < min γ 1 := lt_min (zero_lt_iff.mpr hγ) (by simp)
  have hdy : valuation (K F q) δ ≠ 0 := by simpa
  have hlt : valuation (K F q) y < γ := by
    rw [hy]
    exact (mul_lt_of_lt_one_right hp hδ1).trans_le (min_le_left _ _)
  exact ⟨y,hsub hlt,by
    intro hz
    rw [hz,map_zero] at hy
    exact (mul_ne_zero hp.ne' hdy) hy.symm⟩

omit [DecidableEq S.D] in

theorem actual_open_coordinate_injective (z : ℂ)
    (a b : centerSectionSpace F ζ hζ q S.heisenberg S.borel .plus z)
    (he : ∀ s : LocalField F q,
      a.val (openCoordinate F ζ hζ q s) = b.val (openCoordinate F ζ hζ q s)) : a = b := by
  have ho : ∀ x ∈ omega F ζ hζ q, a.val x = b.val x := by
    intro x hx
    obtain ⟨c,hc⟩ := omega_signed_factor F ζ hζ q x hx
    let c' : S.borel.B := ⟨c.val,by
      rw [S.borel_eq]; exact c.property⟩
    rw [hc]
    exact (a.property.1 c' _).trans
      ((congrArg (centerInducingAction F ζ hζ q S.heisenberg S.borel .plus z c') (he _)).trans
        (b.property.1 c' _).symm)
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ omega F ζ hζ q
  · exact ho x hx
  · have hxB : x ∈ Borel F ζ hζ q := by
      change x ∈ (Borel F ζ hζ q : Set (G F ζ hζ q))
      rw [← omega_complement F ζ hζ q]; exact hx
    obtain ⟨U,hU⟩ := a.property.2
    obtain ⟨V,hV⟩ := b.property.2
    have hL := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.1
    have hn : {y : K F q | KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) y ∈ U ⊓ V} ∈ nhds 0 := by
      apply hL.continuousAt.preimage_mem_nhds
      simpa [KPPGLLocalCover.LowerN] using (U ⊓ V).isOpen.mem_nhds (U ⊓ V).one_mem
    obtain ⟨y,hy,hy0⟩ := nonzero_near_zero F q _ hn
    have hxy : x * KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) y ∈ omega F ζ hζ q := by
      obtain ⟨A,hA,hc⟩ := hxB
      have hd : A 1 1 ≠ 0 := by
        intro hd; exact A.det_ne_zero (by simp [Matrix.det_fin_two,hc,hd])
      refine ⟨A * KPStandardLocalRootLifts.lowerN (K F q) y,?_,?_⟩
      · have hl : projection F ζ hζ q (KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) y) =
            Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.lowerN (K F q) y) := rfl
        rw [map_mul,map_mul,hA,hl]
      · simpa [KPStandardLocalRootLifts.lowerN, Matrix.mul_apply, Fin.sum_univ_two,hc] using mul_ne_zero hd hy0
    have ha := congrFun (hU _ hy.1) x
    have hb := congrFun (hV _ hy.2) x
    exact ha.symm.trans ((ho _ hxy).trans hb)

end
end DedekindZetaZeroFree.KPActualScalarBinding

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.U2CharacterConvolutionOrthogonality
section









section

namespace DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation

open MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

abbrev RawU2 := Matrix.unitaryGroup (Fin 2) ℂ

abbrev RawHarmonicType (d : ℕ) := Fin d → ℕ

noncomputable def rawSymmetricPowerTrace (n : ℕ) (g : RawU2) : ℂ :=
  match n with
  | 0 => 1
  | 1 => Matrix.trace g.val
  | n + 2 => Matrix.trace g.val * rawSymmetricPowerTrace (n + 1) g -
      Matrix.det g.val * rawSymmetricPowerTrace n g

noncomputable def rawRankOneCharacter (ℓ : ℕ) (g : RawU2) : ℂ :=
  rawSymmetricPowerTrace (2 * ℓ) g / Matrix.det g.val ^ ℓ

noncomputable def rawCharacter {d : ℕ} (ℓ : RawHarmonicType d)
    (g : Fin d → RawU2) : ℂ :=
  ∏ j, rawRankOneCharacter (ℓ j) (g j)

end DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.PU2CharactersAndQuotientTopology
section






namespace DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.CharacterExpansion

open MeasureTheory

open scoped Matrix.Norms.L2Operator InnerProductSpace

theorem cover_compactSpace : CompactSpace RawU2 := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_unitary
  · apply (Metric.isBounded_iff_subset_closedBall 0).mpr
    refine ⟨1, ?_⟩
    intro g hg
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq (CStarRing.norm_coe_unitary ⟨g, hg⟩)

end DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.CharacterExpansion

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PU2TracePeakApproximation
section






section

namespace DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.CharacterExpansion

open MeasureTheory

open scoped Matrix.Norms.L2Operator InnerProductSpace

instance su2NormBridgeCompactSpace : CompactSpace RawU2 := cover_compactSpace

end DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.CharacterExpansion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ExceptionalMinusConservativity
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.MinusLengthSteps
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalJacquetImage PlusLengthSteps
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable (S : RawFiniteInducingData F ζ hζ q)

 def rawSectionEquiv (P : Polarization S.heisenberg) :
    (IMinus S.borel P).Equiv
      (smoothIndRepresentation S.borel.B (inducingAction S.borel P .minus 0) 1) := by
  let fwd : sectionSpace S.borel P .minus 0 →ₗ[ℂ]
      SmoothInd S.borel.B (inducingAction S.borel P .minus 0) 1 :=
    { toFun := fun f => ⟨⟨f.val, by
        intro b g
        simpa [normalizedSectionRepresentation_apply] using f.property.1 b g⟩, by
        rw [SmoothInd, mem_smoothSubmodule]
        obtain ⟨J, hJ⟩ := f.property.2
        exact ⟨J, fun j hj => Subtype.ext (hJ j hj)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let rev : SmoothInd S.borel.B (inducingAction S.borel P .minus 0) 1 →ₗ[ℂ]
      sectionSpace S.borel P .minus 0 :=
    { toFun := fun f => ⟨f.val.val, by
        constructor
        · intro b g
          simpa [normalizedSectionRepresentation_apply] using f.val.property b g
        · obtain ⟨J, hJ⟩ := (mem_smoothSubmodule _ _).mp f.property
          exact ⟨J, fun j hj => congrArg Subtype.val (hJ j hj)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Representation.Equiv.mk
    { toLinearMap := fwd
      invFun := rev
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl }
    (by intro g; ext f x; rfl)
private theorem rawAdmissible (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
    exact Admissible (IMinus S.borel P) := by
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  let ht := KPPGLLocalCover.finite_topological_cover F ζ hζ q m hm
  letI := ht.1
  letI : Module.Finite ℂ (InducedModule P) := tau_moduleFinite S.heisenberg P
  have hc : Continuous (KPLocalSmoothRepresentation.projection F ζ hζ q) :=
    (by
      letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
      apply (QuotientGroup.isQuotientMap_mk
        (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))).continuous_iff.mpr
      exact QuotientGroup.continuous_mk : Continuous (KPLocalSmoothRepresentation.ordinaryPGLMap F q)).comp ht.2.2.2.1.continuous
  have ho : IsOpenMap (KPLocalSmoothRepresentation.projection F ζ hζ q) :=
    (by
      letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
      apply IsOpenMap.of_comp
        (QuotientGroup.continuous_mk (N := KPPGLLocalCover.scalarSubgroup F (Sum.inr q)))
        (QuotientGroup.mk'_surjective _)
      exact QuotientGroup.isOpenMap_coe : IsOpenMap (KPLocalSmoothRepresentation.ordinaryPGLMap F q)).comp ht.2.2.2.1.isOpenMap
  have hs : Function.Surjective (KPLocalSmoothRepresentation.projection F ζ hζ q) := by
    intro g
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    obtain ⟨b, hb⟩ := KPPGLLocalCover.projection_surjective F ζ hζ (Sum.inr q)
      (KPPGLLocalCover.baseQuotient F (Sum.inr q) A)
    exact ⟨b, congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q) hb⟩
  have ha := smoothInd_admissible_of_compact_quotient S.borel.B
    (inducingAction S.borel P .minus 0) 1
    (by rw [S.borel_eq]; exact KPRankOneInduction.coveredBorel_closed F q _ hc)
    (by rw [S.borel_eq]; exact KPRankOneInduction.coveredFlag_compact F q _ hc ho hs)
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  letI : AddCommGroup (EqSections S.borel.B (inducingAction S.borel P .minus 0) 1) :=
    (EqSections S.borel.B (inducingAction S.borel P .minus 0) 1).addCommGroup
  letI : AddCommGroup (SmoothInd S.borel.B (inducingAction S.borel P .minus 0) 1) :=
    (SmoothInd S.borel.B (inducingAction S.borel P .minus 0) 1).addCommGroup
  let e := rawSectionEquiv F ζ hζ q S P
  intro J
  let f : fixedSubmodule (IMinus S.borel P) J.toOpenSubgroup.toSubgroup →ₗ[ℂ]
      fixedSubmodule (smoothIndRepresentation S.borel.B (inducingAction S.borel P .minus 0) 1)
        J.toOpenSubgroup.toSubgroup :=
    (e.toLinearMap.comp (fixedSubmodule (IMinus S.borel P) J.toOpenSubgroup.toSubgroup).subtype).codRestrict _
      (fun x => fun g => by
        exact (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g.val x.val).symm.trans
          (congrArg e (x.property g)))
  letI := ha J
  apply Module.Finite.of_injective f
  intro x y hxy
  apply Subtype.ext
  exact e.injective (congrArg Subtype.val hxy)
private theorem rawRoot_eq (P : Polarization S.heisenberg) :
    KPLocalJacquetImage.root S.borel = KPLocalSmoothRepresentation.upperRoot F ζ hζ q := by
  ext x
  exact (S.openCell P).upper_eq x

private theorem rawMap_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : Polarization S.heisenberg)
    (σ : Representation ℂ (ActualCover F ζ hζ q) V)
    [Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q σ)]
    (f : σ.IntertwiningMap (IMinus S.borel P)) : f = 0 := by
  let ev : V →ₗ[ℂ] InducedModule P :=
    { toFun := fun v => (f v).val 1
      map_add' := by intros; simp only [map_add]; rfl
      map_smul' := by intros; simp only [map_smul]; rfl }
  have hk : jacquetRelations S.borel σ ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, v⟩, rfl⟩
    change ev (σ (KPLocalJacquetImage.root S.borel x) v - v) = 0
    rw [map_sub]
    change (f (σ (KPLocalJacquetImage.root S.borel x) v)).val 1 - (f v).val 1 = 0
    rw [f.isIntertwining]
    change (f v).val (1 * KPLocalJacquetImage.root S.borel x) - (f v).val 1 = 0
    rw [one_mul]
    have hc := (f v).property.1 (S.borel.upperRoot x) 1
    simp only [mul_one] at hc
    change (f v).val (S.borel.upperRoot x : ActualCover F ζ hζ q) - (f v).val 1 = 0
    rw [hc, upperRoot_trivial, sub_self]
  have hz : Subsingleton (Jacquet S.borel σ) := by
    simpa only [Jacquet, rawRoot_eq F ζ hζ q S P,
      KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial] using
      (inferInstance : Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q σ))
  let evq := (jacquetRelations S.borel σ).liftQ ev hk
  have he : ∀ v, ev v = 0 := by
    intro v
    have h : (jacquetRelations S.borel σ).mkQ v = 0 := @Subsingleton.elim _ hz _ _
    have hh := congrArg evq h
    change ev v = evq 0 at hh
    simpa using hh
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext g
  have h := he (σ g v)
  change (f (σ g v)).val 1 = 0 at h
  rw [f.isIntertwining] at h
  change (f v).val (1 * g) = 0 at h
  change (f v).val g = 0
  simpa only [one_mul] using h

private theorem rawDetection (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
    exact KPLocalPrincipalSeriesCuspidalExclusion.JacquetDetectsSubquotients F ζ hζ q
      (IMinus S.borel P) := by
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ q m hm).1
  let hs := principalSeries_smooth S.borel P .minus 0
  let ha := rawAdmissible F ζ hζ q S P
  let hb := KPLocalPrincipalSeriesCuspidalExclusion.actual_cover_compact_open_basis F ζ hζ q m hm
  intro A B hA hB hBA hJ
  by_contra hne
  have hJ' : Subsingleton (KPCyclicQuotient.ordinaryJacquet
      (KPCyclicQuotient.subquotientRepresentation (IMinus S.borel P) A B hA hB)
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)) := by
    simpa only [KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial] using hJ
  obtain ⟨u, hu, M, hM, hQs, hQa, hCs, hCa, hCj, hnS, hiS, hsS, haS, hjS,
      hqS, hsD, hp, hsurj⟩ := KPCyclicQuotient.jacquet_zero_subquotient_cyclic_quotient
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
    (KPLocalSmoothRepresentation.continuousUpperRoot F ζ hζ q m hm).continuous
    (IMinus S.borel P) hs ha A B hA hB hBA (Ne.symm hne) hJ'
  let Q := KPCyclicQuotient.subquotientRepresentation (IMinus S.borel P) A B hA hB
  let C := KPCyclicQuotient.cyclicSubmodule Q u
  let σ := (KPCyclicQuotient.cyclicRepresentation Q u).quotient M hM
  let δ := KPCyclicQuotient.preimageRepresentation (IMinus S.borel P) A B hA hB C
    (KPCyclicQuotient.cyclicSubmodule_stable Q u)
  let qmap := (KPCyclicQuotient.quotientMap (KPCyclicQuotient.cyclicRepresentation Q u) M hM).comp
    (KPCyclicQuotient.preimageMap (IMinus S.borel P) A B hA hB C (KPCyclicQuotient.cyclicSubmodule_stable Q u))
  letI := hnS
  letI := hiS
  have hj : Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q σ) := by
    simpa only [KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial] using hjS
  have hc : CuspidalProjectiveRetract.CompactSmoothCoefficients σ := by
    intro L hL v
    apply (KPRankOneJacquetZeroCompactCoefficients.coefficient_compact_support
      F ζ hζ q σ m hm hsS _ L hL v).2
    have hn : KPRankOneJacquetZeroCompactCoefficients.upperRoot F ζ hζ q =
        KPLocalSmoothRepresentation.upperRoot F ζ hζ q := by ext t; rfl
    simpa only [KPRankOneJacquetZeroCompactCoefficients.UpperJacquet, hn,
      KPLocalSmoothRepresentation.OrdinaryCoinvariants] using hj
  obtain ⟨s, hsplit⟩ := CuspidalProjectiveRetract.lift_equivariant_surjection
    hb σ hsS haS hc (X := KPCyclicQuotient.preimage A B C) (Y := C ⧸ M)
      δ σ hsD hsS qmap hsurj (Representation.IntertwiningMap.id σ)
  let j : δ.IntertwiningMap (IMinus S.borel P) :=
    { toLinearMap := A.subtype.comp (KPCyclicQuotient.preimage A B C).subtype
      isIntertwining' := fun g => by ext x; rfl }
  letI := hj
  have hz := rawMap_zero F ζ hζ q S P σ (j.comp s)
  have hs0 : ∀ x, s x = 0 := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun f : σ.IntertwiningMap (IMinus S.borel P) => f x) hz
  have hzero : ∀ x : C ⧸ M, x = 0 := by
    intro x
    have hx := congrArg (fun f : σ.IntertwiningMap σ => f x) hsplit
    change qmap (s x) = x at hx
    exact hx.symm.trans ((congrArg qmap (hs0 x)).trans qmap.map_zero)
  obtain ⟨x, hx⟩ := exists_ne (0 : C ⧸ M)
  exact hx (hzero x)

section Generic
variable {K G H D V W : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : LocalHeisenbergData H D} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
private theorem oneTwist {K U : Type*} [Field K] [AddCommGroup U] [Module ℂ U]
    (υ : Representation ℂ (Multiplicative K) U) : KPCoinvariants.twistedRepresentation υ 1 = υ := by
  ext g v
  simp [KPCoinvariants.twistedRepresentation]
private theorem rootSmooth {K G V : Type*} [Field K] [TopologicalSpace K]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hs : SmoothRepresentation ρ)
    (n : Multiplicative K →* G) (hn : Continuous n) : KPCoinvariants.IsSmooth (ρ.comp n) := by
  intro v
  have hl : IsLocallyConstant (fun g : G => ρ g v) := by
    obtain ⟨J, hJ⟩ := hs v
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro g
    refine ⟨{h : G | g⁻¹ * h ∈ J}, J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · simpa using J.one_mem
    · intro h hh
      have he := hJ (g⁻¹ * h) hh
      have := congrArg (ρ g) he
      simpa [← Module.End.mul_apply, ← map_mul] using this
  exact (hl.isOpen_fiber v).preimage (hn.comp continuous_ofAdd)

private theorem raw_jacquet_inclusion_injective (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ) (N : Subrepresentation ρ) :
    Function.Injective (jacquetMap A (subrepresentationInclusion N)) := by
  let τ := N.toRepresentation
  let σ := ρ.quotient N.toSubmodule (fun g => N.apply_mem_toSubmodule g)
  let n := KPLocalJacquetImage.root A
  have hn : Continuous n := continuous_subtype_val.comp A.upperRoot_continuous
  let i : Representation.IntertwiningMap (τ.comp n) (ρ.comp n) :=
    { toLinearMap := N.toSubmodule.subtype, isIntertwining' _ := rfl }
  let p : Representation.IntertwiningMap (ρ.comp n) (σ.comp n) :=
    { toLinearMap := N.toSubmodule.mkQ, isIntertwining' _ := rfl }
  change Function.Injective (Representation.Coinvariants.map (τ.comp n) (ρ.comp n) i)
  apply KPCoinvariants.TransversalAverages.coinvariants_map_injective_of_annihilating_averages
    (τ.comp n) (ρ.comp n) i Subtype.val_injective
  intro v hv
  have hv' : v ∈ Representation.Coinvariants.ker (KPCoinvariants.twistedRepresentation (ρ.comp n) 1) := by
    simpa only [oneTwist] using hv
  obtain ⟨J, L, R, hJo, hJc, hLo, hLc, hJL, hR, hRne, hψJ, hfix, hkill⟩ :=
    KPCoinvariants.killsRelation (ρ.comp n) (rootSmooth ρ hρ n hn) 1
      (by fun_prop) (IsLocallyConstant.of_constant _ (by intros; rfl)) v hv'
  refine ⟨R, hRne, ?_⟩
  simpa only [KPCoinvariants.psiAverage, MonoidHom.one_apply, Units.val_one, inv_one, one_smul] using hkill

private theorem jacquet_range_eq_map (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) (N : Subrepresentation ρ) :
    (jacquetMap A (subrepresentationInclusion N)).range.toSubmodule =
      N.toSubmodule.map (Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root A))) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
    exact ⟨v.val, v.property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Representation.Coinvariants.mk _ ⟨v, hv⟩, rfl⟩

private theorem image_mono (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) : Monotone (jacquetSubmoduleImage A ρ) := by
  intro N M hNM
  change (jacquetMap A (subrepresentationInclusion
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N))).range.asSubmodule ≤ _
  intro x hx
  change x ∈ (jacquetMap A (subrepresentationInclusion
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm M))).range.toSubmodule
  change x ∈ (jacquetMap A (subrepresentationInclusion
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N))).range.toSubmodule at hx
  rw [jacquet_range_eq_map] at hx ⊢
  apply Submodule.map_mono _ hx
  exact hNM
end Generic

theorem independent_minus_jacquet_strictMono (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
    exact StrictMono (jacquetSubmoduleImage S.borel (IMinus S.borel P)) := by
  letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
  let ρ := IMinus S.borel P
  intro M N hMN
  apply lt_of_le_of_ne (image_mono S.borel ρ hMN.le)
  intro heq
  have comparable : ∀ (B A : Subrepresentation ρ), B ≤ A →
      (jacquetMap S.borel (subrepresentationInclusion B)).range.toSubmodule =
        (jacquetMap S.borel (subrepresentationInclusion A)).range.toSubmodule → B = A := by
    intro B A hBA him
    have hi := raw_jacquet_inclusion_injective S.borel ρ (principalSeries_smooth S.borel P .minus 0) A
    let hA : ∀ g, A.toSubmodule ≤ A.toSubmodule.comap (ρ g) := fun g => A.apply_mem_toSubmodule g
    let hB : ∀ g, B.toSubmodule ≤ B.toSubmodule.comap (ρ g) := fun g => B.apply_mem_toSubmodule g
    let Q := KPCyclicQuotient.subquotientRepresentation ρ A.toSubmodule B.toSubmodule hA hB
    let p : A.toRepresentation.IntertwiningMap Q :=
      { toLinearMap := (KPCyclicQuotient.inside A.toSubmodule B.toSubmodule).mkQ
        isIntertwining' _ := rfl }
    have hz : ∀ v : A.toSubmodule, Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel)) (p v) = 0 := by
      intro v
      have hv : Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root S.borel)) v.val ∈
          (jacquetMap S.borel (subrepresentationInclusion A)).range.toSubmodule :=
        ⟨Representation.Coinvariants.mk _ v, rfl⟩
      have hvB : Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root S.borel)) v.val ∈
          (jacquetMap S.borel (subrepresentationInclusion B)).range.toSubmodule := him.symm ▸ hv
      rw [jacquet_range_eq_map] at hvB
      obtain ⟨bval, hbmem, hbq⟩ := hvB
      let b : B.toSubmodule := ⟨bval, hbmem⟩
      let ba : A.toSubmodule := ⟨b.val, hBA b.property⟩
      have he : Representation.Coinvariants.mk (A.toRepresentation.comp (KPLocalJacquetImage.root S.borel)) ba =
          Representation.Coinvariants.mk (A.toRepresentation.comp (KPLocalJacquetImage.root S.borel)) v := by
        apply hi
        exact hbq
      have hp := congrArg (jacquetLinearMap S.borel p) he
      change Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel)) (p ba) =
        Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel)) (p v) at hp
      have hb : p ba = 0 := by
        exact (Submodule.Quotient.mk_eq_zero (KPCyclicQuotient.inside A.toSubmodule B.toSubmodule)).mpr b.property
      exact hp.symm.trans ((congrArg (Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel))) hb).trans (map_zero _))
    have hzero : Subsingleton (Jacquet S.borel Q) := by
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨v, hv⟩ := Representation.Coinvariants.mk_surjective (Q.comp (KPLocalJacquetImage.root S.borel)) x
      obtain ⟨a, ha⟩ := (KPCyclicQuotient.inside A.toSubmodule B.toSubmodule).mkQ_surjective v
      have he := congrArg (Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel))) ha
      exact hv.symm.trans (he.symm.trans (hz a))
    have hj : Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q Q) := by
      simpa only [KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial,
        Jacquet, rawRoot_eq F ζ hζ q S P] using hzero
    apply Subrepresentation.toSubmodule_injective
    exact (rawDetection F ζ hζ q S P A.toSubmodule B.toSubmodule hA hB hBA hj).symm
  let B := Subrepresentation.subrepresentationSubmoduleOrderIso.symm M
  let A := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N
  have hBA : B ≤ A := Subrepresentation.subrepresentationSubmoduleOrderIso.symm.monotone hMN.le
  have him : (jacquetMap S.borel (subrepresentationInclusion B)).range.toSubmodule =
      (jacquetMap S.borel (subrepresentationInclusion A)).range.toSubmodule := by
    apply Submodule.ext
    intro x
    have hx := congrArg (fun U : Submodule (MonoidAlgebra ℂ (actualTorus F ζ hζ q))
      (jacquetRepresentation S.borel ρ).asModule => x ∈ U) heq
    exact Iff.of_eq hx
  have hAB := comparable B A hBA him
  apply hMN.ne
  exact Subrepresentation.subrepresentationSubmoduleOrderIso.symm.injective hAB

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.MinusLengthSteps

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.FiniteBallFourierProjectors
section







noncomputable section

set_option maxHeartbeats 2000000

namespace DedekindZetaZeroFree.KPKirillovFiniteBallProjectors

open scoped NumberField Classical
open NumberField IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (𝓞 F))

def rootRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ w) V) :
    Representation ℂ (Multiplicative (w.adicCompletion F)) V :=
  ρ.comp (KPLocalSmoothRepresentation.upperRoot F ζ hζ w)

abbrev IsSmooth {V : Type*} [AddCommGroup V] [Module ℂ V] (m : ℕ)
    (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ w) V) :=
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ w m
  SmoothRepresentation ρ

def FixedByBall {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ w) V)
    (l : ℤ) (v : V) : Prop :=
  ∀ x ∈ finiteCompletionBall F w l,
    rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v = v

abbrev DualQuotient (u l : ℤ) :=
  KPRootAverage.LevelQuotient
    (localFiniteAnnihilator F w (finiteCompletionBall F w l))
    (localFiniteAnnihilator F w (finiteCompletionBall F w u))

 theorem phase_eq_of_mk_eq (u l : ℤ) (t : w.adicCompletion F)
    (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l))
    {a b : finiteCompletionBall F w u}
    (h : (QuotientAddGroup.mk a : finiteCompletionBallQuotient F w u l) =
      QuotientAddGroup.mk b) :
    localFiniteCharacter F w (t * (a : w.adicCompletion F)) =
      localFiniteCharacter F w (t * (b : w.adicCompletion F)) := by
  have hab' : a - b ∈ finiteCompletionBallSubgroup F w u l :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  have hab : (a : w.adicCompletion F) - (b : w.adicCompletion F) ∈
      finiteCompletionBall F w l := hab'
  have hp := ht _ hab
  rw [mul_comm, mul_sub, AddChar.map_sub_eq_div, div_eq_one] at hp
  exact hp

def quotientCharacter (u l : ℤ) (t : w.adicCompletion F)
    (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l)) :
    AddChar (finiteCompletionBallQuotient F w u l) Circle where
  toFun q := localFiniteCharacter F w
    (t * ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F))
  map_zero_eq_one' := by
    have h : (QuotientAddGroup.mk (Quotient.out (0 : finiteCompletionBallQuotient F w u l)) :
        finiteCompletionBallQuotient F w u l) = QuotientAddGroup.mk 0 := by
      simpa using (Quotient.out_eq (0 : finiteCompletionBallQuotient F w u l))
    simpa using phase_eq_of_mk_eq F w u l t ht h
  map_add_eq_mul' := by
    intro a b
    have h : (QuotientAddGroup.mk (Quotient.out (a + b)) :
        finiteCompletionBallQuotient F w u l) =
        QuotientAddGroup.mk (Quotient.out a + Quotient.out b) := by
      change (QuotientAddGroup.mk' (finiteCompletionBallSubgroup F w u l)) _ =
        (QuotientAddGroup.mk' (finiteCompletionBallSubgroup F w u l)) _
      rw [map_add]
      simp only [QuotientAddGroup.mk'_apply, Quotient.out_eq]
    simpa only [AddSubgroup.coe_add, mul_add, AddChar.map_add_eq_mul] using
      phase_eq_of_mk_eq F w u l t ht h

theorem quotientCharacter_mk (u l : ℤ) (t : w.adicCompletion F)
    (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l))
    (x : finiteCompletionBall F w u) :
    quotientCharacter F w u l t ht (QuotientAddGroup.mk x) =
      localFiniteCharacter F w (t * (x : w.adicCompletion F)) := by
  exact phase_eq_of_mk_eq F w u l t ht (Quotient.out_eq _)

theorem quotientCharacter_eq_iff (u l : ℤ) (hul : u ≤ l)
    (t s : w.adicCompletion F)
    (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l))
    (hs : s ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l)) :
    quotientCharacter F w u l t ht = quotientCharacter F w u l s hs ↔
      t - s ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u) := by
  constructor
  · intro h x hx
    have he := DFunLike.congr_fun h (QuotientAddGroup.mk ⟨x, hx⟩)
    simp only [quotientCharacter_mk] at he
    rw [mul_sub, AddChar.map_sub_eq_div, mul_comm x t, mul_comm x s, he]
    exact div_eq_one.mpr rfl
  · intro h
    apply AddChar.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [quotientCharacter_mk, quotientCharacter_mk]
    have he := h _ x.property
    rw [mul_sub, AddChar.map_sub_eq_div, div_eq_one] at he
    simpa only [mul_comm] using he

def dualCharacter (u l : ℤ) (q : DualQuotient F w u l) :
    AddChar (finiteCompletionBallQuotient F w u l) Circle :=
  quotientCharacter F w u l
    ((Quotient.out q : localFiniteAnnihilator F w (finiteCompletionBall F w l)) :
      w.adicCompletion F) (Quotient.out q).property

private theorem finiteBallDual_injective (u l : ℤ) (hul : u ≤ l) : Function.Injective (dualCharacter F w u l) := by
  intro a b h
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact (quotientCharacter_eq_iff F w u l hul _ _ (Quotient.out a).property
    (Quotient.out b).property).mp h
private theorem finiteBallDual_character_card (u l : ℤ) (hul : u ≤ l) :
    Nat.card (AddChar (finiteCompletionBallQuotient F w u l) Circle) =
    Nat.card (finiteCompletionBallQuotient F w u l) := by
  letI := finite_finiteCompletionBallQuotient F w u l hul
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  rw [Nat.card_congr AddChar.circleEquivComplex.toEquiv, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, AddChar.card_eq]
private theorem finiteBallDual_card_le (u l : ℤ) (hul : u ≤ l) :
    Nat.card (DualQuotient F w u l) ≤ Nat.card (finiteCompletionBallQuotient F w u l) := by
  letI := finite_finiteCompletionBallQuotient F w u l hul
  letI : Finite (AddChar (finiteCompletionBallQuotient F w u l) Circle) :=
    Finite.of_equiv (AddChar (finiteCompletionBallQuotient F w u l) ℂ)
      AddChar.circleEquivComplex.symm.toEquiv
  exact (Nat.card_le_card_of_injective (dualCharacter F w u l) (finiteBallDual_injective F w u l hul)).trans_eq
    (finiteBallDual_character_card F w u l hul)
private theorem finiteBallDual_card_eq (u l : ℤ) (hul : u ≤ l) :
    Nat.card (DualQuotient F w u l) = Nat.card (finiteCompletionBallQuotient F w u l) := by
  apply le_antisymm (finiteBallDual_card_le F w u l hul)
  have h := finiteBallDual_card_le F w (-l - (localDifferentExponent F w : ℤ))
    (-u - (localDifferentExponent F w : ℤ)) (by omega)
  simp only [DualQuotient, localFiniteAnnihilator_finiteCompletionBall] at h ⊢
  have h1 : -(-u - (localDifferentExponent F w : ℤ)) - (localDifferentExponent F w : ℤ) = u := by omega
  have h2 : -(-l - (localDifferentExponent F w : ℤ)) - (localDifferentExponent F w : ℤ) = l := by omega
  rw [h1, h2] at h
  exact h

theorem dualCharacter_bijective (u l : ℤ) (hul : u ≤ l) :
    Function.Bijective (dualCharacter F w u l) := by
  letI := finite_finiteCompletionBallQuotient F w u l hul
  letI : Finite (AddChar (finiteCompletionBallQuotient F w u l) Circle) :=
    Finite.of_equiv (AddChar (finiteCompletionBallQuotient F w u l) ℂ)
      AddChar.circleEquivComplex.symm.toEquiv
  letI : Finite (DualQuotient F w u l) :=
    Finite.of_injective (dualCharacter F w u l) (finiteBallDual_injective F w u l hul)
  letI := Fintype.ofFinite (DualQuotient F w u l)
  letI := Fintype.ofFinite (AddChar (finiteCompletionBallQuotient F w u l) Circle)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨finiteBallDual_injective F w u l hul, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    finiteBallDual_character_card F w u l hul, finiteBallDual_card_eq F w u l hul]

theorem finite_dualQuotient (u l : ℤ) (hul : u ≤ l) :
    Finite (DualQuotient F w u l) := by
  refine KPRootAverage.finite_levelQuotient _ _ ?_ ?_ ?_
  · rw [localFiniteAnnihilator_finiteCompletionBall F w u,
      localFiniteAnnihilator_finiteCompletionBall F w l, finiteCompletionBall_le_iff]
    omega
  · rw [localFiniteAnnihilator_finiteCompletionBall F w l]
    exact isCompact_finiteCompletionBall F w _
  · rw [localFiniteAnnihilator_finiteCompletionBall F w u]
    exact isOpen_finiteCompletionBall F w _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ w) V)

def levelAverageWithRepresentatives (u l : ℤ) (hul : u ≤ l)
    (t : w.adicCompletion F)
    (r : finiteCompletionBallQuotient F w u l → finiteCompletionBall F w u) :
    V →ₗ[ℂ] V := by
  letI := finite_finiteCompletionBallQuotient F w u l hul
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  exact (Nat.card (finiteCompletionBallQuotient F w u l) : ℂ)⁻¹ •
    ∑ q : finiteCompletionBallQuotient F w u l,
      (localFiniteCharacter F w (-t * (r q : w.adicCompletion F)) : ℂ) •
        rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd (r q : w.adicCompletion F))

def levelAverage (u l : ℤ) (hul : u ≤ l) (t : w.adicCompletion F) :
    V →ₗ[ℂ] V :=
  levelAverageWithRepresentatives F ζ hζ w ρ u l hul t Quotient.out

 def phaseUnit (t : w.adicCompletion F) : Multiplicative (w.adicCompletion F) →* ℂˣ where
  toFun x := Units.mk0 (localFiniteCharacter F w (t * Multiplicative.toAdd x) : ℂ) (Circle.coe_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' x y := by apply Units.ext; simp [mul_add, AddChar.map_add_eq_mul]
private theorem fixed_iff (l : ℤ) (v : V) :
    FixedByBall F ζ hζ w ρ l v ↔ v ∈ fixedSubmodule (rootRepresentation F ζ hζ w ρ)
      (finiteCompletionBall F w l).toSubgroup := by
  constructor
  · intro h x; exact h _ x.property
  · intro h x hx; exact h ⟨Multiplicative.ofAdd x, hx⟩
private theorem bridge (u l : ℤ) (hul : u ≤ l) (t : w.adicCompletion F)
    (v : V) (hv : FixedByBall F ζ hζ w ρ l v) :
    levelAverage F ζ hζ w ρ u l hul t v =
    (KPRootAverage.characterAverage (rootRepresentation F ζ hζ w ρ) (phaseUnit F w t)
      (finiteCompletionBall F w u) (finiteCompletionBall F w l)
      ((finiteCompletionBall_le_iff F w u l).mpr hul)
      (isCompact_finiteCompletionBall F w u) (isOpen_finiteCompletionBall F w l)
      ⟨v, (fixed_iff F ζ hζ w ρ l v).mp hv⟩ : V) := by
  letI := finite_finiteCompletionBallQuotient F w u l hul
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply, KPRootAverage.characterAverage, KPRootAverage.averageWithRepresentatives,
    Submodule.coe_smul, Submodule.coe_sum]
  rw [Nat.card_eq_fintype_card]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  simp [phaseUnit, KPRootAverage.representative, KPRootAverage.fixedRepresentation,
    Representation.subrepresentation_apply, LinearMap.restrict_apply,
    neg_mul, AddChar.map_neg_eq_inv]
  rfl
private theorem psi_trivial (l : ℤ) (t : w.adicCompletion F)
    (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l)) :
    ∀ x ∈ finiteCompletionBall F w l, phaseUnit F w t (Multiplicative.ofAdd x) = 1 := by
  intro x hx
  apply Units.ext
  simpa [phaseUnit, mul_comm] using congrArg (fun z : Circle => (z : ℂ)) (ht x hx)

theorem levelAverage_independent_level
    (u l k : ℤ) (hul : u ≤ l) (huk : u ≤ k) (t : w.adicCompletion F)
    (htl : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l))
    (htk : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w k))
    (v : V) (hvl : FixedByBall F ζ hζ w ρ l v)
    (hvk : FixedByBall F ζ hζ w ρ k v) :
    levelAverage F ζ hζ w ρ u l hul t v =
      levelAverage F ζ hζ w ρ u k huk t v := by
  rw [bridge F ζ hζ w ρ u l hul t v hvl, bridge F ζ hζ w ρ u k huk t v hvk]
  rcases le_total l k with hlk | hkl
  · exact KPRootAverage.characterAverage_refinement _ _ _ _ _
      ((finiteCompletionBall_le_iff F w u l).mpr hul)
      ((finiteCompletionBall_le_iff F w u k).mpr huk)
      ((finiteCompletionBall_le_iff F w l k).mpr hlk)
      (isCompact_finiteCompletionBall F w u) (isOpen_finiteCompletionBall F w l)
      (isOpen_finiteCompletionBall F w k) (psi_trivial F w l t htl) v
      ((fixed_iff F ζ hζ w ρ l v).mp hvl) ((fixed_iff F ζ hζ w ρ k v).mp hvk)
  · exact (KPRootAverage.characterAverage_refinement _ _ _ _ _
      ((finiteCompletionBall_le_iff F w u k).mpr huk)
      ((finiteCompletionBall_le_iff F w u l).mpr hul)
      ((finiteCompletionBall_le_iff F w k l).mpr hkl)
      (isCompact_finiteCompletionBall F w u) (isOpen_finiteCompletionBall F w k)
      (isOpen_finiteCompletionBall F w l) (psi_trivial F w k t htk) v
      ((fixed_iff F ζ hζ w ρ k v).mp hvk) ((fixed_iff F ζ hζ w ρ l v).mp hvl)).symm

theorem exists_averagingDepth (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ) (u : ℤ) (t : w.adicCompletion F) (v : V) :
    ∃ l : ℤ, u ≤ l ∧ FixedByBall F ζ hζ w ρ l v ∧
      t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l) := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ w m
  obtain ⟨J, hJ⟩ := hρ v
  let r := KPLocalSmoothRepresentation.continuousUpperRoot F ζ hζ w m hm
  have hopen : IsOpen {x : w.adicCompletion F | r (Multiplicative.ofAdd x) ∈ J} :=
    J.isOpen.preimage (r.continuous.comp continuous_ofAdd)
  have hzero : (0 : w.adicCompletion F) ∈
      {x | r (Multiplicative.ofAdd x) ∈ J} := by simp
  obtain ⟨k, _, hk⟩ := (finiteCompletionBall_hasBasis_nhds F w 0).mem_iff.mp
    (hopen.mem_nhds hzero)
  have hphase : IsLocallyConstant (fun x : w.adicCompletion F =>
      localFiniteCharacter F w (t * x)) :=
    (isLocallyConstant_localFiniteCharacter F w).comp_continuous (by fun_prop)
  obtain ⟨a, _, ha⟩ := (finiteCompletionBall_hasBasis_nhds F w 0).mem_iff.mp
    ((hphase.isOpen_fiber 1).mem_nhds (by simp))
  refine ⟨max u (max k a), le_max_left _ _, ?_, ?_⟩
  · intro x hx
    apply hJ
    apply hk
    simp only [sub_zero, Set.mem_setOf_eq]
    exact (finiteCompletionBall_le_iff F w _ _).mpr
      (le_trans (le_max_left k a) (le_max_right u _)) hx
  · intro x hx
    rw [mul_comm]
    apply ha
    simp only [sub_zero, Set.mem_setOf_eq]
    exact (finiteCompletionBall_le_iff F w _ _).mpr
      (le_trans (le_max_right k a) (le_max_right u _)) hx

def averagingDepth (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ) (u : ℤ) (t : w.adicCompletion F) (v : V) : ℤ :=
  Classical.choose (exists_averagingDepth F ζ hζ w ρ m hm hρ u t v)

theorem averagingDepth_spec (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ) (u : ℤ) (t : w.adicCompletion F) (v : V) :
    let l := averagingDepth F ζ hζ w ρ m hm hρ u t v
    u ≤ l ∧ FixedByBall F ζ hζ w ρ l v ∧
      t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l) :=
  Classical.choose_spec (exists_averagingDepth F ζ hζ w ρ m hm hρ u t v)

def projectorValue (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ) (u : ℤ) (t : w.adicCompletion F) (v : V) : V :=
  levelAverage F ζ hζ w ρ u (averagingDepth F ζ hζ w ρ m hm hρ u t v)
    (averagingDepth_spec F ζ hζ w ρ m hm hρ u t v).1 t v

theorem projectorValue_eq_levelAverage (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ) (u l : ℤ) (hul : u ≤ l)
    (t : w.adicCompletion F)
    (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l))
    (v : V) (hv : FixedByBall F ζ hζ w ρ l v) :
    projectorValue F ζ hζ w ρ m hm hρ u t v =
      levelAverage F ζ hζ w ρ u l hul t v := by
  exact levelAverage_independent_level F ζ hζ w ρ u
    (averagingDepth F ζ hζ w ρ m hm hρ u t v) l
    (averagingDepth_spec F ζ hζ w ρ m hm hρ u t v).1 hul t
    (averagingDepth_spec F ζ hζ w ρ m hm hρ u t v).2.2 ht v
    (averagingDepth_spec F ζ hζ w ρ m hm hρ u t v).2.1 hv

 theorem fixedByBall_mono (l k : ℤ) (h : k ≤ l) (v : V)
    (hv : FixedByBall F ζ hζ w ρ k v) : FixedByBall F ζ hζ w ρ l v := by
  intro x hx
  exact hv x ((finiteCompletionBall_le_iff F w k l).mpr h hx)

 theorem mem_annihilator_mono (l k : ℤ) (h : k ≤ l) (t : w.adicCompletion F)
    (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w k)) :
    t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l) := by
  rw [localFiniteAnnihilator_finiteCompletionBall F w k,
    localFiniteAnnihilator_finiteCompletionBall F w l, mem_finiteCompletionBall] at *
  exact ht.trans (WithZero.exp_le_exp.mpr (by omega))

def projector (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ) (u : ℤ) (t : w.adicCompletion F) : V →ₗ[ℂ] V where
  toFun := projectorValue F ζ hζ w ρ m hm hρ u t
  map_add' v1 v2 := by
    set L := max (averagingDepth F ζ hζ w ρ m hm hρ u t v1)
      (max (averagingDepth F ζ hζ w ρ m hm hρ u t v2)
        (averagingDepth F ζ hζ w ρ m hm hρ u t (v1 + v2)))
    have h1 := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v1
    have h2 := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v2
    have h12 := averagingDepth_spec F ζ hζ w ρ m hm hρ u t (v1 + v2)
    have hL1 : averagingDepth F ζ hζ w ρ m hm hρ u t v1 ≤ L := le_max_left _ _
    have hL2 : averagingDepth F ζ hζ w ρ m hm hρ u t v2 ≤ L :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hL12 : averagingDepth F ζ hζ w ρ m hm hρ u t (v1 + v2) ≤ L :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hulL : u ≤ L := le_trans h1.1 hL1
    rw [projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u L hulL t
          (mem_annihilator_mono F w L
            (averagingDepth F ζ hζ w ρ m hm hρ u t (v1 + v2)) hL12 t h12.2.2)
          (v1 + v2) (fixedByBall_mono F ζ hζ w ρ L
            (averagingDepth F ζ hζ w ρ m hm hρ u t (v1 + v2)) hL12 (v1 + v2) h12.2.1),
        projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u L hulL t
          (mem_annihilator_mono F w L
            (averagingDepth F ζ hζ w ρ m hm hρ u t v1) hL1 t h1.2.2)
          v1 (fixedByBall_mono F ζ hζ w ρ L
            (averagingDepth F ζ hζ w ρ m hm hρ u t v1) hL1 v1 h1.2.1),
        projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u L hulL t
          (mem_annihilator_mono F w L
            (averagingDepth F ζ hζ w ρ m hm hρ u t v2) hL2 t h2.2.2)
          v2 (fixedByBall_mono F ζ hζ w ρ L
            (averagingDepth F ζ hζ w ρ m hm hρ u t v2) hL2 v2 h2.2.1)]
    exact map_add (levelAverage F ζ hζ w ρ u L hulL t) v1 v2
  map_smul' c v := by
    set L := max (averagingDepth F ζ hζ w ρ m hm hρ u t (c • v))
      (averagingDepth F ζ hζ w ρ m hm hρ u t v)
    have h1 := averagingDepth_spec F ζ hζ w ρ m hm hρ u t (c • v)
    have h2 := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v
    have hL1 : averagingDepth F ζ hζ w ρ m hm hρ u t (c • v) ≤ L := le_max_left _ _
    have hL2 : averagingDepth F ζ hζ w ρ m hm hρ u t v ≤ L := le_max_right _ _
    have hulL : u ≤ L := le_trans h1.1 hL1
    rw [projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u L hulL t
          (mem_annihilator_mono F w L
            (averagingDepth F ζ hζ w ρ m hm hρ u t (c • v)) hL1 t h1.2.2)
          (c • v) (fixedByBall_mono F ζ hζ w ρ L
            (averagingDepth F ζ hζ w ρ m hm hρ u t (c • v)) hL1 (c • v) h1.2.1),
        projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u L hulL t
          (mem_annihilator_mono F w L
            (averagingDepth F ζ hζ w ρ m hm hρ u t v) hL2 t h2.2.2)
          v (fixedByBall_mono F ζ hζ w ρ L
            (averagingDepth F ζ hζ w ρ m hm hρ u t v) hL2 v h2.2.1)]
    simpa using map_smul (levelAverage F ζ hζ w ρ u L hulL t) c v

@[simp] theorem projector_apply (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ) (u : ℤ) (t : w.adicCompletion F) (v : V) :
    projector F ζ hζ w ρ m hm hρ u t v =
      projectorValue F ζ hζ w ρ m hm hρ u t v := rfl

variable (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (hρ : IsSmooth F ζ hζ w m ρ)

theorem projector_eigen (u : ℤ) (t x : w.adicCompletion F)
    (hx : x ∈ finiteCompletionBall F w u) (v : V) :
    rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x)
        (projector F ζ hζ w ρ m hm hρ u t v) =
      (localFiniteCharacter F w (t * x) : ℂ) •
        projector F ζ hζ w ρ m hm hρ u t v := by
  let l := averagingDepth F ζ hζ w ρ m hm hρ u t v
  have h := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v
  rw [projector_apply, projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u l h.1 t h.2.2 v h.2.1,
    bridge F ζ hζ w ρ u l h.1 t v h.2.1]
  have hr := KPRootAverage.characterAverage_range (rootRepresentation F ζ hζ w ρ)
    (phaseUnit F w t) (finiteCompletionBall F w u) (finiteCompletionBall F w l)
    ((finiteCompletionBall_le_iff F w u l).mpr h.1)
    (isCompact_finiteCompletionBall F w u) (isOpen_finiteCompletionBall F w l)
    (psi_trivial F w l t h.2.2)
  have he : (KPRootAverage.characterAverage (rootRepresentation F ζ hζ w ρ)
      (phaseUnit F w t) (finiteCompletionBall F w u) (finiteCompletionBall F w l)
      ((finiteCompletionBall_le_iff F w u l).mpr h.1)
      (isCompact_finiteCompletionBall F w u) (isOpen_finiteCompletionBall F w l)
      ⟨v, (fixed_iff F ζ hζ w ρ l v).mp h.2.1⟩ : V) ∈
      KPRootAverage.eigenspace (rootRepresentation F ζ hζ w ρ) (phaseUnit F w t)
        (finiteCompletionBall F w u) := by
    rw [← hr]
    exact ⟨⟨v, (fixed_iff F ζ hζ w ρ l v).mp h.2.1⟩, rfl⟩
  exact he x hx

theorem projector_eq_self (u : ℤ) (t : w.adicCompletion F) (v : V)
    (hv : ∀ x ∈ finiteCompletionBall F w u,
      rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v =
        (localFiniteCharacter F w (t * x) : ℂ) • v) :
    projector F ζ hζ w ρ m hm hρ u t v = v := by
  let l := averagingDepth F ζ hζ w ρ m hm hρ u t v
  have h := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v
  rw [projector_apply, projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u l h.1 t h.2.2 v h.2.1]
  letI := finite_finiteCompletionBallQuotient F w u l h.1
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  have ht : ∀ q : finiteCompletionBallQuotient F w u l,
      (localFiniteCharacter F w (-t * ((Quotient.out q : finiteCompletionBall F w u) :
        w.adicCompletion F)) : ℂ) •
      rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd
        ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F)) v = v := by
    intro q
    rw [hv _ (Quotient.out q).property, smul_smul, neg_mul, AddChar.map_neg_eq_inv]
    simp
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply, ht, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Nat.card_pos.ne'

private theorem commute (u : ℤ) (t x : w.adicCompletion F) (v : V) :
    projector F ζ hζ w ρ m hm hρ u t
      (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v) =
    rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x)
      (projector F ζ hζ w ρ m hm hρ u t v) := by
  let l := averagingDepth F ζ hζ w ρ m hm hρ u t v
  have h := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v
  have hc (y : w.adicCompletion F) :
      (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd y)).comp
        (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x)) =
      (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x)).comp
        (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd y)) := by
    change rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd y) *
      rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) =
      rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) *
      rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd y)
    rw [← (rootRepresentation F ζ hζ w ρ).map_mul,
      ← (rootRepresentation F ζ hζ w ρ).map_mul, mul_comm]
  have hf : FixedByBall F ζ hζ w ρ l
      (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v) := by
    intro y hy
    have he := LinearMap.congr_fun (hc y) v
    simpa [h.2.1 y hy] using he
  rw [projector_apply, projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u l h.1 t h.2.2 _ hf,
    projector_apply, projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u l h.1 t h.2.2 v h.2.1]
  letI := finite_finiteCompletionBallQuotient F w u l h.1
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun z : V => _ • z) (LinearMap.congr_fun (hc _) v)
private theorem kill (u : ℤ) (t s : w.adicCompletion F)
    (hst : s - t ∉ localFiniteAnnihilator F w (finiteCompletionBall F w u))
    (v : V) (hv : ∀ x ∈ finiteCompletionBall F w u,
      rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v =
        (localFiniteCharacter F w (s * x) : ℂ) • v) :
    projector F ζ hζ w ρ m hm hρ u t v = 0 := by
  have hex : ∃ x ∈ finiteCompletionBall F w u,
      localFiniteCharacter F w (s * x) ≠ localFiniteCharacter F w (t * x) := by
    by_contra! h
    apply hst
    intro x hx
    rw [mul_sub, AddChar.map_sub_eq_div, mul_comm x s, mul_comm x t, h x hx]
    exact div_eq_one.mpr rfl
  obtain ⟨x, hx, hne⟩ := hex
  have he := projector_eigen F ζ hζ w ρ m hm hρ u t x hx v
  rw [← commute F ζ hζ w ρ m hm hρ u t x v, hv x hx, map_smul] at he
  have hz : ((localFiniteCharacter F w (s * x) : ℂ) -
      (localFiniteCharacter F w (t * x) : ℂ)) •
      projector F ζ hζ w ρ m hm hρ u t v = 0 := by
    rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Circle.coe_injective.ne hne))

theorem projector_eq_of_sub_mem_annihilator (u : ℤ) (t s : w.adicCompletion F)
    (hts : t - s ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u)) :
    projector F ζ hζ w ρ m hm hρ u t =
      projector F ζ hζ w ρ m hm hρ u s := by
  ext v
  rw [projector_apply, projector_apply]
  let L := averagingDepth F ζ hζ w ρ m hm hρ u t v
  have h := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v
  have hs : s ∈ localFiniteAnnihilator F w (finiteCompletionBall F w L) := by
    rw [mem_localFiniteAnnihilator]
    intro y hy
    have hty := (mem_localFiniteAnnihilator F w (finiteCompletionBall F w L) t).mp
      h.2.2 y hy
    have hyu : y ∈ finiteCompletionBall F w u :=
      (finiteCompletionBall_le_iff F w u L).mpr h.1 hy
    have htsy := (mem_localFiniteAnnihilator F w (finiteCompletionBall F w u)
      (t - s)).mp hts y hyu
    rw [show y * s = y * t - y * (t - s) from by ring, AddChar.map_sub_eq_div,
      hty, htsy, div_one]
  rw [projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u L h.1 t h.2.2 v h.2.1,
      projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u L h.1 s hs v h.2.1]
  letI := finite_finiteCompletionBallQuotient F w u L h.1
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u L)
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine congrArg (fun Z : V => (Nat.card (finiteCompletionBallQuotient F w u L) : ℂ)⁻¹ • Z) ?_
  apply Finset.sum_congr rfl
  intro q _
  have hyu : ((Quotient.out q : finiteCompletionBall F w u) :
      w.adicCompletion F) ∈ finiteCompletionBall F w u := (Quotient.out q).property
  have hq := (mem_localFiniteAnnihilator F w (finiteCompletionBall F w u)
    (t - s)).mp hts _ hyu
  have hpsi : localFiniteCharacter F w (-t *
        ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F)) =
      localFiniteCharacter F w (-s *
        ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F)) := by
    rw [show -t * ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F) =
        -s * ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F) -
          (t - s) * ((Quotient.out q : finiteCompletionBall F w u) :
            w.adicCompletion F) from by ring,
      AddChar.map_sub_eq_div, mul_comm (t - s), hq, div_one]
  rw [hpsi]

theorem projector_orthogonal (u : ℤ) (t s : w.adicCompletion F)
    (hts : t - s ∉ localFiniteAnnihilator F w (finiteCompletionBall F w u)) :
    (projector F ζ hζ w ρ m hm hρ u t).comp
      (projector F ζ hζ w ρ m hm hρ u s) = 0 := by
  apply LinearMap.ext
  intro v
  change projector F ζ hζ w ρ m hm hρ u t (projector F ζ hζ w ρ m hm hρ u s v) = 0
  exact kill F ζ hζ w ρ m hm hρ u t s
    (by
      intro h
      apply hts
      simpa only [neg_sub] using (localFiniteAnnihilator F w (finiteCompletionBall F w u)).neg_mem h)
    _ (fun x hx => projector_eigen F ζ hζ w ρ m hm hρ u s x hx v)

private theorem phaseSum (u l : ℤ) (hul : u ≤ l) (x : finiteCompletionBallQuotient F w u l) :
    letI := finite_dualQuotient F w u l hul
    letI := Fintype.ofFinite (DualQuotient F w u l)
    ∑ q : DualQuotient F w u l,
      (localFiniteCharacter F w (-((Quotient.out q : localFiniteAnnihilator F w
        (finiteCompletionBall F w l)) : w.adicCompletion F) *
        ((Quotient.out x : finiteCompletionBall F w u) : w.adicCompletion F)) : ℂ) =
      if x = 0 then (Nat.card (finiteCompletionBallQuotient F w u l) : ℂ) else 0 := by
  letI := finite_dualQuotient F w u l hul
  letI := Fintype.ofFinite (DualQuotient F w u l)
  letI := finite_finiteCompletionBallQuotient F w u l hul
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  let e : DualQuotient F w u l ≃ AddChar (finiteCompletionBallQuotient F w u l) ℂ :=
    (Equiv.ofBijective (dualCharacter F w u l) (dualCharacter_bijective F w u l hul)).trans
      AddChar.circleEquivComplex.toEquiv
  have hterm (q : DualQuotient F w u l) :
      (localFiniteCharacter F w (-((Quotient.out q : localFiniteAnnihilator F w
        (finiteCompletionBall F w l)) : w.adicCompletion F) *
        ((Quotient.out x : finiteCompletionBall F w u) : w.adicCompletion F)) : ℂ) =
        e q (-x) := by
    change _ = (quotientCharacter F w u l _ (Quotient.out q).property (-x) : ℂ)
    rw [← Quotient.out_eq x, ← QuotientAddGroup.mk_neg, quotientCharacter_mk]
    simp [neg_mul, mul_neg]
  simp only [hterm]
  rw [e.sum_comp (fun c => c (-x)), AddChar.sum_apply_eq_ite]
  simp only [neg_eq_zero, Nat.card_eq_fintype_card]

theorem finite_fourier_decomposition (u l : ℤ) (hul : u ≤ l)
    (v : V) (hv : FixedByBall F ζ hζ w ρ l v) :
    letI := finite_dualQuotient F w u l hul
    letI := Fintype.ofFinite (DualQuotient F w u l)
    v = ∑ q : DualQuotient F w u l,
      projector F ζ hζ w ρ m hm hρ u
        ((Quotient.out q : localFiniteAnnihilator F w (finiteCompletionBall F w l)) :
          w.adicCompletion F) v := by
  letI := finite_dualQuotient F w u l hul
  letI := Fintype.ofFinite (DualQuotient F w u l)
  letI := finite_finiteCompletionBallQuotient F w u l hul
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  simp only [projector_apply]
  have hp (q : DualQuotient F w u l) := projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ
    u l hul ((Quotient.out q : localFiniteAnnihilator F w (finiteCompletionBall F w l)) :
      w.adicCompletion F) (Quotient.out q).property v hv
  simp only [hp]
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, phaseSum F w u l hul]
  simp_rw [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have hfix : rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd
      ((Quotient.out (0 : finiteCompletionBallQuotient F w u l) :
        finiteCompletionBall F w u) : w.adicCompletion F)) v = v := by
    apply hv
    have he : QuotientAddGroup.mk (Quotient.out (0 : finiteCompletionBallQuotient F w u l)) =
        (QuotientAddGroup.mk (0 : finiteCompletionBall F w u) :
          finiteCompletionBallQuotient F w u l) := by simp [Quotient.out_eq]
    have h := QuotientAddGroup.eq_iff_sub_mem.mp he
    have h' : Quotient.out (0 : finiteCompletionBallQuotient F w u l) - 0 ∈
        finiteCompletionBallSubgroup F w u l := h
    rw [sub_zero] at h'
    exact h'
  rw [hfix, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast Nat.card_pos.ne'

theorem projector_refinement_eq (u u' : ℤ) (huu' : u' ≤ u)
    (t s : w.adicCompletion F)
    (hst : s - t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u)) :
    (projector F ζ hζ w ρ m hm hρ u t).comp
        (projector F ζ hζ w ρ m hm hρ u' s) =
      projector F ζ hζ w ρ m hm hρ u' s := by
  apply LinearMap.ext
  intro v
  change projector F ζ hζ w ρ m hm hρ u t (projector F ζ hζ w ρ m hm hρ u' s v) = _
  apply projector_eq_self F ζ hζ w ρ m hm hρ u t
  intro x hx
  have he := projector_eigen F ζ hζ w ρ m hm hρ u' s x
    ((finiteCompletionBall_le_iff F w u' u).mpr huu' hx) v
  have hp := hst x hx
  rw [mul_sub, AddChar.map_sub_eq_div, div_eq_one] at hp
  have hp' : localFiniteCharacter F w (s * x) = localFiniteCharacter F w (t * x) := by
    simpa only [mul_comm] using hp
  rw [hp'] at he
  exact he

end DedekindZetaZeroFree.KPKirillovFiniteBallProjectors

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.ProjectorGermsAndFrequencySupport
section







noncomputable section

namespace DedekindZetaZeroFree.KPKirillovProjectorGerms

open scoped NumberField Classical
open NumberField IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (𝓞 F))

def frequencyCharacter (t : w.adicCompletion F) :
    Multiplicative (w.adicCompletion F) →* ℂˣ where
  toFun x := Circle.toUnits (localFiniteCharacter F w (t * Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by
    change Circle.toUnits (localFiniteCharacter F w
        (t * (Multiplicative.toAdd x + Multiplicative.toAdd y))) =
      Circle.toUnits (localFiniteCharacter F w (t * Multiplicative.toAdd x)) *
        Circle.toUnits (localFiniteCharacter F w (t * Multiplicative.toAdd y))
    rw [mul_add, AddChar.map_add_eq_mul, map_mul]

@[simp] theorem frequencyCharacter_apply (t x : w.adicCompletion F) :
    (frequencyCharacter F w t (Multiplicative.ofAdd x) : ℂ) =
      (localFiniteCharacter F w (t * x) : ℂ) := rfl

@[simp] theorem frequencyCharacter_zero : frequencyCharacter F w 0 = 1 := by
  ext x
  simp [frequencyCharacter]

end DedekindZetaZeroFree.KPKirillovProjectorGerms

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPKirillovProjectorGerms

open scoped NumberField Classical
open NumberField IsDedekindDomain
open KPKirillovFiniteBallProjectors

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (𝓞 F))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ w) V)

abbrev Fiber (t : w.adicCompletion F) :=
  KPLocalSmoothRepresentation.TwistedCoinvariants F ζ hζ w ρ
    (frequencyCharacter F w t)

def quotientMap (t : w.adicCompletion F) : V →ₗ[ℂ] Fiber F ζ hζ w ρ t :=
  rootCoinvariantsMk ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w)
    (frequencyCharacter F w t)

def ordinaryQuotientMap :
    V →ₗ[ℂ] KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ w ρ :=
  rootCoinvariantsMk ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w) 1

def ordinaryKernel : Submodule ℂ V :=
  LinearMap.ker (quotientMap F ζ hζ w ρ 0)

theorem ordinaryKernel_eq_ker_ordinaryQuotientMap :
    ordinaryKernel F ζ hζ w ρ =
      LinearMap.ker (ordinaryQuotientMap F ζ hζ w ρ) := by
  exact congrArg (fun ψ => LinearMap.ker (rootCoinvariantsMk ρ
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ w) ψ)) (frequencyCharacter_zero F w)

theorem ordinaryKernel_eq_span :
    ordinaryKernel F ζ hζ w ρ =
      Submodule.span ℂ (Set.range fun xv : w.adicCompletion F × V =>
        rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd xv.1) xv.2 - xv.2) := by
  rw [ordinaryKernel_eq_ker_ordinaryQuotientMap, ordinaryQuotientMap, rootCoinvariantsMk_ker]
  unfold rootRelationSpan
  congr 1
  apply Set.ext
  intro v
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(Multiplicative.toAdd x, y), by simp [rootRepresentation]⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(Multiplicative.ofAdd x, y), by simp [rootRepresentation]⟩

theorem quotientMap_zero_eq_zero_iff (v : V) :
    quotientMap F ζ hζ w ρ 0 v = 0 ↔ v ∈ ordinaryKernel F ζ hζ w ρ := by
  rfl

theorem ordinaryKernel_borel_stable
    (p : KPLocalSmoothRepresentation.Borel F ζ hζ w) (v : V)
    (hv : v ∈ ordinaryKernel F ζ hζ w ρ) :
    ρ p.val v ∈ ordinaryKernel F ζ hζ w ρ := by
  rw [ordinaryKernel_eq_span] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x, v⟩, rfl⟩ := hz
    let nb : KPLocalSmoothRepresentation.Borel F ζ hζ w :=
      ⟨KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd x),
        KPLocalInductionJacquetReciprocity.upperRoot_mem_borel F ζ hζ w _⟩
    have hk : KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ w
        (p * nb * p⁻¹) = 1 := by
      simp [nb]
    obtain ⟨y, hy⟩ := (KPLocalInductionJacquetReciprocity.borelRetraction_kernel
      F ζ hζ w (p * nb * p⁻¹)).mp hk
    change p.val * KPLocalSmoothRepresentation.upperRoot F ζ hζ w
      (Multiplicative.ofAdd x) * p.val⁻¹ =
        KPLocalSmoothRepresentation.upperRoot F ζ hζ w y at hy
    have heq : p.val * KPLocalSmoothRepresentation.upperRoot F ζ hζ w
        (Multiplicative.ofAdd x) =
        KPLocalSmoothRepresentation.upperRoot F ζ hζ w y * p.val := by
      rw [← hy]; group
    have he : ρ p.val (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v) =
        rootRepresentation F ζ hζ w ρ y (ρ p.val v) := by
      change ρ p.val (ρ _ v) = ρ _ (ρ p.val v)
      rw [← Module.End.mul_apply, ← ρ.map_mul, heq, ρ.map_mul, Module.End.mul_apply]
    rw [map_sub, he]
    apply Submodule.subset_span
    exact ⟨(Multiplicative.toAdd y, ρ p.val v), rfl⟩
  | zero => simpa using (Submodule.zero_mem _)
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

variable (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (hρ : IsSmooth F ζ hζ w m ρ)

theorem quotientMap_projector (u : ℤ) (t : w.adicCompletion F) (v : V) :
    quotientMap F ζ hζ w ρ t (projector F ζ hζ w ρ m hm hρ u t v) =
      quotientMap F ζ hζ w ρ t v := by
  let l := averagingDepth F ζ hζ w ρ m hm hρ u t v
  have hl := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v
  letI := finite_finiteCompletionBallQuotient F w u l hl.1
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  have hterm (x : w.adicCompletion F) :
      quotientMap F ζ hζ w ρ t
          ((localFiniteCharacter F w (-t * x) : ℂ) •
            rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v) =
        quotientMap F ζ hζ w ρ t v := by
    rw [map_smul]
    change _ • rootCoinvariantsMk ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w)
      (frequencyCharacter F w t) (ρ _ v) = _
    rw [rootCoinvariantsMk_equivariant]
    simp only [frequencyCharacter_apply, ← neg_mul, smul_smul]
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    simp [neg_mul, quotientMap]
  change quotientMap F ζ hζ w ρ t
    (levelAverage F ζ hζ w ρ u l hl.1 t v) = _
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum]
  change (Nat.card (finiteCompletionBallQuotient F w u l) : ℂ)⁻¹ •
    ∑ q : finiteCompletionBallQuotient F w u l,
      quotientMap F ζ hζ w ρ t ((localFiniteCharacter F w
        (-t * ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F)) : ℂ) •
        rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd
          ((Quotient.out q : finiteCompletionBall F w u) : w.adicCompletion F)) v) = _
  simp only [hterm, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp [Nat.card_eq_fintype_card]

private theorem projector_root_commutes (u : ℤ) (t x : w.adicCompletion F) (v : V) :
    projector F ζ hζ w ρ m hm hρ u t
        (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v) =
      rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x)
        (projector F ζ hζ w ρ m hm hρ u t v) := by
  let l := averagingDepth F ζ hζ w ρ m hm hρ u t v
  have hl := averagingDepth_spec F ζ hζ w ρ m hm hρ u t v
  have hc (y : w.adicCompletion F) :
      (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd y))
        (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v) =
      (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x))
        (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd y) v) := by
    change ((rootRepresentation F ζ hζ w ρ _ * rootRepresentation F ζ hζ w ρ _) v) =
      ((rootRepresentation F ζ hζ w ρ _ * rootRepresentation F ζ hζ w ρ _) v)
    rw [← (rootRepresentation F ζ hζ w ρ).map_mul,
      ← (rootRepresentation F ζ hζ w ρ).map_mul, mul_comm]
  have hfix : FixedByBall F ζ hζ w ρ l
      (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd x) v) := by
    intro y hy
    rw [hc, hl.2.1 y hy]
  simp only [projector_apply]
  rw [projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u l hl.1 t hl.2.2 _ hfix,
    projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u l hl.1 t hl.2.2 v hl.2.1]
  letI := finite_finiteCompletionBallQuotient F w u l hl.1
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u l)
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, hc]

private theorem projector_commutes (u u' : ℤ) (t : w.adicCompletion F) :
    Commute (projector F ζ hζ w ρ m hm hρ u t)
      (projector F ζ hζ w ρ m hm hρ u' t) := by
  apply LinearMap.ext
  intro v
  let l := averagingDepth F ζ hζ w ρ m hm hρ u' t v
  have hl := averagingDepth_spec F ζ hζ w ρ m hm hρ u' t v
  have hfix : FixedByBall F ζ hζ w ρ l
      (projector F ζ hζ w ρ m hm hρ u t v) := by
    intro x hx
    rw [← projector_root_commutes, hl.2.1 x hx]
  change projector F ζ hζ w ρ m hm hρ u t
    (projectorValue F ζ hζ w ρ m hm hρ u' t v) =
      projectorValue F ζ hζ w ρ m hm hρ u' t
        (projector F ζ hζ w ρ m hm hρ u t v)
  rw [projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u' l hl.1 t hl.2.2 v hl.2.1,
    projectorValue_eq_levelAverage F ζ hζ w ρ m hm hρ u' l hl.1 t hl.2.2 _ hfix]
  letI := finite_finiteCompletionBallQuotient F w u' l hl.1
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F w u' l)
  simp only [levelAverage, levelAverageWithRepresentatives, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, projector_root_commutes]

theorem quotientMap_eq_zero_iff_exists_projector_eq_zero
    (t : w.adicCompletion F) (v : V) :
    quotientMap F ζ hζ w ρ t v = 0 ↔
      ∃ u : ℤ, projector F ζ hζ w ρ m hm hρ u t v = 0 := by
  have href (u u' : ℤ) (h : u' ≤ u) (v : V)
      (hv : projector F ζ hζ w ρ m hm hρ u t v = 0) :
      projector F ζ hζ w ρ m hm hρ u' t v = 0 := by
    have he := projector_refinement_eq F ζ hζ w ρ m hm hρ u u' h t t (by simp)
    have hc := projector_commutes F ζ hζ w ρ m hm hρ u u' t
    have he' := LinearMap.congr_fun (hc.symm.eq.trans he) v
    change projector F ζ hζ w ρ m hm hρ u' t
      (projector F ζ hζ w ρ m hm hρ u t v) =
        projector F ζ hζ w ρ m hm hρ u' t v at he'
    rw [hv, map_zero] at he'
    exact he'.symm
  constructor
  · intro hv
    have hmem : v ∈ rootRelationSpan ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w)
        (frequencyCharacter F w t) := by
      rw [← rootCoinvariantsMk_ker]
      exact hv
    clear hv
    induction hmem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨x, v⟩, rfl⟩ := hz
      have hxall : Multiplicative.toAdd x ∈
          ⋃ n : ℕ, (finiteCompletionBall F w (-(n : ℤ)) : Set (w.adicCompletion F)) := by
        rw [iUnion_finiteCompletionBall_neg_nat]
        trivial
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxall
      refine ⟨-(n : ℤ), ?_⟩
      rw [map_sub, map_smul]
      change projector F ζ hζ w ρ m hm hρ (-(n : ℤ)) t
        (rootRepresentation F ζ hζ w ρ (Multiplicative.ofAdd (Multiplicative.toAdd x)) v) - _ = 0
      rw [projector_root_commutes, projector_eigen F ζ hζ w ρ m hm hρ _ _ _ hn]
      change _ • _ - (frequencyCharacter F w t (Multiplicative.ofAdd (Multiplicative.toAdd x)) : ℂ) • _ = 0
      rw [frequencyCharacter_apply, sub_self]
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨u, hu⟩ := ihx
      obtain ⟨u', hu'⟩ := ihy
      refine ⟨min u u', ?_⟩
      rw [map_add, href u _ (min_le_left _ _) x hu, href u' _ (min_le_right _ _) y hu']
      simp
    | smul c x hx ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨u, by rw [map_smul, hu, smul_zero]⟩
  · rintro ⟨u, hu⟩
    rw [← quotientMap_projector F ζ hζ w ρ m hm hρ u t v, hu, map_zero]

include hm hρ in

theorem eq_zero_of_all_quotientMap_eq_zero (v : V)
    (hv : ∀ t : w.adicCompletion F, quotientMap F ζ hζ w ρ t v = 0) :
    v = 0 := by
  obtain ⟨l, _, hl, _⟩ := exists_averagingDepth F ζ hζ w ρ m hm hρ 0 0 v
  let depth : w.adicCompletion F → ℤ := fun t =>
    Classical.choose ((quotientMap_eq_zero_iff_exists_projector_eq_zero
      F ζ hζ w ρ m hm hρ t v).mp (hv t))
  have hz (t : w.adicCompletion F) :
      projector F ζ hζ w ρ m hm hρ (depth t) t v = 0 :=
    Classical.choose_spec ((quotientMap_eq_zero_iff_exists_projector_eq_zero
      F ζ hζ w ρ m hm hρ t v).mp (hv t))
  let O : w.adicCompletion F → Set (w.adicCompletion F) := fun t =>
    {s | s - t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w (depth t))}
  have hopen (t : w.adicCompletion F) : IsOpen (O t) := by
    simpa only [O, localFiniteAnnihilator_finiteCompletionBall] using
      isOpen_finiteCompletionBall_coset F w t (-depth t - localDifferentExponent F w)
  have hcompact : IsCompact (localFiniteAnnihilator F w (finiteCompletionBall F w l) :
      Set (w.adicCompletion F)) := by
    rw [localFiniteAnnihilator_finiteCompletionBall]
    exact isCompact_finiteCompletionBall F w _
  obtain ⟨S, hS⟩ := hcompact.elim_finite_subcover O hopen (by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨t, by simp [O]⟩)
  obtain ⟨u, hu⟩ := (S.image depth : Finset (OrderDual ℤ)).exists_le
  let u' : ℤ := min u l
  have hall (t : w.adicCompletion F)
      (ht : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w l)) :
      projector F ζ hζ w ρ m hm hρ u' t v = 0 := by
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hS ht)
    obtain ⟨hsS, hts⟩ := Set.mem_iUnion.mp hs
    have hsmall : u' ≤ depth s := le_trans (min_le_left _ _) (hu _ (Finset.mem_image.mpr ⟨s, hsS, rfl⟩))
    have hzero : projector F ζ hζ w ρ m hm hρ (depth s) t v = 0 := by
      rw [projector_eq_of_sub_mem_annihilator F ζ hζ w ρ m hm hρ _ t s hts, hz]
    have he := projector_refinement_eq F ζ hζ w ρ m hm hρ (depth s) u' hsmall t t (by simp)
    have hc := projector_commutes F ζ hζ w ρ m hm hρ (depth s) u' t
    have he' := LinearMap.congr_fun (hc.symm.eq.trans he) v
    change projector F ζ hζ w ρ m hm hρ u' t
      (projector F ζ hζ w ρ m hm hρ (depth s) t v) =
        projector F ζ hζ w ρ m hm hρ u' t v at he'
    rw [hzero, map_zero] at he'
    exact he'.symm
  letI := finite_dualQuotient F w u' l (min_le_right _ _)
  letI := Fintype.ofFinite (DualQuotient F w u' l)
  rw [finite_fourier_decomposition F ζ hζ w ρ m hm hρ u' l (min_le_right _ _) v hl]
  apply Finset.sum_eq_zero
  intro q hq
  exact hall _ (Quotient.out q).property

def characterProjectorSupport (v : V) : Set (w.adicCompletion F) :=
  {t | ∀ u : ℤ, projector F ζ hζ w ρ m hm hρ u t v ≠ 0}

theorem mem_characterProjectorSupport_iff (t : w.adicCompletion F) (v : V) :
    t ∈ characterProjectorSupport F ζ hζ w ρ m hm hρ v ↔
      quotientMap F ζ hζ w ρ t v ≠ 0 := by
  simpa only [not_exists, characterProjectorSupport, Set.mem_setOf_eq] using
    (not_congr (quotientMap_eq_zero_iff_exists_projector_eq_zero
      F ζ hζ w ρ m hm hρ t v)).symm

theorem characterProjectorSupport_subset_annihilator (l : ℤ) (v : V)
    (hv : FixedByBall F ζ hζ w ρ l v) :
    characterProjectorSupport F ζ hζ w ρ m hm hρ v ⊆
      (localFiniteAnnihilator F w (finiteCompletionBall F w l) :
        Set (w.adicCompletion F)) := by
  intro t ht
  by_contra hnot
  have hfix : projector F ζ hζ w ρ m hm hρ l 0 v = v :=
    projector_eq_self F ζ hζ w ρ m hm hρ l 0 v (by
      intro x hx
      simpa using hv x hx)
  have hz := projector_orthogonal F ζ hζ w ρ m hm hρ l t 0 (by simpa using hnot)
  have hzv := LinearMap.congr_fun hz v
  simp only [LinearMap.comp_apply, hfix, LinearMap.zero_apply] at hzv
  exact ht l hzv

theorem exists_stabilizing_ball_support_bound (v : V) :
    ∃ l : ℤ, FixedByBall F ζ hζ w ρ l v ∧
      characterProjectorSupport F ζ hζ w ρ m hm hρ v ⊆
        (localFiniteAnnihilator F w (finiteCompletionBall F w l) :
          Set (w.adicCompletion F)) := by
  obtain ⟨l, _, hl, _⟩ := exists_averagingDepth F ζ hζ w ρ m hm hρ 0 0 v
  exact ⟨l, hl, characterProjectorSupport_subset_annihilator F ζ hζ w ρ m hm hρ l v hl⟩

theorem ordinaryKernel_support_compact_away_zero (v : V)
    (hv : v ∈ ordinaryKernel F ζ hζ w ρ) :
    ∃ C : Set (w.adicCompletion F)ˣ, IsCompact C ∧
      characterProjectorSupport F ζ hζ w ρ m hm hρ v ⊆
        (fun a : (w.adicCompletion F)ˣ => (a : w.adicCompletion F)) '' C := by
  obtain ⟨l, hl, hs⟩ := exists_stabilizing_ball_support_bound F ζ hζ w ρ m hm hρ v
  obtain ⟨u, hu⟩ := (quotientMap_eq_zero_iff_exists_projector_eq_zero
    F ζ hζ w ρ m hm hρ 0 v).mp hv
  let A := localFiniteAnnihilator F w (finiteCompletionBall F w l)
  let B := localFiniteAnnihilator F w (finiteCompletionBall F w u)
  let D : Set (w.adicCompletion F) := (A : Set (w.adicCompletion F)) \ (B : Set (w.adicCompletion F))
  have hD : IsCompact D := by
    apply IsCompact.diff
    · change IsCompact (localFiniteAnnihilator F w (finiteCompletionBall F w l) : Set (w.adicCompletion F))
      rw [localFiniteAnnihilator_finiteCompletionBall]
      exact isCompact_finiteCompletionBall F w _
    · change IsOpen (localFiniteAnnihilator F w (finiteCompletionBall F w u) : Set (w.adicCompletion F))
      rw [localFiniteAnnihilator_finiteCompletionBall]
      exact isOpen_finiteCompletionBall F w _
  have haway : ∀ t ∈ D, t ≠ 0 := by
    intro t ht he
    exact ht.2 (he ▸ B.zero_mem)
  let lift : D → (w.adicCompletion F)ˣ := fun t => Units.mk0 t.val (haway t.val t.property)
  have hcont : Continuous lift := by
    apply Units.continuous_iff.mpr
    constructor
    · exact continuous_subtype_val
    · exact continuous_subtype_val.inv₀ (fun t => haway t.val t.property)
  refine ⟨Set.range lift, ?_, ?_⟩
  · letI := isCompact_iff_compactSpace.mp hD
    exact isCompact_range hcont
  · intro t ht
    have htD : t ∈ D := by
      refine ⟨hs ht, ?_⟩
      intro htB
      have htB' : t ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u) := htB
      have he := projector_eq_of_sub_mem_annihilator F ζ hζ w ρ m hm hρ u t 0 (by rw [sub_zero]; exact htB')
      exact ht u (by rw [he, hu])
    refine ⟨lift ⟨t, htD⟩, Set.mem_range_self _, rfl⟩

end DedekindZetaZeroFree.KPKirillovProjectorGerms

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.TameTwistedCoinvariantRank
section










open scoped NumberField Valued NNReal
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable (S : RawFiniteInducingData F ζ hζ q)

local instance ambientPlusAddCommGroup (P : Polarization S.heisenberg) :
    AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance

namespace StandardPlusAux
open KPLocalSmoothRepresentation
variable (P : Polarization S.heisenberg)

 abbrev depth := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
 abbrev hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
 def bEq : S.borel.B ≃* Borel F ζ hζ q :=
  MulEquiv.subgroupCongr S.borel_eq
 def rawAction := (inducingAction S.borel P .plus 0).comp
  (bEq F ζ hζ q S).symm.toMonoidHom
 def invHalf : Borel F ζ hζ q →* ℂˣ where
  toFun b := Units.mk0 ((((dB F ζ hζ q b : ℝ≥0) : ℝ) : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _))))
  map_one' := by apply Units.ext; simp only [map_one, Units.val_one, NNReal.coe_one, Complex.ofReal_one, inv_one, Units.val_mk0]
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mk0, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul, mul_inv]
 def unnormalized : Representation ℂ (Borel F ζ hζ q) (InducedModule P) where
  toFun b := (invHalf F ζ hζ q b : ℂ) • rawAction F ζ hζ q S P b
  map_one' := by rw [map_one, Units.val_one, one_smul, map_one]
  map_mul' a b := by
    rw [map_mul, Units.val_mul, map_mul]
    ext v : 1
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    congr 1
    ring
 def torusAction := (unnormalized F ζ hζ q S P).comp
  (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ q
    (depth F ζ hζ q) (hm F ζ hζ q))
private theorem raw_root (x : Multiplicative (LocalField F q)) :
    rawAction F ζ hζ q S P (KPJacquetTwistedCell.rootToBorel F ζ hζ q x) = 1 := by
  have hx : (bEq F ζ hζ q S).symm (KPJacquetTwistedCell.rootToBorel F ζ hζ q x) =
      S.borel.upperRoot x := by
    apply Subtype.ext
    exact ((S.openCell P).upper_eq (Multiplicative.toAdd x)).symm
  ext v : 1
  change inducingAction S.borel P .plus 0
    ((bEq F ζ hζ q S).symm (KPJacquetTwistedCell.rootToBorel F ζ hζ q x)) v = v
  rw [hx]
  exact upperRoot_trivial S.borel P .plus 0 x v
 theorem norm_action (b : Borel F ζ hζ q) (v : InducedModule P) :
    KPJacquetClosedCellBump.inducingRepresentation F ζ hζ q
      (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q
        (torusAction F ζ hζ q S P)) b v = rawAction F ζ hζ q S P b v := by
  obtain ⟨x, hx⟩ := KPLocalInductionJacquetReciprocity.borelRetraction_decomposition F ζ hζ q b
  let t := KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ q
    (depth F ζ hζ q) (hm F ζ hζ q)
    (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ q b)
  have hb : b = t * KPJacquetTwistedCell.rootToBorel F ζ hζ q x := Subtype.ext hx
  have hr : rawAction F ζ hζ q S P b = rawAction F ζ hζ q S P t := by
    rw [hb, map_mul, raw_root, mul_one]
  have hd := KPLocalInductionJacquetReciprocity.dB_retraction F ζ hζ q
    (depth F ζ hζ q) (hm F ζ hζ q) b
  change ((((dB F ζ hζ q b : ℝ≥0) : ℝ) : ℂ)) •
    ((invHalf F ζ hζ q t : ℂ) • rawAction F ζ hζ q S P t v) = _
  rw [smul_smul, hr]
  have hi : (invHalf F ζ hζ q t : ℂ) =
      ((((dB F ζ hζ q b : ℝ≥0) : ℝ) : ℂ)⁻¹) := by
    change ((((dB F ζ hζ q t : ℝ≥0) : ℝ) : ℂ)⁻¹) = _
    rw [show dB F ζ hζ q t = dB F ζ hζ q b from hd]
  rw [hi, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (Units.ne_zero _))), one_smul]
private theorem scalar_lc : IsLocallyConstant (fun b : S.borel.B =>
    inducingScalar S.borel 0 b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro b
  have hv := (valuation (LocalField F q)).locally_const
    ((Valuation.ne_zero_iff _).mpr (Units.ne_zero (S.borel.coordinate (S.borel.retract b))))
  have hc := Units.continuous_val.comp (S.borel.coordinate_continuous.comp S.borel.retract_continuous)
  filter_upwards [hc.continuousAt.tendsto.eventually hv] with a ha
  change valuation (LocalField F q) (S.borel.coordinate (S.borel.retract a) : LocalField F q) = _ at ha
  simp only [inducingScalar, deltaHalf, normPower, localAbs, ha]
private theorem raw_smooth : SmoothRepresentation (rawAction F ζ hζ q S P) := by
  have hs : SmoothRepresentation (inducingAction S.borel P .plus 0) := by
    intro v
    obtain ⟨J, hJ⟩ := tau_smooth S.heisenberg P v
    let r := S.borel.retract
    have hscalar : IsOpen {b : S.borel.B | inducingScalar S.borel 0 b = 1} :=
      (scalar_lc F ζ hζ q S).isOpen_fiber 1
    let K : Subgroup S.borel.B := (inducingAction S.borel P .plus 0).stabilizer v
    have hopen : IsOpen (K : Set S.borel.B) := by
      apply isOpen_iff_mem_nhds.mpr
      intro b hb
      have hnear : ∀ᶠ a in nhds (1 : S.borel.B), inducingScalar S.borel 0 a = 1 ∧
          r a ∈ J := by
        have h1 : inducingScalar S.borel 0 (1 : S.borel.B) = 1 := by
          simp [inducingScalar, deltaHalf, normPower, localAbs_one]
        exact Filter.Eventually.and (hscalar.mem_nhds h1)
          ((J.isOpen.preimage S.borel.retract_continuous).mem_nhds (by simp [r]))
      have ht : ContinuousAt (fun a : S.borel.B => b⁻¹ * a) b :=
        (continuous_const.mul continuous_id).continuousAt
      have hz : (fun a : S.borel.B => b⁻¹ * a) b = 1 := inv_mul_cancel b
      have he := ht.tendsto.eventually (hz ▸ hnear)
      filter_upwards [he] with a ha
      have hfix : inducingAction S.borel P .plus 0 (b⁻¹ * a) v = v := by
        change inducingScalar S.borel 0 (b⁻¹ * a) • tau P (r (b⁻¹ * a)) v = v
        rw [ha.1, hJ _ ha.2, one_smul]
      change inducingAction S.borel P .plus 0 a v = v
      have heq : a = b * (b⁻¹ * a) := by simp
      rw [heq, map_mul, Module.End.mul_apply, hfix]
      exact hb
    exact ⟨⟨K, hopen⟩, fun a ha => ha⟩
  intro v
  obtain ⟨J, hJ⟩ := hs v
  have hc : Continuous (bEq F ζ hζ q S).symm := by
    exact continuous_subtype_val.subtype_mk _
  exact ⟨J.comap (bEq F ζ hζ q S).symm.toMonoidHom hc, fun a ha => hJ _ ha⟩
private theorem torus_smooth : SmoothRepresentation (torusAction F ζ hζ q S P) := by
  have hu : SmoothRepresentation (unnormalized F ζ hζ q S P) := by
    have hp : Continuous (projection F ζ hζ q) := by
      have ho : Continuous (ordinaryPGLMap F q) := by
        apply (QuotientGroup.isQuotientMap_mk (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))).continuous_iff.mpr
        change Continuous (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := LocalField F q))
        exact (QuotientGroup.isQuotientMap_mk _).continuous
      exact ho.comp (KPPGLLocalCover.finite_topological_cover F ζ hζ q
        (depth F ζ hζ q) (hm F ζ hζ q)).2.2.2.1.continuous
    have hd := KPRankOneInduction.dB_locallyConstant F q (projection F ζ hζ q) hp
    let D : OpenSubgroup (Borel F ζ hζ q) := ⟨(dB F ζ hζ q).ker, hd.isOpen_fiber 1⟩
    intro v
    obtain ⟨J, hJ⟩ := raw_smooth F ζ hζ q S P v
    refine ⟨J ⊓ D, ?_⟩
    intro b hb
    change (invHalf F ζ hζ q b : ℂ) • rawAction F ζ hζ q S P b v = v
    have hi : (invHalf F ζ hζ q b : ℂ) = 1 := by
      change ((((dB F ζ hζ q b : ℝ≥0) : ℝ) : ℂ)⁻¹) = 1
      rw [show dB F ζ hζ q b = 1 from hb.2]
      simp only [Units.val_one, NNReal.coe_one, Complex.ofReal_one, inv_one]
    rw [hi, hJ _ hb.1, one_smul]
  intro v
  obtain ⟨J, hJ⟩ := hu v
  exact ⟨J.comap _ (continuous_subtype_val.subtype_mk _), fun a ha => hJ _ ha⟩
 abbrev actualInd := Induced F ζ hζ q (depth F ζ hζ q)
  (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q (torusAction F ζ hζ q S P))
local instance actualAdd : AddCommGroup (actualInd F ζ hζ q S P) := by
  letI : AddCommGroup (EqSections (Borel F ζ hζ q)
    (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q (torusAction F ζ hζ q S P))
    (dB F ζ hζ q)) := Submodule.addCommGroup _
  exact Submodule.addCommGroup _
 def toRaw : actualInd F ζ hζ q S P →ₗ[ℂ] sectionSpace S.borel P .plus 0 where
  toFun f := ⟨f.val.val, by
    constructor
    · intro b g
      have h := f.val.property ((bEq F ζ hζ q S) b) g
      change f.val.val ((b : ActualCover F ζ hζ q) * g) = _ at h
      rw [show normalizedSectionRepresentation _ _ _ ((bEq F ζ hζ q S) b)
        (f.val.val g) = rawAction F ζ hζ q S P ((bEq F ζ hζ q S) b) (f.val.val g)
        from norm_action F ζ hζ q S P _ _] at h
      exact h
    · obtain ⟨J, hJ⟩ := (mem_smoothSubmodule _ _).mp f.property
      refine ⟨J, ?_⟩
      intro a ha
      funext g
      exact congrArg (fun f => f.val g) (hJ a ha)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
private theorem toRaw_surjective : Function.Surjective (toRaw F ζ hζ q S P) := by
  intro f
  let f₀ : EqSections (Borel F ζ hζ q)
      (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q (torusAction F ζ hζ q S P))
      (dB F ζ hζ q) := ⟨f.val, by
        intro b g
        rw [show normalizedSectionRepresentation _ _ _ b (f.val g) =
          rawAction F ζ hζ q S P b (f.val g) from norm_action F ζ hζ q S P _ _]
        exact f.property.1 ((bEq F ζ hζ q S).symm b) g⟩
  have hf₀ : f₀ ∈ SmoothInd _ _ _ := by
    apply (mem_smoothSubmodule _ _).mpr
    obtain ⟨J, hJ⟩ := f.property.2
    refine ⟨J, ?_⟩
    intro a ha
    apply Subtype.ext
    exact hJ a ha
  exact ⟨⟨f₀, hf₀⟩, rfl⟩
 def toRawIntertwiner :
    (KPJacquetClosedCellBump.inducedRepresentation F ζ hζ q
      (depth F ζ hζ q) (hm F ζ hζ q)
      (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q (torusAction F ζ hζ q S P))).IntertwiningMap
    (IPlus S.borel P) where
  toLinearMap := toRaw F ζ hζ q S P
  isIntertwining' g := by ext f x; rfl
end StandardPlusAux

private theorem continuous_circleToUnits : Continuous (Circle.toUnits : Circle → ℂˣ) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun z : Circle => (z : ℂ))
    exact continuous_subtype_val
  · have : (fun z : Circle => (((Circle.toUnits z)⁻¹ : ℂˣ) : ℂ)) =
        fun z : Circle => ((z : ℂ))⁻¹ := by
      funext z
      rw [Units.val_inv_eq_inv_val]
      rfl
    rw [this]
    exact continuous_subtype_val.inv₀ (fun z => Circle.coe_ne_zero z)

private theorem circleToUnits_injective : Function.Injective (Circle.toUnits : Circle → ℂˣ) :=
  fun a b hab => Subtype.ext (by
    simpa [Circle.toUnits_apply] using congrArg (fun u : ℂˣ => (u : ℂ)) hab)

private theorem frequencyCharacter_continuous_nontrivial :
    Continuous ⇑(KPKirillovProjectorGerms.frequencyCharacter F q 1) ∧
      KPKirillovProjectorGerms.frequencyCharacter F q 1 ≠ 1 := by
  refine ⟨?_, ?_⟩
  · exact continuous_circleToUnits.comp ((continuous_localFiniteCharacter F q).comp
      (continuous_const.mul (continuous_toAdd (X := LocalField F q))))
  · intro h
    have hx : ∀ y : LocalField F q, localFiniteCharacter F q ((1 : LocalField F q) * y) = 1 := by
      intro y
      have hy := congrArg (fun χ : Multiplicative (LocalField F q) →* ℂˣ =>
        χ (Multiplicative.ofAdd y)) h
      simp only [MonoidHom.one_apply] at hy
      exact circleToUnits_injective (by rw [map_one]; exact hy)
    exact one_ne_zero ((localFiniteCharacter_nondegenerate F q 1).mp hx)

theorem standard_plus_coinvariant_rank_le_three
    (P : Polarization S.heisenberg)
    (hroot : ∃ ξ : LocalField F q, IsPrimitiveRoot ξ 12)
    (ht : ringChar (IsLocalRing.ResidueField
      (valuation (LocalField F q)).integer) ≠ 3) :
    Module.rank ℂ (RootCoinvariants (IPlus S.borel P)
      (KPLocalJacquetImage.root S.borel)
      (KPKirillovProjectorGerms.frequencyCharacter F q 1)) ≤ 3 := by
  obtain ⟨hψc, hψne⟩ := frequencyCharacter_continuous_nontrivial F q
  have hr : KPLocalJacquetImage.root S.borel =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ q := by
    ext x
    exact (S.openCell P).upper_eq (Multiplicative.toAdd x)
  haveI : Module.Finite ℂ (InducedModule P) :=
    (finite_heisenberg_induction S.heisenberg P).1
  obtain ⟨e⟩ := KPJacquetTwistedCell.nonempty_coefficient_equiv F ζ hζ q
    (StandardPlusAux.depth F ζ hζ q) (StandardPlusAux.hm F ζ hζ q)
    (StandardPlusAux.torusAction F ζ hζ q S P)
    (StandardPlusAux.torus_smooth F ζ hζ q S P)
    (KPKirillovProjectorGerms.frequencyCharacter F q 1) hψc hψne
  letI : AddCommGroup (StandardPlusAux.actualInd F ζ hζ q S P) :=
    StandardPlusAux.actualAdd F ζ hζ q S P
  have hY : Module.rank ℂ (RootCoinvariants
      (KPJacquetClosedCellBump.inducedRepresentation F ζ hζ q
        (StandardPlusAux.depth F ζ hζ q) (StandardPlusAux.hm F ζ hζ q)
        (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q
          (StandardPlusAux.torusAction F ζ hζ q S P)))
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
      (KPKirillovProjectorGerms.frequencyCharacter F q 1)) =
      (3 : Cardinal) := by
    haveI : Module.Finite ℂ (RootCoinvariants
      (KPJacquetClosedCellBump.inducedRepresentation F ζ hζ q
        (StandardPlusAux.depth F ζ hζ q) (StandardPlusAux.hm F ζ hζ q)
        (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q
          (StandardPlusAux.torusAction F ζ hζ q S P)))
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
      (KPKirillovProjectorGerms.frequencyCharacter F q 1)) := e.symm.finiteDimensional
    rw [← Module.finrank_eq_rank]
    rw [e.finrank_eq]
    obtain ⟨ξ, hξ⟩ := hroot
    let ζ3 : LocalField F q := ξ ^ 4
    have hζ3 : IsPrimitiveRoot ζ3 3 := by
      have h := hξ.pow_of_dvd (p := 4) (by norm_num) (by norm_num)
      simpa [ζ3] using h
    have htame : (3 : (valuation (LocalField F q)).integer) ∉
        IsLocalRing.maximalIdeal ((valuation (LocalField F q)).integer) := by
      intro hmem
      apply ht
      have h0 : (3 : IsLocalRing.ResidueField (valuation (LocalField F q)).integer) = 0 := by
        change (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
          (valuation (LocalField F q)).integer)
          (3 : (valuation (LocalField F q)).integer)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      exact CharP.ringChar_of_prime_eq_zero Nat.prime_three h0
    rw [(finite_heisenberg_induction S.heisenberg P).2.2.2.2.2,
      Nat.card_congr S.cubeClassEquiv.toEquiv,
      KPLocalTorus.card_cubeClasses_tame (LocalField F q) ζ3 hζ3 htame]
    norm_num
  have hsurj : Function.Surjective (rootCoinvariantsMap
      (KPJacquetClosedCellBump.inducedRepresentation F ζ hζ q
        (StandardPlusAux.depth F ζ hζ q) (StandardPlusAux.hm F ζ hζ q)
        (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q
          (StandardPlusAux.torusAction F ζ hζ q S P)))
      (IPlus S.borel P) (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
      (KPKirillovProjectorGerms.frequencyCharacter F q 1)
      (StandardPlusAux.toRawIntertwiner F ζ hζ q S P)) := by
    intro w
    obtain ⟨v, rfl⟩ := rootCoinvariantsMk_surjective _ _ _ w
    obtain ⟨u, rfl⟩ := StandardPlusAux.toRaw_surjective F ζ hζ q S P v
    exact ⟨rootCoinvariantsMk _ _ _ u,
      LinearMap.congr_fun (rootCoinvariantsMap_comp_mk _ _ _ _ _) u⟩
  calc Module.rank ℂ (RootCoinvariants (IPlus S.borel P)
        (KPLocalJacquetImage.root S.borel)
        (KPKirillovProjectorGerms.frequencyCharacter F q 1))
      = Module.rank ℂ (RootCoinvariants (IPlus S.borel P)
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
        (KPKirillovProjectorGerms.frequencyCharacter F q 1)) := by rw [hr]
    _ ≤ Module.rank ℂ (RootCoinvariants
        (KPJacquetClosedCellBump.inducedRepresentation F ζ hζ q
          (StandardPlusAux.depth F ζ hζ q) (StandardPlusAux.hm F ζ hζ q)
          (KPJacquetTwistedCell.coefficientRepresentation F ζ hζ q
            (StandardPlusAux.torusAction F ζ hζ q S P)))
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
        (KPKirillovProjectorGerms.frequencyCharacter F q 1)) :=
        LinearMap.rank_le_of_surjective _ hsurj
    _ = (3 : Cardinal) := hY

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.Uniqueness

end
