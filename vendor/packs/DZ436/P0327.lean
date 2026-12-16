-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0302
public import DZ436.P0288
public import DZ436.P0296
public import DZ436.P0260
public import DZ436.P0294
public import DZ436.P0264
public import DZ436.P0245
public import DZ436.P0287
public import Mathlib
public import DZ436.P0246
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0211
public import DZ436.P0280

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.TwistedMellinGeometricTails
section







noncomputable section
namespace DedekindZetaZeroFree
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open scoped NumberField
set_option autoImplicit false
open scoped Classical
open scoped Topology
set_option linter.style.haveILetI false
namespace TwistedMellinProof
section Generic
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
local instance : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [@BorelSpace.measurable_eq K _ _ _,
    Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
private lemma exponent_nonneg_iff (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (y : Kˣ) :
    0 ≤ KPCubicExpansion.valuationExponent K y ↔ (y : K) ∈ (valuation K).integer := by
  let iso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hne : iso (valuation K (y : K)) ≠ 0 := by
    exact (map_ne_zero_iff iso iso.injective).mpr ((Valuation.ne_zero_iff _).mpr y.ne_zero)
  rw [Valuation.mem_integer_iff]
  rw [← map_le_map_iff iso, map_one]
  rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [KPCubicExpansion.valuationExponent]
  dsimp [iso] at *
  omega

private lemma shell_measure (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx ((valuation K).integer : Set K) = ENNReal.ofReal m) (j : ℤ) :
    MeasurableSet {y : Kˣ | KPCubicExpansion.valuationExponent K y = j} ∧
    KPCubicHaar.multiplicativeHaar K dx {y : Kˣ |
      KPCubicExpansion.valuationExponent K y = j} =
      ENNReal.ofReal (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹)) := by
  obtain ⟨p, hp⟩ := (valuation_surjective (uniformizer K))
  have hpne : p ≠ 0 := by
    intro h
    simp [h] at hp
    exact uniformizer_ne_zero hp.symm
  let π : Kˣ := Units.mk0 p hpne
  have hπ : valuation K (π : K) = uniformizer K := hp
  let ν := KPCubicHaar.multiplicativeHaar K dx
  have hhaar := kp_rankone_cubic_haar_power_measure K dx m hm hvol
  letI : ν.IsHaarMeasure := hhaar.1
  let U : Set Kˣ := {y | (y : K) ∈ (valuation K).integer ∧ ((y⁻¹ : Kˣ) : K) ∈ (valuation K).integer}
  have hU : MeasurableSet U := by
    exact ((valuation K).isOpen_integer.preimage Units.continuous_val).measurableSet.inter
      ((valuation K).isOpen_integer.preimage (Units.continuous_val.comp continuous_inv)).measurableSet
  have hUeq (y : Kˣ) : y ∈ U ↔ KPCubicExpansion.valuationExponent K y = 0 := by
    change ((y : K) ∈ (valuation K).integer ∧ ((y⁻¹ : Kˣ) : K) ∈ (valuation K).integer) ↔ _
    have hinv : KPCubicExpansion.valuationExponent K y⁻¹ =
        -KPCubicExpansion.valuationExponent K y := by
      have h := KPCubicExpansion.valuationExponent_mul y y⁻¹
      simpa [KPCubicExpansion.valuationExponent] using h
    rw [← exponent_nonneg_iff K y, ← exponent_nonneg_iff K y⁻¹, hinv]
    omega
  have hexp (y : Kˣ) : KPCubicExpansion.valuationExponent K (π^(-j) * y) =
      -j + KPCubicExpansion.valuationExponent K y := by
    rw [KPCubicExpansion.valuationExponent_mul, KPCubicExpansion.valuationExponent_zpow,
      KPCubicExpansion.valuationExponent_uniformizer π hπ, mul_one]
  have hset : {y | KPCubicExpansion.valuationExponent K y = j} =
      (fun y => π^(-j) * y) ⁻¹' U := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hUeq, hexp]
    omega
  constructor
  · rw [hset]
    exact hU.preimage (continuous_const.mul continuous_id).measurable
  · change ν _ = _
    rw [hset, measure_preimage_mul]
    exact hhaar.2

private lemma cubic_norm (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ x, χ x ^ 3 = 1) (x : Kˣ) :
    ‖(χ x : ℂ)‖ = 1 := by
  have hp : ‖(χ x : ℂ)‖ ^ (3 : ℕ) = 1 := by
    rw [← norm_pow]
    have he := congrArg (fun z : ℂˣ => (z : ℂ)) (hχ x)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at he
    rw [he, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (3 : ℕ) ≠ 0)).mp hp

private lemma shell_character_integral
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx ((valuation K).integer : Set K) = ENNReal.ofReal m)
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (χ : Kˣ →ₜ* ℂˣ) (j : ℤ) :
    (∫ y : Kˣ in {y | KPCubicExpansion.valuationExponent K y = j}, (χ y : ℂ)
      ∂KPCubicHaar.multiplicativeHaar K dx) =
      if ∀ u : ((valuation K).integer)ˣ,
          χ (KPRankOneCubicProjection.unitInclusion K u) = 1 then
        ((m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹) : ℝ) : ℂ) * (χ π : ℂ)^j
      else 0 := by
  let μ := KPCubicHaar.multiplicativeHaar K dx
  let S : Set Kˣ := {y | KPCubicExpansion.valuationExponent K y = j}
  have hS := (shell_measure K dx m hm hvol j).1
  letI : μ.IsHaarMeasure := (kp_rankone_cubic_haar_power_measure K dx m hm hvol).1
  by_cases hu : ∀ u : ((valuation K).integer)ˣ,
      χ (KPRankOneCubicProjection.unitInclusion K u) = 1
  · rw [if_pos hu]
    have he : Set.EqOn (fun y : Kˣ => (χ y : ℂ)) (fun _ => (χ π : ℂ)^j) S := by
      intro y hy
      change KPCubicExpansion.valuationExponent K y = j at hy
      change (χ y : ℂ) = (χ π : ℂ)^j
      obtain ⟨k, u, hyu⟩ := RegulatedResidue.uniformizer_unit_decomposition K π hπ y
      have hj : k = j := by
        rw [hyu, KPCubicExpansion.valuationExponent_mul,
          KPCubicExpansion.valuationExponent_zpow,
          KPCubicExpansion.valuationExponent_uniformizer π hπ,
          KPCubicExpansion.valuationExponent_unit, mul_one, add_zero] at hy
        exact hy
      rw [hyu, map_mul, map_zpow]
      change (↑((χ π)^k * χ (KPRankOneCubicProjection.unitInclusion K u)) : ℂ) = _
      rw [hu u, mul_one, hj, Units.val_zpow_eq_zpow_val]
    rw [setIntegral_congr_fun hS he, integral_const]
    change (μ.restrict S).real Set.univ • (χ π : ℂ)^j = _
    rw [Measure.real_def, Measure.restrict_apply_univ, (shell_measure K dx m hm hvol j).2,
      ENNReal.toReal_ofReal]
    · simp [Complex.real_smul]
    · have hq : (1 : ℝ) ≤ KPCubicUnitIndices.residueCard K := by
        exact_mod_cast le_trans (by decide : 1 ≤ 2) (KPCubicUnitIndices.two_le_residueCard K)
      exact mul_nonneg hm.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq))
  · rw [if_neg hu]
    push_neg at hu
    obtain ⟨u, hu⟩ := hu
    let z := KPRankOneCubicProjection.unitInclusion K u
    have hz : KPCubicExpansion.valuationExponent K z = 0 :=
      KPCubicExpansion.valuationExponent_unit u
    let f : Kˣ → ℂ := S.indicator (fun y => (χ y : ℂ))
    have hmem (y : Kˣ) : z*y ∈ S ↔ y ∈ S := by
      simp only [S, Set.mem_ofPred_eq, KPCubicExpansion.valuationExponent_mul, hz, zero_add]
    have he (y : Kˣ) : f (z*y) = (χ z : ℂ) * f y := by
      by_cases hy : y ∈ S
      · simp [f, hy, (hmem y).mpr hy, map_mul]
      · simp [f, hy, (hmem y).not.mpr hy]
    have hi := integral_mul_left_eq_self f z (μ := μ)
    simp_rw [he] at hi
    rw [integral_const_mul] at hi
    have hn : (χ z : ℂ) ≠ 1 := fun h => hu (Units.ext h)
    have hf : ∫ y, f y ∂μ = 0 := by
      apply (mul_eq_zero.mp (show ((χ z : ℂ)-1) * (∫ y, f y ∂μ) = 0 by
        rw [sub_mul, hi, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hn)
    rw [integral_indicator hS] at hf
    exact hf

private lemma twisted_shell_bounds
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx ((valuation K).integer : Set K) = ENNReal.ofReal m)
    (φ : K → ℂ) (hφlc : IsLocallyConstant φ) (hφcs : HasCompactSupport φ)
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ x, χ x ^ 3 = 1)
    (r : ℂ) (hrne : r ≠ 0) (hrnorm : ‖r‖ < 1) (nmin : ℤ) :
    let f := fun y : Kˣ => φ (y : K) * (χ y : ℂ) * r ^ KPCubicExpansion.valuationExponent K y
    let ν := KPCubicHaar.multiplicativeHaar K dx
    (∀ k : ℕ, MeasurableSet {y : Kˣ | KPCubicExpansion.valuationExponent K y = nmin + (k : ℤ)}) ∧
    (∀ k : ℕ, IntegrableOn f {y : Kˣ | KPCubicExpansion.valuationExponent K y = nmin + (k : ℤ)} ν) ∧
    Summable (fun k : ℕ => ∫ y : Kˣ in {y | KPCubicExpansion.valuationExponent K y = nmin + (k : ℤ)}, ‖f y‖ ∂ν) := by
  classical
  let ν := KPCubicHaar.multiplicativeHaar K dx
  let f := fun y : Kˣ => φ (y : K) * (χ y : ℂ) * r ^ KPCubicExpansion.valuationExponent K y
  let S := fun j : ℤ => {y : Kˣ | KPCubicExpansion.valuationExponent K y = j}
  have hS (j : ℤ) : MeasurableSet (S j) := (shell_measure K dx m hm hvol j).1
  have hmass (j : ℤ) : ν (S j) =
      ENNReal.ofReal (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹)) :=
    (shell_measure K dx m hm hvol j).2
  have hfinite (j : ℤ) : ν (S j) ≠ ⊤ := by rw [hmass]; exact ENNReal.ofReal_ne_top
  have hcont : Continuous (fun y : Kˣ => φ (y : K) * (χ y : ℂ)) :=
    (hφlc.continuous.comp Units.continuous_val).mul (Units.continuous_val.comp χ.continuous)
  obtain ⟨C, hC⟩ := hφcs.exists_bound_of_continuous hφlc.continuous
  have hbound (j : ℤ) : ∀ y ∈ S j, ‖f y‖ ≤ C * ‖r ^ j‖ := by
    intro y hy
    change KPCubicExpansion.valuationExponent K y = j at hy
    dsimp only [f]
    rw [hy, norm_mul, norm_mul, cubic_norm K χ hχ, mul_one]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have hint (j : ℤ) : IntegrableOn f (S j) ν := by
    have hg : IntegrableOn (fun y : Kˣ => φ (y : K) * (χ y : ℂ) * r ^ j) (S j) ν := by
      apply Measure.integrableOn_of_bounded (M := C * ‖r ^ j‖)
        (hfinite j) (hcont.mul continuous_const).aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun y => by
        change ‖φ (y : K) * (χ y : ℂ) * r ^ j‖ ≤ C * ‖r ^ j‖
        rw [norm_mul, norm_mul, cubic_norm K χ hχ, mul_one]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    apply hg.congr_fun _ (hS j)
    intro y hy
    change KPCubicExpansion.valuationExponent K y = j at hy
    simp only [f, hy]
  have hreal (j : ℤ) : (ν.restrict (S j)).real Set.univ =
      (ENNReal.ofReal (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹))).toReal := by
    rw [Measure.real_def, Measure.restrict_apply_univ, hmass]
  let M := (ENNReal.ofReal (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹))).toReal
  have hibound (j : ℤ) : (∫ y in S j, ‖f y‖ ∂ν) ≤ C * ‖r ^ j‖ * M := by
    letI : IsFiniteMeasure (ν.restrict (S j)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (hfinite j).lt_top⟩
    have hb : ∀ᵐ y ∂ν.restrict (S j), ‖‖f y‖‖ ≤ C * ‖r ^ j‖ := by
      filter_upwards [ae_restrict_mem (hS j)] with y hy
      simpa only [norm_norm] using hbound j y hy
    have hh := norm_integral_le_of_norm_le_const hb
    rw [hreal] at hh
    exact (le_abs_self _).trans hh
  refine ⟨fun k => hS _, fun k => hint _, ?_⟩
  have hs : Summable (fun k : ℕ => C * ‖r ^ (nmin + (k : ℤ))‖ * M) := by
    have hh := ((summable_geometric_of_lt_one (norm_nonneg r) hrnorm).mul_left
      (C * ‖r ^ nmin‖)).mul_right M
    simpa only [zpow_add₀ hrne, norm_mul, zpow_natCast, norm_pow, mul_assoc] using hh
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun y => norm_nonneg _))
    (fun k => hibound _) hs

private lemma twisted_series
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx ((valuation K).integer : Set K) = ENNReal.ofReal m)
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (φ : K → ℂ) (hφlc : IsLocallyConstant φ) (hφcs : HasCompactSupport φ)
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ x, χ x ^ 3 = 1)
    (nmin n₀ : ℤ) (hle : nmin ≤ n₀)
    (hlower : KPRankOneTestFunctionMellinPole.IsSupportCutoff K φ nmin)
    (htail : KPRankOneTestFunctionMellinPole.IsTailCutoff K φ n₀)
    (r : ℂ) (hr : r ≠ 0) (hrnorm : ‖r‖ < 1) :
    let c := fun j : ℤ => ∫ y : Kˣ in {y | KPCubicExpansion.valuationExponent K y = j},
      φ (y : K) * (χ y : ℂ) ∂KPCubicHaar.multiplicativeHaar K dx
    let D := ((m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹) : ℝ) : ℂ) * φ 0
    let unram := ∀ u : ((valuation K).integer)ˣ, χ (KPRankOneCubicProjection.unitInclusion K u) = 1
    Integrable (fun y : Kˣ => φ (y : K) * (χ y : ℂ) * r ^ KPCubicExpansion.valuationExponent K y)
      (KPCubicHaar.multiplicativeHaar K dx) ∧
    (∫ y : Kˣ, φ (y : K) * (χ y : ℂ) * r ^ KPCubicExpansion.valuationExponent K y
      ∂KPCubicHaar.multiplicativeHaar K dx) =
      (∑ j ∈ Finset.Ico nmin n₀, c j * r^j) +
      if unram then D * ((χ π : ℂ)*r)^n₀ / (1-(χ π : ℂ)*r) else 0 := by
  dsimp only
  let μ := KPCubicHaar.multiplicativeHaar K dx
  let c := fun j : ℤ => ∫ y : Kˣ in {y | KPCubicExpansion.valuationExponent K y = j},
    φ (y : K) * (χ y : ℂ) ∂μ
  let D := ((m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹) : ℝ) : ℂ) * φ 0
  let unram := ∀ u : ((valuation K).integer)ˣ, χ (KPRankOneCubicProjection.unitInclusion K u) = 1
  let b : ℂ := χ π
  have hb : b ≠ 0 := (χ π).ne_zero
  obtain ⟨hS, hint, hsum⟩ := twisted_shell_bounds K dx m hm hvol φ hφlc hφcs χ hχ r hr hrnorm nmin
  have hre := KPRankOneMellinShellReassembly.shell_reassembly μ
    (KPCubicExpansion.valuationExponent K) (fun y => φ (y : K)*(χ y : ℂ)) r nmin
    (fun y hy => by rw [hlower y hy, zero_mul]) hS hint hsum
  refine ⟨hre.1, ?_⟩
  have htailc (j : ℤ) (hj : n₀ ≤ j) : c j = (if unram then D else 0) * b^j := by
    have he : Set.EqOn (fun y : Kˣ => φ (y : K) * (χ y : ℂ))
        (fun y => φ 0 * (χ y : ℂ)) {y | KPCubicExpansion.valuationExponent K y = j} := by
      intro y hy
      change φ (y : K) * (χ y : ℂ) = φ 0 * (χ y : ℂ)
      rw [htail y (by change KPCubicExpansion.valuationExponent K y = j at hy; omega)]
    dsimp only [c]
    rw [setIntegral_congr_fun (shell_measure K dx m hm hvol j).1 he, integral_const_mul,
      shell_character_integral K dx m hm hvol π hπ χ j]
    change φ 0 * (if unram then _ else 0) = (if unram then D else 0) * b^j
    by_cases hu : unram
    · simp [hu, D, b]; ring
    · simp [hu]
  have hbr : b*r ≠ 0 := mul_ne_zero hb hr
  have hbrnorm : ‖b*r‖ < 1 := by rw [norm_mul, cubic_norm K χ hχ π, one_mul]; exact hrnorm
  have hgeom := KPRankOneMellinShellReassembly.finite_geometric_tail
    (fun j => c j * b^(-j)) (if unram then D else 0) (b*r) hbr hbrnorm nmin n₀ hle
    (fun j hj => by rw [htailc j hj, mul_assoc, ← zpow_add₀ hb]; simp)
  have hterm (j : ℤ) : c j * b^(-j) * (b*r)^j = c j * r^j := by
    rw [mul_zpow, ← mul_assoc, mul_assoc (c j), ← zpow_add₀ hb]
    simp
  simp_rw [hterm] at hgeom
  have heq := hre.2.unique hgeom
  change _ = (∑ j ∈ Finset.Ico nmin n₀, c j*r^j) +
    if unram then D*(b*r)^n₀/(1-b*r) else 0
  by_cases hu : unram
  · simpa [hu] using heq
  · simpa [hu] using heq

 def Regular {F : Type*} [Field F] (u : F) (r : RatFunc F) : Prop :=
  r.denom.eval u ≠ 0

private lemma regular_C {F : Type*} [Field F] (u c : F) : Regular u (RatFunc.C c) := by
  simp [Regular]
private lemma regular_X {F : Type*} [Field F] (u : F) : Regular u (RatFunc.X : RatFunc F) := by
  simp [Regular]
private lemma regular_add {F : Type*} [Field F] {u : F} {r s : RatFunc F}
    (hr : Regular u r) (hs : Regular u s) : Regular u (r+s) := by
  exact fun h => (mul_ne_zero hr hs) (by
    simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r s) h)
private lemma regular_mul {F : Type*} [Field F] {u : F} {r s : RatFunc F}
    (hr : Regular u r) (hs : Regular u s) : Regular u (r*s) := by
  exact fun h => (mul_ne_zero hr hs) (by
    simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r s) h)
private lemma regular_inv {F : Type*} [Field F] {u : F} {r : RatFunc F}
    (hr : Regular u r) (hv : RatFunc.eval (RingHom.id F) u r ≠ 0) : Regular u r⁻¹ := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hv
  intro h
  have hn := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd r) h
  apply hv
  simp [RatFunc.eval, Polynomial.eval₂_at_apply, hn]
private lemma eval_inv {F : Type*} [Field F] {u : F} {r : RatFunc F}
    (hr : Regular u r) (hv : RatFunc.eval (RingHom.id F) u r ≠ 0) :
    RatFunc.eval (RingHom.id F) u r⁻¹ = (RatFunc.eval (RingHom.id F) u r)⁻¹ := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hv
  have hm := RatFunc.eval_mul (f := RingHom.id F) (a := u) hr (regular_inv hr hv)
  rw [mul_inv_cancel₀ hr0, RatFunc.eval_one] at hm
  exact eq_inv_of_mul_eq_one_right hm.symm

 def Evaluates {F : Type*} [Field F] (u : F) (r : RatFunc F) (v : F) : Prop :=
  Regular u r ∧ RatFunc.eval (RingHom.id F) u r = v
private lemma Evaluates.const {F : Type*} [Field F] (u v : F) : Evaluates u (RatFunc.C v) v :=
  ⟨regular_C u v, by simp⟩
private lemma Evaluates.var {F : Type*} [Field F] (u : F) : Evaluates u RatFunc.X u :=
  ⟨regular_X u, by simp⟩
private lemma Evaluates.add {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r+s) (a+b) := by
  refine ⟨regular_add hr.1 hs.1, ?_⟩
  rw [RatFunc.eval_add (RingHom.id F) u hr.1 hs.1, hr.2, hs.2]
private lemma Evaluates.mul {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r*s) (a*b) := by
  refine ⟨regular_mul hr.1 hs.1, ?_⟩
  rw [RatFunc.eval_mul (RingHom.id F) u hr.1 hs.1, hr.2, hs.2]
private lemma Evaluates.neg {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) : Evaluates u (-r) (-a) := by
  simpa only [map_neg, map_one, neg_one_mul] using (Evaluates.const u (-1)).mul hr
private lemma Evaluates.sub {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r-s) (a-b) := by
  simpa only [sub_eq_add_neg] using hr.add hs.neg
private lemma Evaluates.inv {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (ha : a ≠ 0) : Evaluates u r⁻¹ a⁻¹ := by
  have hv : RatFunc.eval (RingHom.id F) u r ≠ 0 := hr.2 ▸ ha
  exact ⟨regular_inv hr.1 hv, by rw [eval_inv hr.1 hv, hr.2]⟩
private lemma Evaluates.div {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) (hb : b ≠ 0) : Evaluates u (r/s) (a/b) := by
  simpa only [div_eq_mul_inv] using hr.mul (hs.inv hb)
private lemma Evaluates.pow {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (n : ℕ) : Evaluates u (r^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using Evaluates.const u 1
  | succ n ih => simpa only [pow_succ] using ih.mul hr
private lemma Evaluates.zpow {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (ha : a ≠ 0) (n : ℤ) : Evaluates u (r^n) (a^n) := by
  cases n with
  | ofNat n => simpa using hr.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hr.pow (n+1)).inv (pow_ne_zero _ ha)
private lemma Evaluates.sum {F I : Type*} [Field F] {u : F} (s : Finset I)
    {r : I → RatFunc F} {a : I → F} (h : ∀ i ∈ s, Evaluates u (r i) (a i)) :
    Evaluates u (∑ i ∈ s, r i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using Evaluates.const u 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma exp_weight (ρ : ℂ) (y : Kˣ) :
    Complex.exp (ρ * (Real.log (KPCubicHaar.abs K (y : K)) : ℂ)) =
      Complex.exp (-ρ * (Real.log (KPCubicUnitIndices.residueCard K : ℝ) : ℂ)) ^
        KPCubicExpansion.valuationExponent K y := by
  rw [KPRankOneUnramifiedBetaShells.abs_eq_q_neg_valuation K y, Real.log_zpow,
    Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_neg, ← Complex.exp_int_mul]
  congr 1
  ring

private lemma exp_ratio_norm (ρ : ℂ) (hρ : 0 < ρ.re) :
    ‖Complex.exp (-ρ * (Real.log (KPCubicUnitIndices.residueCard K : ℝ) : ℂ))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hq : (1 : ℝ) < KPCubicUnitIndices.residueCard K := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (KPCubicUnitIndices.two_le_residueCard K))
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hρ) (Real.log_pos hq)

private lemma character_eq_one (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (χ : Kˣ →ₜ* ℂˣ)
    (hu : ∀ u : ((valuation K).integer)ˣ, χ (KPRankOneCubicProjection.unitInclusion K u) = 1)
    (hb : (χ π : ℂ) = 1) : χ = 1 := by
  have hb' : χ π = 1 := Units.ext hb
  ext y
  obtain ⟨j,u,hy⟩ := RegulatedResidue.uniformizer_unit_decomposition K π hπ y
  rw [hy, map_mul, map_zpow]
  change (↑(χ π ^ j * χ (KPRankOneCubicProjection.unitInclusion K u)) : ℂ) = _
  simp [hb', hu u]

private lemma laurent_eval (a : ℤ →₀ ℂ) (Q : ℂ) (hQ : Q ≠ 0) :
    Evaluates Q (∑ n ∈ a.support, RatFunc.C (a n) * (RatFunc.X : RatFunc ℂ)^n)
      (∑ n ∈ a.support, a n * Q^n) :=
  Evaluates.sum a.support (fun n _ => (Evaluates.const Q (a n)).mul ((Evaluates.var Q).zpow hQ n))

private lemma rational_eval (a : ℤ →₀ ℂ) (D b Q : ℂ) (n₀ : ℤ) (unram : Prop)
    (hb : b ≠ 0) (hQ : Q ≠ 0) (hden : 1-b*Q ≠ 0) :
    Evaluates Q ((∑ n ∈ a.support, RatFunc.C (a n) * (RatFunc.X : RatFunc ℂ)^n) +
      if unram then RatFunc.C D * (RatFunc.C b*RatFunc.X)^n₀ / (1-RatFunc.C b*RatFunc.X) else 0)
      ((∑ n ∈ a.support, a n*Q^n) + if unram then D*(b*Q)^n₀/(1-b*Q) else 0) := by
  have hL := laurent_eval a Q hQ
  by_cases hu : unram
  · simp only [hu, ite_eq_left]
    simpa only [map_one] using hL.add (((Evaluates.const Q D).mul
      (((Evaluates.const Q b).mul (Evaluates.var Q)).zpow (mul_ne_zero hb hQ) n₀)).div
      ((Evaluates.const Q 1).sub ((Evaluates.const Q b).mul (Evaluates.var Q))) hden)
  · simpa [hu] using hL

private lemma rational_residue_trivial (a : ℤ →₀ ℂ) (D : ℂ) (n₀ : ℤ) :
    Evaluates 1 ((1-RatFunc.X)*((∑ n ∈ a.support, RatFunc.C (a n) * (RatFunc.X : RatFunc ℂ)^n) +
      RatFunc.C D * RatFunc.X^n₀/(1-RatFunc.X))) D := by
  have hn : (1-RatFunc.X : RatFunc ℂ) ≠ 0 := by
    intro h
    have he := congrArg (RatFunc.eval (RingHom.id ℂ) 0) h
    have hv : RatFunc.eval (RingHom.id ℂ) 0 (1-RatFunc.X) = 1-0 := by
      simpa only [map_one] using ((Evaluates.const (0:ℂ) 1).sub (Evaluates.var 0)).2
    rw [hv] at he
    simp at he
  have he : (1-RatFunc.X)*((∑ n ∈ a.support, RatFunc.C (a n) * (RatFunc.X : RatFunc ℂ)^n) +
      RatFunc.C D * RatFunc.X^n₀/(1-RatFunc.X)) =
      (1-RatFunc.X)*(∑ n ∈ a.support, RatFunc.C (a n) * (RatFunc.X : RatFunc ℂ)^n) +
      RatFunc.C D * RatFunc.X^n₀ := by field_simp
  rw [he]
  have h := (((Evaluates.const (1:ℂ) 1).sub (Evaluates.var 1)).mul
    (laurent_eval a 1 one_ne_zero)).add
    ((Evaluates.const 1 D).mul ((Evaluates.var 1).zpow one_ne_zero n₀))
  simpa using h

end Generic
end TwistedMellinProof
variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
local instance twistedMellinValuativeRel : ValuativeRel (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance twistedMellinLocalField : IsNonarchimedeanLocalField (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
local instance twistedMellinMeasurableSpace : MeasurableSpace (q.adicCompletion F) := borel (q.adicCompletion F)
local instance twistedMellinBorelSpace : BorelSpace (q.adicCompletion F) := ⟨rfl⟩

theorem actual_twisted_profile_geometric_tail
    (dx : Measure (q.adicCompletion F)) [dx.IsAddHaarMeasure]
    (π : (q.adicCompletion F)ˣ)
    (hπ : valuation (q.adicCompletion F) (π : q.adicCompletion F) = uniformizer (q.adicCompletion F))
    (χ : (q.adicCompletion F)ˣ →ₜ* ℂˣ) (hχ : ∀ x, χ x ^ 3 = 1)
    (φ : q.adicCompletion F → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    let K := q.adicCompletion F
    let A : ℂ := (CubicUnitCharacters.residueCard K : ℂ)⁻¹
    let m : ℂ := (KPRankOneRamifiedBeta.m K dx : ℂ)
    let unram : Prop := ∀ u : (𝒪[K])ˣ, χ (KPRankOneCubicProjection.unitInclusion K u) = 1
    ∃ (n₀ : ℤ) (a : ℤ →₀ ℂ),
      let M : RatFunc ℂ := (∑ n ∈ a.support, RatFunc.C (a n) * (RatFunc.X : RatFunc ℂ)^n) +
        if unram then RatFunc.C (m*(1-A)*φ 0) * (RatFunc.C (χ π : ℂ)*RatFunc.X)^n₀ /
          (1-RatFunc.C (χ π : ℂ)*RatFunc.X) else 0
      (∀ (ρ : ℂ), 0 < ρ.re →
        let Q := Complex.exp (-ρ * (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
        Integrable (fun x : Kˣ => φ (x : K) * (χ x : ℂ) *
          Complex.exp (ρ * (Real.log (KPCubicHaar.abs K (x : K)) : ℂ)))
          (KPCubicHaar.multiplicativeHaar K dx) ∧
        (∫ x : Kˣ, φ (x : K) * (χ x : ℂ) *
          Complex.exp (ρ * (Real.log (KPCubicHaar.abs K (x : K)) : ℂ))
          ∂KPCubicHaar.multiplicativeHaar K dx) =
          (∑ n ∈ a.support, a n * Q^n) +
            if unram then m*(1-A)*φ 0 * ((χ π : ℂ)*Q)^n₀ / (1-(χ π : ℂ)*Q) else 0) ∧
      (∀ (ρ : ℂ), 0 < ρ.re →
        let Q := Complex.exp (-ρ * (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
        M.denom.eval Q ≠ 0 ∧
        (∫ x : Kˣ, φ (x : K) * (χ x : ℂ) *
          Complex.exp (ρ * (Real.log (KPCubicHaar.abs K (x : K)) : ℂ))
          ∂KPCubicHaar.multiplicativeHaar K dx) = RatFunc.eval (RingHom.id ℂ) Q M) ∧
      (((1-RatFunc.X)*M).denom.eval (1 : ℂ) ≠ 0) ∧
      (RatFunc.eval (RingHom.id ℂ) 1 ((1-RatFunc.X)*M) =
        if χ = 1 then m*(1-A)*φ 0 else 0) ∧
      (χ ≠ 1 → M.denom.eval (1 : ℂ) ≠ 0) := by
  let K := q.adicCompletion F
  let μ := KPCubicHaar.multiplicativeHaar K dx
  let mR := KPRankOneRamifiedBeta.m K dx
  have hcpt : IsCompact ((valuation K).integer : Set K) :=
    IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hop : IsOpen ((valuation K).integer : Set K) := (valuation K).isOpen_integer
  have hpos : 0 < dx ((valuation K).integer : Set K) := hop.measure_pos (μ := dx) ⟨0, by simp⟩
  have hm : 0 < mR := ENNReal.toReal_pos hpos.ne' hcpt.measure_lt_top.ne
  have hvol : dx ((valuation K).integer : Set K) = ENNReal.ofReal mR :=
    (ENNReal.ofReal_toReal hcpt.measure_lt_top.ne).symm
  let A : ℂ := (CubicUnitCharacters.residueCard K : ℂ)⁻¹
  let D : ℂ := (mR : ℂ)*(1-A)*φ 0
  let b : ℂ := χ π
  let unram := ∀ u : ((valuation K).integer)ˣ, χ (KPRankOneCubicProjection.unitInclusion K u) = 1
  have hb : b ≠ 0 := (χ π).ne_zero
  have hD : ((mR*(1-(KPCubicUnitIndices.residueCard K : ℝ)⁻¹) : ℝ) : ℂ)*φ 0 = D := by
    change ((mR*(1-(CubicUnitCharacters.residueCard K : ℝ)⁻¹) : ℝ) : ℂ)*φ 0 = D
    simp [D, A, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv]
  obtain ⟨nmin,n₀,hle,hlower,htail,_⟩ :=
    KPRankOneTestFunctionMellinPole.exists_cutoffs K φ hφ hcφ π hπ
  let c := fun j : ℤ => ∫ y : Kˣ in {y | KPCubicExpansion.valuationExponent K y = j},
    φ (y : K)*(χ y : ℂ) ∂μ
  let I := Finset.Ico nmin n₀
  let a : ℤ →₀ ℂ := Finsupp.onFinset I (fun j => if j ∈ I then c j else 0)
    (fun j hj => by by_contra h; simp [h] at hj)
  have ha (j : ℤ) (hj : j ∈ I) : a j = c j := by simp [a, hj]
  have hasum (Q : ℂ) : (∑ n ∈ a.support, a n * Q^n) = ∑ n ∈ I, c n*Q^n := by
    change a.sum (fun n v => v*Q^n) = _
    rw [Finsupp.sum_onFinset]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [hn]
    · intro n hn; simp
  refine ⟨n₀,a,?_⟩
  let L : RatFunc ℂ := ∑ n ∈ a.support, RatFunc.C (a n) * (RatFunc.X : RatFunc ℂ)^n
  let M : RatFunc ℂ := L + if unram then
    RatFunc.C D * (RatFunc.C b*RatFunc.X)^n₀/(1-RatFunc.C b*RatFunc.X) else 0
  change (∀ ρ : ℂ, 0 < ρ.re → _) ∧ (∀ ρ : ℂ, 0 < ρ.re → _) ∧
    ((1-RatFunc.X)*M).denom.eval 1 ≠ 0 ∧
    RatFunc.eval (RingHom.id ℂ) 1 ((1-RatFunc.X)*M) = (if χ=1 then D else 0) ∧
    (χ≠1 → M.denom.eval 1 ≠ 0)
  have initial (ρ : ℂ) (hρ : 0 < ρ.re) :
      let Q := Complex.exp (-ρ*(Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
      Integrable (fun x : Kˣ => φ (x : K)*(χ x : ℂ)*
        Complex.exp (ρ*(Real.log (KPCubicHaar.abs K (x : K)) : ℂ))) μ ∧
      (∫ x : Kˣ, φ (x : K)*(χ x : ℂ)*
        Complex.exp (ρ*(Real.log (KPCubicHaar.abs K (x : K)) : ℂ)) ∂μ) =
      (∑ n ∈ a.support, a n*Q^n) + if unram then D*(b*Q)^n₀/(1-b*Q) else 0 := by
    dsimp only
    let Q := Complex.exp (-ρ*(Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
    have hi := TwistedMellinProof.twisted_series K dx mR hm hvol π hπ φ hφ hcφ χ hχ
      nmin n₀ hle hlower htail Q (Complex.exp_ne_zero _) (TwistedMellinProof.exp_ratio_norm K ρ hρ)
    simp only [hD] at hi
    simp_rw [TwistedMellinProof.exp_weight K]
    rw [hasum Q]
    exact hi
  have eval_initial (ρ : ℂ) (hρ : 0 < ρ.re) :
      let Q := Complex.exp (-ρ*(Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
      M.denom.eval Q ≠ 0 ∧
      (∫ x : Kˣ, φ (x : K)*(χ x : ℂ)*
        Complex.exp (ρ*(Real.log (KPCubicHaar.abs K (x : K)) : ℂ)) ∂μ) =
        RatFunc.eval (RingHom.id ℂ) Q M := by
    dsimp only
    let Q := Complex.exp (-ρ*(Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
    have hn : ‖b*Q‖ < 1 := by
      rw [norm_mul, TwistedMellinProof.cubic_norm K χ hχ π, one_mul]
      exact TwistedMellinProof.exp_ratio_norm K ρ hρ
    have hd : 1-b*Q ≠ 0 := sub_ne_zero.mpr (fun he => by rw [← he, norm_one] at hn; exact lt_irrefl _ hn)
    have he := TwistedMellinProof.rational_eval a D b Q n₀ unram hb (Complex.exp_ne_zero _) hd
    exact ⟨he.1,(initial ρ hρ).2.trans he.2.symm⟩
  refine ⟨initial,eval_initial,?_⟩
  by_cases hχ1 : χ = 1
  · have hu : unram := by intro u; simp [hχ1]
    have hb1 : b = 1 := by simp [b,hχ1]
    have hM : M = L + RatFunc.C D * RatFunc.X^n₀/(1-RatFunc.X) := by
      simp [M,hu,hb1]
    have he := TwistedMellinProof.rational_residue_trivial a D n₀
    rw [hM]
    exact ⟨he.1,by simpa [hχ1] using he.2,fun hn => (hn hχ1).elim⟩
  · have he : TwistedMellinProof.Evaluates 1 M
        ((∑ n ∈ a.support, a n*(1:ℂ)^n) + if unram then D*b^n₀/(1-b) else 0) := by
      by_cases hu : unram
      · have hb1 : b ≠ 1 := fun h => hχ1 (TwistedMellinProof.character_eq_one K π hπ χ hu h)
        simpa only [mul_one] using TwistedMellinProof.rational_eval a D b 1 n₀ unram hb one_ne_zero
          (by simpa only [mul_one] using sub_ne_zero.mpr (Ne.symm hb1))
      · simpa [M,hu] using TwistedMellinProof.laurent_eval a 1 one_ne_zero
    have hp := ((TwistedMellinProof.Evaluates.const (1:ℂ) 1).sub
      (TwistedMellinProof.Evaluates.var 1)).mul he
    exact ⟨by simpa only [map_one, TwistedMellinProof.Regular] using hp.1,
      by simpa [map_one,hχ1] using hp.2,fun _ => he.1⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TameTransposeResidueNormalization
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralCoefficients
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

abbrev Residue := IsLocalRing.ResidueField (KPTameCompact.O F q)

def HasPiFirstOrientation (π : (LocalField F q)ˣ)
    (κ : MulChar (Residue F q) ℂ) : Prop :=
  ∀ u : (KPTameCompact.O F q)ˣ,
    κ (IsLocalRing.residue (KPTameCompact.O F q) (u : KPTameCompact.O F q)) =
      (ordinaryIota F ζ hζ
        (KPHilbert.B3 F ζ hζ (Sum.inr q) π
          (KPTameCompact.unitInclusion F q u)) : ℂ)

def HasConductorOneResidue (π : (LocalField F q)ˣ)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (ψbar : AddChar (Residue F q) ℂ) : Prop :=
  ψbar ≠ 1 ∧ ∀ u : KPTameCompact.O F q,
    ψbar (IsLocalRing.residue (KPTameCompact.O F q) u) =
      (ψ (Multiplicative.ofAdd ((u : LocalField F q) / (π : LocalField F q))) : ℂ)

section ScalarArrays
variable {k : Type*} [Field k] [Fintype k]

def g (κ : MulChar k ℂ) (ψbar : AddChar k ℂ) (j : ZMod 3) : ℂ :=
  KPTameGauss.cubicGaussSum κ ψbar j

end ScalarArrays

variable (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

theorem B_powers (π : (LocalField F q)ˣ) (a b : ℤ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (π ^ a) (π ^ b) = 1 := by
  exact KPTameLiteralNormalizationAtomic.DiagonalArithmetic.uniformizer_hilbert_powers
    F ζ hζ q π a b

include S in
theorem diagonal_scalar (π : (LocalField F q)ˣ) (a b : ℤ) :
    diagonalLift F ζ hζ q π (a,b) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (π ^ (a-b)) := by
  exact KPTameLiteralNormalizationAtomic.DiagonalArithmetic.diagonal_lift_scalar
    F ζ hζ q S π a b

def IsNormalizedTameExtension : Prop :=
  ∀ (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
    (u : (KPTameCompact.O F q)ˣ) (y : (LocalField F q)ˣ),
    (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) →
    (P.ωL h : ℂ) = (ordinaryIota F ζ hζ e : ℂ) *
      normPower (LocalField F q) (y ^ 3) (1 / 6)

private theorem abs_zpow (π : (LocalField F q)ˣ) (n : ℤ) :
    localAbs (LocalField F q) (π ^ n) = localAbs (LocalField F q) π ^ n := by
  let R : (LocalField F q)ˣ →* ℝ :=
    { toFun := localAbs (LocalField F q)
      map_one' := localAbs_one _
      map_mul' := localAbs_mul _ }
  exact map_zpow R π n

include S P hP in
private theorem cube_chi (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (n : ℤ) :
    ∃ h : HL F ζ hζ q S P,
      (h.val : actualTorus F ζ hζ q) = S.borel.cubeLift (π ^ (-n)) ∧
      chiH F ζ hζ q S P hP .minus h =
        (residueCardinality (LocalField F q) : ℂ) ^ n := by
  have hc : (S.borel.cubeLift (π ^ (-n)) : actualTorus F ζ hζ q) ∈ HL F ζ hζ q S P := by
    rw [HL, Subgroup.mem_comap]
    have he : S.heisenberg.π (S.borel.cubeLift (π ^ (-n))) = 1 := by
      exact (show (S.borel.cubeLift (π ^ (-n)) : actualTorus F ζ hζ q) ∈ S.heisenberg.π.ker by
        rw [S.heisenberg.quotient_kernel]; exact (S.borel.cubeLift _).property)
    rw [he]; exact P.L.one_mem
  let h : HL F ζ hζ q S P := ⟨S.borel.cubeLift (π ^ (-n)), hc⟩
  refine ⟨h, rfl, ?_⟩
  have hw : (weylHL F ζ hζ q S P hP h : actualTorus F ζ hζ q) =
      S.borel.cubeLift ((π ^ (-n))⁻¹) := by
    change S.borel.weyl (S.borel.cubeLift (π ^ (-n))) = _
    rw [← S.borel.weylCenter_coe]
    exact congrArg Subtype.val (S.borel.weyl_cube (π ^ (-n)))
  have hh := P.extends_center (weylHL F ζ hζ q S P hP h)
    (hw ▸ (S.borel.cubeLift ((π ^ (-n))⁻¹)).property)
  rw [chiH, hh]
  have he : (⟨(weylHL F ζ hζ q S P hP h : actualTorus F ζ hζ q),
    hw ▸ (S.borel.cubeLift ((π ^ (-n))⁻¹)).property⟩ : S.heisenberg.C) =
      S.borel.cubeLift ((π ^ (-n))⁻¹) := Subtype.ext hw
  rw [he, S.borel.exceptional_cube]
  change normPower (LocalField F q) (((π ^ (-n))⁻¹) ^ 3) (1/6) *
    normPower (LocalField F q) (S.borel.coordinate (S.borel.cubeLift (π ^ (-n)))) (1/2) = _
  rw [S.borel.cube_coordinate]
  have hp : localAbs (LocalField F q) π = (residueCardinality (LocalField F q) : ℝ)⁻¹ := by
    simp [localAbs, hπ, Real.rpow_neg_one]
  have hQ : 0 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast Nat.card_pos
  simp only [normPower, ← zpow_neg, neg_neg, ← zpow_natCast, ← zpow_mul, abs_zpow,
    hp, inv_zpow, Real.log_inv, Real.log_zpow, ← Complex.exp_add]
  push_cast
  conv_lhs => arg 1; ring_nf
  rw [Complex.exp_int_mul, Complex.exp_log]
  exact_mod_cast (ne_of_gt hQ)

theorem actual_minus_transports
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∀ i : Fin 3, ∃ h : HL F ζ hζ q S P,
      diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1) =
        (S.borel.torus h : ActualCover F ζ hζ q) *
          eta F ζ hζ q π ⟨(1 - (i.val : ZMod 3)).val, ZMod.val_lt _⟩ ∧
      chiH F ζ hζ q S P hP .minus h =
        (residueCardinality (LocalField F q) : ℂ) ^ transportExponent i := by
  intro i
  obtain ⟨h, hh, hchi⟩ := cube_chi F ζ hζ q S P hP π hπ (transportExponent i)
  refine ⟨h, ?_, hchi⟩
  rw [S.torus_full, hh, S.cube_actual, eta, diagonal_scalar F ζ hζ q S]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast,
    KPPGLLocalCover.A_mul, B_powers, one_pow, map_one, one_mul, ← zpow_add]
  congr 1
  congr 1
  fin_cases i <;> norm_num [transportExponent, ZMod.val_one]

end DedekindZetaZeroFree.KPTameTransposeLiteralCoefficients

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.TameInverseRootOuterIntegral
section









noncomputable section
namespace DedekindZetaZeroFree.TameInverseRootValueAudit
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPTameTransposeLiteralCoefficients KPTameTransposeUnitNumeratorSteps
open _root_.DedekindZetaZeroFree.TameInverseRootValueAudit renaming eventual_actual_inverse_root_endpoint → eventual_actual_inverse_root_endpoint

open _root_.DedekindZetaZeroFree.KPTameTransposeLiteralShell renaming measurable_integerUnitShell → measurable_integerUnitShell

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem ordinary_plus_phase_power
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (e : rootsOfUnity 3 F) (i : Fin 3) :
    (ordinaryIota F ζ hζ (e ^ ((i.val : ℤ) + 1)) : ℂ) =
      (ordinaryIota F ζ hζ e : ℂ) ^ (((i.val : ZMod 3) + 1).val) := by
  have h3 : e ^ 3 = 1 := by
    apply Subtype.ext
    exact e.property
  have he : e ^ ((i.val : ℤ) + 1) = e ^ (((i.val : ZMod 3) + 1).val) := by
    rw [zpow_eq_zpow_emod' _ h3]
    fin_cases i <;> norm_num [ZMod.val]
  rw [he, map_pow, Units.val_pow_eq_pow_val]

theorem eventual_actual_inverse_root_outer_gauss
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : KPTameTransposeLiteral.RawNormalizedExtension F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    [Fintype (Residue F q)]
    (κ : MulChar (Residue F q) ℂ) (hκ : HasPiFirstOrientation F ζ hζ q π κ)
    (ψbar : AddChar (Residue F q) ℂ) (hbar : HasConductorOneResidue F q π ψ ψbar) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin 3,
      ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m f →
      (∫ u in KPTameGauss.integerUnitShell (LocalField F q),
        ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
          ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f)).val
            (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-u / π))).val 1 *
                (ψ (Multiplicative.ofAdd (u / π)) : ℂ) ∂μ) =
        (rootMass F ζ hζ q μ m : ℂ) *
          (residueCardinality (LocalField F q) : ℂ) ^ (-(i.val : ℤ) - 3) *
            g κ ψbar ((i.val : ZMod 3) + 1) := by
  obtain ⟨M, hM⟩ := eventual_actual_inverse_root_endpoint F ζ hζ q S P μ hμ
    hP htame hnormalized π hπ
  obtain ⟨p, hpirr, hp⟩ := KPTameTransposeLiteral.uniformizer_integer_irreducible F q π hπ
  refine ⟨M, ?_⟩
  intro m hm i f hf
  let c : ℂ := (rootMass F ζ hζ q μ m : ℂ) *
    (residueCardinality (LocalField F q) : ℂ) ^ (-(i.val : ℤ) - 2)
  have hpoint : ∀ u ∈ KPTameGauss.integerUnitShell (LocalField F q),
      ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
          ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f)).val
            (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-u / π))).val 1 *
                (ψ (Multiplicative.ofAdd (u / π)) : ℂ) =
      c * KPTameGauss.residueShellIntegrand κ
        (AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp ψ)) p
          ((i.val : ZMod 3) + 1) u := by
    rintro x ⟨u, hu, hunit⟩
    obtain ⟨U, hU⟩ := hunit
    have hx : x = (KPTameCompact.unitInclusion F q U : LocalField F q) := by
      exact hu.symm.trans (congrArg (fun z : KPTameCompact.O F q => (z : LocalField F q)) hU.symm)
    rw [hx, (hM m hm i f hf U).2]
    rw [KPTameTransposeLiteralShell.residueShellIntegrand_eq_tame_phase
      F ζ hζ q π ψ κ hκ p hp ((i.val : ZMod 3) + 1) U,
      ordinary_plus_phase_power F ζ hζ _ i]
    dsimp [c]
    ring
  rw [setIntegral_congr_fun (measurable_integerUnitShell F q) hpoint, integral_const_mul]
  rw [KPTameTransposeLiteral.actual_residue_unit_haar_integral F q μ hμ p hpirr ψ hψ
    κ ψbar (by simpa only [hp] using hbar.2) ((i.val : ZMod 3) + 1)]
  have hQ : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Residue F q)).ne'
  have hexp : -(i.val : ℤ) - 3 = (-(i.val : ℤ) - 2) + (-1) := by omega
  rw [hexp, zpow_add₀ hQ, zpow_neg_one]
  dsimp [c, g]
  ring

end DedekindZetaZeroFree.TameInverseRootValueAudit

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.DiagonalCharacterTransport
section









noncomputable section
open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.RawTransport
private theorem scalar_on_ball (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (χ : AddChar (v.adicCompletion F) Circle)
    (hc : Continuous χ) (n : ℤ) :
    ∃ y : v.adicCompletion F, ∀ x ∈ finiteCompletionBall F v n,
      χ x = localFiniteCharacter F v (x * y) := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  letI := localNormalizedHaar_isAddHaarMeasure F v
  let U := finiteCompletionBall F v n
  let f : v.adicCompletion F → ℂ := fun x => (χ x : ℂ) * localCosetIndicator F v 0 U x
  have hχlc : IsLocallyConstant χ := by
    obtain ⟨r, hr, hb⟩ := KPFiniteLocal.character_trivial_near_zero χ hc
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have h := hb (y-x) (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
    rwa [AddChar.map_sub_eq_div, div_eq_one] at h
  have hf : f ∈ localSchwartz F v := by
    have hi := localCosetIndicator_mem_localSchwartz F v U
      (isCompact_finiteCompletionBall F v n) (isOpen_finiteCompletionBall F v n) 0
    exact ⟨(hχlc.comp (fun z : Circle => (z : ℂ))).mul hi.1, hi.2.mul_left⟩
  have hn : ∃ y, localFourierIntegral F v f y ≠ 0 := by
    by_contra h
    have hz : localFourierIntegral F v f = 0 := by
      ext y
      simpa using (not_exists.mp h y)
    have h := congrFun (localInverseFourierIntegral_fourierIntegral F v f hf) 0
    rw [hz] at h
    simp [localInverseFourierIntegral, localFourierIntegral_apply, f, U,
      localCosetIndicator_apply] at h
  obtain ⟨y, hy⟩ := hn
  let δ : AddChar (v.adicCompletion F) Circle :=
    χ * (localFiniteCharacter F v).mulShift (-y)
  have hδ : Continuous δ := hc.mul ((continuous_localFiniteCharacter F v).comp
    (continuous_const.mul continuous_id))
  have heq : localFourierIntegral F v f y =
      ∫ x in (U : Set (v.adicCompletion F)), (δ x : ℂ) ∂localNormalizedHaar F v := by
    rw [localFourierIntegral_apply, ← integral_indicator (isCompact_finiteCompletionBall F v n).measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ finiteCompletionBall F v n
    · simp [f, U, localCosetIndicator_apply, hx, Set.indicator_of_mem,
        δ, AddChar.mulShift_apply, mul_comm, mul_assoc]
      exact hx
    · simp [f, U, localCosetIndicator_apply, hx, Set.indicator_of_notMem]
      exact lt_of_not_ge hx
  rw [heq, (compactSubgroup_character_integral (localNormalizedHaar F v) U
    (isCompact_finiteCompletionBall F v n) δ hδ).2] at hy
  have ht : ∀ x ∈ U, δ x = 1 := by
    by_contra h
    simp [h] at hy
  refine ⟨y, fun x hx => ?_⟩
  have h := ht x hx
  change χ x * localFiniteCharacter F v (-y * x) = 1 at h
  have ha : -y * x = -(x * y) := by ring
  rw [ha, AddChar.map_neg_eq_inv, mul_inv_eq_one] at h
  exact h
theorem scalar_global (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (χ : AddChar (v.adicCompletion F) Circle)
    (hc : Continuous χ) :
    ∃ y : v.adicCompletion F, ∀ x, χ x = localFiniteCharacter F v (x * y) := by
  obtain ⟨r, hr, hb⟩ := KPFiniteLocal.character_trivial_near_zero χ hc
  obtain ⟨m, _, hm⟩ := (finiteCompletionBall_hasBasis_nhds F v 0).mem_iff.mp
    (Metric.ball_mem_nhds (0 : v.adicCompletion F) hr)
  have hk : ∀ x ∈ finiteCompletionBall F v m, χ x = 1 := by
    intro x hx
    apply hb
    simpa only [Metric.mem_ball, dist_zero_right] using hm (by simpa using hx)
  let S : ℕ → Set (v.adicCompletion F) := fun n =>
    {y | ∀ x ∈ finiteCompletionBall F v (m - n), χ x = localFiniteCharacter F v (x * y)}
  have hscl (n : ℕ) : IsClosed (S n) := by
    have heq : S n = ⋂ x : finiteCompletionBall F v (m - n),
        {y | χ x.val = localFiniteCharacter F v (x.val * y)} := by
      ext y
      simp only [S, Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun h x => h x x.property, fun h x hx => h ⟨x, hx⟩⟩
    rw [heq]
    apply isClosed_iInter
    intro x
    exact isClosed_eq continuous_const ((continuous_localFiniteCharacter F v).comp
      (continuous_const.mul continuous_id))
  have hsne (n : ℕ) : (S n).Nonempty := scalar_on_ball F v χ hc (m-n)
  have hs0 : S 0 = (localFiniteAnnihilator F v (finiteCompletionBall F v m) : Set _) := by
    ext y
    simp only [S, Nat.cast_zero, sub_zero, Set.mem_setOf_eq, SetLike.mem_coe,
      mem_localFiniteAnnihilator]
    exact ⟨fun h x hx => (h x hx).symm.trans (hk x hx),
      fun h x hx => (hk x hx).trans (h x hx).symm⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (by
      intro n y hy x hx
      exact hy x ((finiteCompletionBall_le_iff F v _ _).mpr (by omega) hx))
    hsne (by
      rw [hs0]
      exact isCompact_localFiniteAnnihilator F v _
        (isCompact_finiteCompletionBall F v m) (isOpen_finiteCompletionBall F v m)) hscl
  refine ⟨y, fun x => ?_⟩
  have hu : x ∈ ⋃ n : ℕ, (finiteCompletionBall F v (-(n : ℤ)) : Set _) := by
    rw [iUnion_finiteCompletionBall_neg_nat]
    trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
  exact (Set.mem_iInter.mp hy (n + m.toNat)) x
    ((finiteCompletionBall_le_iff F v _ _).mpr (by omega) hn)

theorem conjugation_quotient
    {G N V : Type*} [Group G] [Group N] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (n : N →* G) (ψ η : N →* ℂˣ)
    (s : N ≃* N) (g : G)
    (hc : ∀ x, g * n x = n (s x) * g)
    (hψ : ∀ x, ψ x = η (s x)) :
    Nonempty (RootCoinvariants ρ n ψ ≃ₗ[ℂ] RootCoinvariants ρ n η) := by
  let α := rootTwistedRepresentation ρ n ψ
  let β := rootTwistedRepresentation ρ n η
  have hf (x : N) (v : V) : ρ g (α x v) = β (s x) (ρ g v) := by
    dsimp [α, β, rootTwistedRepresentation]
    rw [map_smul, hψ x]
    congr 1
    change ((ρ g * ρ (n x)) v) = ((ρ (n (s x)) * ρ g) v)
    rw [← map_mul, ← map_mul, hc]
  have hi (x : N) (v : V) : ρ g⁻¹ (β x v) = α (s.symm x) (ρ g⁻¹ v) := by
    apply (Representation.apply_bijective ρ g).injective
    change ρ g (ρ g⁻¹ (β x v)) = ρ g (α (s.symm x) (ρ g⁻¹ v))
    rw [hf, s.apply_symm_apply]
    simp [← Module.End.mul_apply, ← mul_assoc, ← map_mul, α, β]
  let f : α.Coinvariants →ₗ[ℂ] β.Coinvariants :=
    Representation.Coinvariants.lift α
      ((Representation.Coinvariants.mk β).comp (ρ g)) (by
        intro x
        ext v
        simp only [LinearMap.comp_apply, hf, Representation.Coinvariants.mk_self_apply])
  let i : β.Coinvariants →ₗ[ℂ] α.Coinvariants :=
    Representation.Coinvariants.lift β
      ((Representation.Coinvariants.mk α).comp (ρ g⁻¹)) (by
        intro x
        ext v
        simp only [LinearMap.comp_apply, hi, Representation.Coinvariants.mk_self_apply])
  refine ⟨{ f with invFun := i, left_inv := ?_, right_inv := ?_ }⟩
  · intro v
    induction v using Representation.Coinvariants.induction_on with
    | h v =>
      change Representation.Coinvariants.mk α (ρ g⁻¹ (ρ g v)) = _
      simp [← Module.End.mul_apply, ← mul_assoc, ← map_mul, α, β]
  · intro v
    induction v using Representation.Coinvariants.induction_on with
    | h v =>
      change Representation.Coinvariants.mk β (ρ g (ρ g⁻¹ v)) = _
      simp [← Module.End.mul_apply, ← mul_assoc, ← map_mul, α, β]

theorem character_scalar (F : Type) [Field F] [NumberField F]
    (q : HeightOneSpectrum (𝓞 F)) (χ : AddChar (q.adicCompletion F) ℂˣ)
    (hc : Continuous χ) (hne : χ ≠ 1) :
    ∃ a : (q.adicCompletion F)ˣ, ∀ x,
      χ x = Circle.toUnits (localFiniteCharacter F q ((a : q.adicCompletion F) * x)) := by
  let χC := KPJacquetCharacter.circleCharacter F q χ hc
  obtain ⟨a, ha⟩ := scalar_global F q χC
    (KPJacquetCharacter.continuous_circleCharacter F q χ hc)
  have hphase (x : q.adicCompletion F) :
      χ x = Circle.toUnits (localFiniteCharacter F q (x * a)) := by
    apply Units.ext
    exact congrArg (fun z : Circle => (z : ℂ)) (ha x)
  have hane : a ≠ 0 := by
    intro hz
    apply hne
    ext x
    simp [hphase, hz]
  refine ⟨Units.mk0 a hane, fun x => ?_⟩
  change χ x = Circle.toUnits (localFiniteCharacter F q (a * x))
  simpa only [mul_comm] using hphase x

theorem actual_character_quotient
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : HeightOneSpectrum (𝓞 F))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ q) V)
    (χ : AddChar (q.adicCompletion F) ℂˣ) (hc : Continuous χ) (hne : χ ≠ 1) :
    Nonempty (RootCoinvariants ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
      χ.toMonoidHom ≃ₗ[ℂ]
      RootCoinvariants ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
        (KPKirillovProjectorGerms.frequencyCharacter F q 1)) := by
  obtain ⟨u, hu⟩ := character_scalar F q χ hc hne
  let a : q.adicCompletion F := u
  have hane : a ≠ 0 := u.ne_zero
  let s : Multiplicative (q.adicCompletion F) ≃* Multiplicative (q.adicCompletion F) :=
    { toFun := fun x => Multiplicative.ofAdd (a * Multiplicative.toAdd x)
      invFun := fun x => Multiplicative.ofAdd (a⁻¹ * Multiplicative.toAdd x)
      left_inv := by intro x; simp [← mul_assoc, hane]
      right_inv := by intro x; simp [← mul_assoc, hane]
      map_mul' := by
        intro x y
        change Multiplicative.ofAdd (a * (x.toAdd + y.toAdd)) = _
        simp [mul_add] }
  have hconj (x : Multiplicative (q.adicCompletion F)) :
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) u *
        KPLocalSmoothRepresentation.upperRoot F ζ hζ q x =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ q (s x) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) u := by
    have h := congrArg (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q))
      (KPCorrectedBruhatLifts.upper_diagonal F ζ hζ (Sum.inr q) (a * x.toAdd) u)
    simp only [map_mul] at h
    change KPPGLLocalCover.A F ζ hζ (Sum.inr q) u * KPPGLLocalCover.N F ζ hζ (Sum.inr q) x.toAdd =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) (a * x.toAdd) * KPPGLLocalCover.A F ζ hζ (Sum.inr q) u
    simpa [KPPGLLocalCover.N, KPPGLLocalCover.A, a, mul_div_cancel_left₀ _ u.ne_zero] using h.symm
  exact conjugation_quotient ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
    χ.toMonoidHom (KPKirillovProjectorGerms.frequencyCharacter F q 1)
    s (KPPGLLocalCover.A F ζ hζ (Sum.inr q) u) hconj (by
      intro x
      change χ x.toAdd = Circle.toUnits (localFiniteCharacter F q (1 * (a * x.toAdd)))
      simpa only [one_mul] using hu x.toAdd)

end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.TameWhittakerSteps.RawTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.MixedTraceNorm
section






noncomputable section

open Classical NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

theorem mixed_norm_sq
    (K : Type*) [Field K] [NumberField K]
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) (x : K) :
    ‖traceRadialScale K q hq (traceEmbedding K x)‖ ^ 2 =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp [traceRadialScale, traceEmbedding, traceToMixed, unscaleComplexCoordinates,
    mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply,
    radialMixedSpaceUnit, WithLp.prod_inner_apply, PiLp.inner_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.piCongrRight_symm_apply,
    mixedEmbedding.mixedEmbedding_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isComplex]
  simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    WithLp.fst, WithLp.snd, WithLp.ofLp_toLp, PiLp.toLp_apply,
    ContinuousLinearEquiv.piCongrRight_symm_apply, divideBySqrtTwo_symm_apply,
    Pi.mul_apply, mixedEmbedding.mixedEmbedding_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isComplex, _root_.norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    norm_embedding_of_isReal, norm_embedding_eq]
  rw [sum_eq_sum_add_sum]
  simp
  have hreal (w : {w : InfinitePlace K // IsReal w}) :
      (embedding_of_isReal w.2 x) ^ 2 = (w.1 x) ^ 2 := by
    rw [← norm_embedding_of_isReal w.2 x, Real.norm_eq_abs, sq_abs]
  simp_rw [hreal, mul_pow, sq_abs, norm_embedding_eq, mul_assoc]

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.DominatedAngularContinuity
section






namespace DedekindZetaZeroFree

open MeasureTheory

theorem thetaDominatedAngularContinuity
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {ι : Type*} [Countable ι]
    (ν : Measure H) (D S : Set H)
    (hD : MeasurableSet D) (hνD : ν D < ⊤)
    (hS : IsCompact S) (hDS : D ⊆ S)
    (F : ℝ → H → ι → ℂ)
    (hF : ∀ i : ι, ContinuousOn (fun th : ℝ × H => F th.1 th.2 i)
      ((Set.Ioi 0) ×ˢ S))
    (hmajorant : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ u : ι → ℝ, Summable u ∧ (∀ i : ι, 0 ≤ u i) ∧
        ∀ t ∈ Set.Icc a b, ∀ h ∈ S, ∀ i : ι, ‖F t h i‖ ≤ u i) :
    (∀ t : ℝ, 0 < t → ∀ h ∈ S, Summable (F t h)) ∧
    (∀ t : ℝ, 0 < t → IntegrableOn (fun h : H => ∑' i : ι, F t h i) D ν) ∧
    ContinuousOn (fun t : ℝ => ∫ h in D, ∑' i : ι, F t h i ∂ν) (Set.Ioi 0) ∧
    LocallyIntegrableOn (fun t : ℝ => ∫ h in D, ∑' i : ι, F t h i ∂ν)
      (Set.Ioi 0) volume := by
  classical

  have hIcc : ∀ a b : ℝ, 0 < a → a ≤ b →
      ContinuousOn (fun t : ℝ => ∫ h in D, ∑' i : ι, F t h i ∂ν) (Set.Icc a b) := by
    intro a b ha hab
    obtain ⟨u, hu_sum, -, hu_bound⟩ := hmajorant a b ha hab

    have hcontS : ∀ t ∈ Set.Icc a b,
        ContinuousOn (fun h : H => ∑' i : ι, F t h i) S := by
      intro t ht
      refine continuousOn_tsum (u := u) (fun i => ?_) hu_sum
        (fun i h hh => hu_bound t ht h hh i)
      exact (hF i).comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun h hh => ⟨lt_of_lt_of_le ha ht.1, hh⟩)
    have hmeas : ∀ t ∈ Set.Icc a b,
        AEStronglyMeasurable (fun h : H => ∑' i : ι, F t h i) (ν.restrict D) :=
      fun t ht => (hcontS t ht).aestronglyMeasurable_of_subset_isCompact hS hD hDS
    have hbound : ∀ t ∈ Set.Icc a b,
        ∀ᵐ h ∂(ν.restrict D), ‖∑' i : ι, F t h i‖ ≤ ∑' i : ι, u i := by
      intro t ht
      filter_upwards [ae_restrict_mem hD] with h hh
      have hS' : h ∈ S := hDS hh
      have hn : Summable (fun i : ι => ‖F t h i‖) :=
        Summable.of_norm_bounded hu_sum (fun i => by simpa using hu_bound t ht h hS' i)
      calc ‖∑' i : ι, F t h i‖ ≤ ∑' i : ι, ‖F t h i‖ := norm_tsum_le_tsum_norm hn
        _ ≤ ∑' i : ι, u i :=
            Summable.tsum_le_tsum (fun i => hu_bound t ht h hS' i) hn hu_sum
    have hbound_int : Integrable (fun _ : H => ∑' i : ι, u i) (ν.restrict D) := by
      haveI : IsFiniteMeasure (ν.restrict D) := ⟨by simpa using hνD⟩
      exact integrable_const _
    have hcont_ae : ∀ᵐ h ∂(ν.restrict D),
        ContinuousOn (fun t : ℝ => ∑' i : ι, F t h i) (Set.Icc a b) := by
      filter_upwards [ae_restrict_mem hD] with h hh
      have hS' : h ∈ S := hDS hh
      refine continuousOn_tsum (u := u) (fun i => ?_) hu_sum
        (fun i t ht => hu_bound t ht h hS' i)
      exact (hF i).comp ((continuous_id.prodMk continuous_const).continuousOn)
        (fun t ht => ⟨lt_of_lt_of_le ha ht.1, hS'⟩)
    exact continuousOn_of_dominated hmeas hbound hbound_int hcont_ae
  have hcontIoi : ContinuousOn (fun t : ℝ => ∫ h in D, ∑' i : ι, F t h i ∂ν)
      (Set.Ioi 0) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have ha : (0 : ℝ) < t / 2 := by linarith
    have hab : t / 2 ≤ 2 * t := by linarith
    have hca : ContinuousAt (fun t : ℝ => ∫ h in D, ∑' i : ι, F t h i ∂ν) t :=
      (hIcc (t / 2) (2 * t) ha hab).continuousAt
        (Icc_mem_nhds (show t / 2 < t by linarith) (show t < 2 * t by linarith))
    exact hca.continuousWithinAt
  refine ⟨?_, ?_, hcontIoi, hcontIoi.locallyIntegrableOn measurableSet_Ioi⟩
  · intro t ht h hh
    obtain ⟨u, hu_sum, -, hu_bound⟩ := hmajorant t t ht le_rfl
    exact Summable.of_norm_bounded hu_sum (fun i => hu_bound t ⟨le_rfl, le_rfl⟩ h hh i)
  · intro t ht
    obtain ⟨u, hu_sum, -, hu_bound⟩ := hmajorant t t ht le_rfl
    have hcont : ContinuousOn (fun h : H => ∑' i : ι, F t h i) S := by
      refine continuousOn_tsum (u := u) (fun i => ?_) hu_sum
        (fun i h hh => hu_bound t ⟨le_rfl, le_rfl⟩ h hh i)
      exact (hF i).comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun h hh => ⟨ht, hh⟩)
    exact hcont.integrableOn_of_subset_isCompact hS hD hDS hνD.ne

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.LogConvolutionRegularity
section






namespace DedekindZetaZeroFree
noncomputable section
open MeasureTheory

def logConvolutionMeasure : Measure ℝ :=
  (volume.withDensity (fun T : ℝ => ENNReal.ofReal T⁻¹)).restrict (Set.Ioi 0)

def logProfile (H : ℝ → ℂ) : ℝ → ℂ := fun u => H (Real.exp u)

def logConvolution (K H : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ T, K T * H (x / T) ∂logConvolutionMeasure

def logConvolutionMoment (K : ℝ → ℂ) (σ : ℝ) : ℝ :=
  ∫ T, ‖K T‖ * T ^ σ ∂logConvolutionMeasure

theorem logConvolution_c2 {I : Type*} [Fintype I]
    (H : I → ℝ → ℂ) (K : ℝ → ℂ) (C : ℝ → ℕ → ℝ)
    (hH : ∀ i, ContDiff ℝ 2 (logProfile (H i)))
    (hC : ∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∀ j : ℕ, j ≤ 2 → 0 ≤ C σ j)
    (henvelope : ∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∀ j : ℕ, j ≤ 2 →
      ∀ i u, ‖iteratedDeriv j (logProfile (H i)) u‖ ≤
        C σ j * Real.exp (-σ * u))
    (hK : Measurable (fun T : Set.Ioi (0 : ℝ) => K T))
    (hmoments : ∀ σ : ℝ,
      Integrable (fun T : ℝ => ‖K T‖ * T ^ σ) logConvolutionMeasure) :
    (∀ i x, 0 < x →
      Integrable (fun T => K T * H i (x / T)) logConvolutionMeasure) ∧
    (∀ i, ContDiff ℝ 2 (logProfile (logConvolution K (H i)))) ∧
    (∀ i (j : ℕ), j ≤ 2 → ∀ u : ℝ,
      Integrable (fun T => K T * iteratedDeriv j (logProfile (H i))
        (u - Real.log T)) logConvolutionMeasure ∧
      iteratedDeriv j (logProfile (logConvolution K (H i))) u =
        ∫ T, K T * iteratedDeriv j (logProfile (H i))
          (u - Real.log T) ∂logConvolutionMeasure) ∧
    (∀ σ : ℝ, -(1 / 4 : ℝ) < σ → ∀ i (j : ℕ), j ≤ 2 → ∀ u : ℝ,
      ‖iteratedDeriv j (logProfile (logConvolution K (H i))) u‖ ≤
        C σ j * logConvolutionMoment K σ * Real.exp (-σ * u)) := by
  classical
  have hpos : ∀ᵐ T ∂logConvolutionMeasure, 0 < T :=
    ae_restrict_mem measurableSet_Ioi
  have hKmeas : AEStronglyMeasurable K logConvolutionMeasure :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi hK).aestronglyMeasurable
  have hzero : -(1 / 4 : ℝ) < 0 := by norm_num
  have hKint : Integrable (fun T => ‖K T‖) logConvolutionMeasure := by
    simpa using hmoments 0
  let F : I → ℕ → ℝ → ℝ → ℂ := fun i j u T =>
    K T * iteratedDeriv j (logProfile (H i)) (u - Real.log T)
  let A : I → ℕ → ℝ → ℂ := fun i j u => ∫ T, F i j u T ∂logConvolutionMeasure
  have hc : ∀ i j, j ≤ 2 → Continuous (iteratedDeriv j (logProfile (H i))) := by
    intro i j hj
    exact (hH i).continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hm : ∀ i j, j ≤ 2 → ∀ u, AEStronglyMeasurable (F i j u) logConvolutionMeasure := by
    intro i j hj u
    exact hKmeas.mul (((hc i j hj).measurable.comp
      (measurable_const.sub Real.measurable_log)).aestronglyMeasurable)
  have hb : ∀ i j, j ≤ 2 → ∀ u T, ‖F i j u T‖ ≤ C 0 j * ‖K T‖ := by
    intro i j hj u T
    dsimp [F]
    rw [norm_mul, mul_comm (C 0 j)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using henvelope 0 hzero j hj i (u - Real.log T)
  have hi : ∀ i j, j ≤ 2 → ∀ u, Integrable (F i j u) logConvolutionMeasure := by
    intro i j hj u
    exact (hKint.const_mul (C 0 j)).mono' (hm i j hj u)
      (Filter.Eventually.of_forall (hb i j hj u))
  have haCont : ∀ i j, j ≤ 2 → Continuous (A i j) := by
    intro i j hj
    apply continuous_of_dominated (hm i j hj)
      (fun u => Filter.Eventually.of_forall (hb i j hj u)) (hKint.const_mul (C 0 j))
    apply Filter.Eventually.of_forall
    intro T
    exact continuous_const.mul ((hc i j hj).comp (continuous_id.sub continuous_const))
  have haDeriv : ∀ i j, j < 2 → ∀ u, HasDerivAt (A i j) (A i (j + 1) u) u := by
    intro i j hj u
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (bound := fun T => C 0 (j + 1) * ‖K T‖)
      (F' := F i (j + 1)) (by simp)
      (Filter.Eventually.of_forall (hm i j (by omega))) (hi i j (by omega) u)
      (hm i (j + 1) (by omega) u) ?_ (hKint.const_mul (C 0 (j + 1))) ?_).2
    · exact Filter.Eventually.of_forall (fun T v _ => hb i (j + 1) (by omega) v T)
    · apply Filter.Eventually.of_forall
      intro T v _
      have hd := ((hH i).differentiable_iteratedDeriv j
        (by exact_mod_cast hj) (v - Real.log T)).hasDerivAt
      have hs := hd.scomp v ((hasDerivAt_id v).sub_const (Real.log T))
      simpa [F, Function.comp_def, iteratedDeriv_succ] using hs.const_mul (K T)
  have hbase : ∀ i, logProfile (logConvolution K (H i)) = A i 0 := by
    intro i
    funext u
    apply integral_congr_ae
    filter_upwards [hpos] with T hT
    simp [logProfile, logConvolution, A, F, Real.exp_sub, Real.exp_log hT]
  have heq : ∀ i j, j ≤ 2 → iteratedDeriv j (logProfile (logConvolution K (H i))) = A i j := by
    intro i j hj
    induction j with
    | zero => simpa using hbase i
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      funext u
      exact (haDeriv i j (by omega) u).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hx
    have he : (fun T => K T * H i (x / T)) =ᵐ[logConvolutionMeasure] F i 0 (Real.log x) := by
      filter_upwards [hpos] with T hT
      simp [F, logProfile, Real.exp_sub, Real.exp_log hT, Real.exp_log hx]
    exact (hi i 0 (by omega) (Real.log x)).congr he.symm
  · intro i
    apply (contDiff_nat_iff_iteratedDeriv (n := 2)).mpr
    constructor
    · intro j hj
      rw [heq i j hj]
      exact haCont i j hj
    · intro j hj
      rw [heq i j (by omega)]
      exact fun u => (haDeriv i j hj u).differentiableAt
  · intro i j hj u
    exact ⟨hi i j hj u, congrFun (heq i j hj) u⟩
  · intro σ hσ i j hj u
    rw [heq i j hj]
    have hweight : ∀ᵐ T ∂logConvolutionMeasure,
        ‖F i j u T‖ ≤ (C σ j * Real.exp (-σ * u)) * (‖K T‖ * T ^ σ) := by
      filter_upwards [hpos] with T hT
      have hh := mul_le_mul_of_nonneg_left
        (henvelope σ hσ j hj i (u - Real.log T)) (norm_nonneg (K T))
      have hex : Real.exp (-σ * (u - Real.log T)) =
          Real.exp (-σ * u) * T ^ σ := by
        rw [Real.rpow_def_of_pos hT, ← Real.exp_add]
        congr 1
        ring
      simpa only [F, norm_mul, hex, mul_assoc, mul_comm, mul_left_comm] using hh
    have hh := norm_integral_le_of_norm_le
      ((hmoments σ).const_mul (C σ j * Real.exp (-σ * u))) hweight
    rw [integral_const_mul] at hh
    change ‖A i j u‖ ≤ _ at hh
    change ‖A i j u‖ ≤ C σ j * (∫ T, ‖K T‖ * T ^ σ ∂logConvolutionMeasure) * Real.exp (-σ * u)
    convert hh using 1 <;> ring

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.CubicShellVectorIdentities
section






namespace DedekindZetaZeroFree.KPThreeShell

noncomputable section
open scoped BigOperators

def basis (j : ℤ) : Fin 3 → ℂ :=
  fun i => if i.val = (j % 3).toNat then 1 else 0

def tameFactor (Q : ℝ) (g₂ g₄ : ℂ) (l : ℕ) : ℂ :=
  if l % 3 = 0 then -(Q⁻¹ : ℝ)
  else if l % 3 = 1 then (Real.rpow Q (-(1 : ℝ) / 2) : ℂ) * g₄
  else (Real.rpow Q (-(1 : ℝ) / 2) : ℂ) * g₂

def shell (Q : ℝ) (g₂ g₄ : ℂ) (e : ℕ) : Fin 3 → ℂ :=
  (Real.rpow Q (-2 * (e : ℝ) / 3) : ℂ) •
    (basis (-(e : ℤ)) +
      (1 - (Q⁻¹ : ℝ) : ℂ) •
        ∑ l ∈ (Finset.range (e + 1)).filter (fun l => 1 ≤ l ∧ 3 ∣ l),
          (Real.rpow Q ((l : ℝ) / 3) : ℂ) • basis (-(e : ℤ) + 2 * (l : ℤ)) +
      ((Real.rpow Q (((e : ℝ) + 1) / 3) : ℂ) * tameFactor Q g₂ g₄ (e + 1)) •
        basis (-(e : ℤ) + 2 * ((e : ℤ) + 1)))

private lemma basis_mod (a b : ℤ) (h : a % 3 = b % 3) : basis a = basis b := by
  unfold basis
  rw [h]
private lemma basis_shift (a l : ℤ) (h : 3 ∣ l) : basis (a + 2*l) = basis a := by
  apply basis_mod
  rcases h with ⟨n, rfl⟩
  omega
def ss (Q : ℝ) (e : ℕ) : ℂ :=
  ∑ l ∈ (Finset.range (e+1)).filter (fun l => 1 ≤ l ∧ 3 ∣ l),
    (Real.rpow Q ((l : ℝ)/3) : ℂ)
private lemma vs (Q : ℝ) (e : ℕ) :
  (∑ l ∈ (Finset.range (e+1)).filter (fun l => 1 ≤ l ∧ 3 ∣ l),
    (Real.rpow Q ((l : ℝ)/3) : ℂ) • basis (-(e : ℤ) + 2*(l : ℤ))) =
    ss Q e • basis (-(e : ℤ)) := by
  rw [ss, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro l hl
  have h : 3 ∣ l := (Finset.mem_filter.mp hl).2.2
  rw [basis_shift _ _ (by exact_mod_cast h)]
private lemma ss_succ (Q : ℝ) (e : ℕ) : ss Q (e+1) = ss Q e +
    if 3 ∣ e+1 then (Real.rpow Q (((e+1 : ℕ) : ℝ)/3) : ℂ) else 0 := by
  simp only [ss, Finset.sum_filter, Finset.sum_range_succ]
  congr 1
  simp
private lemma ss_mod_one (Q : ℝ) (k : ℕ) : ss Q (3*k+1) = ss Q (3*k) := by
  rw [ss_succ]
  have h : ¬3 ∣ 3*k+1 := by omega
  simp [h]
private lemma ss_mod_two (Q : ℝ) (k : ℕ) : ss Q (3*k+2) = ss Q (3*k) := by
  rw [show 3*k+2 = (3*k+1)+1 by omega, ss_succ, ss_mod_one]
  have h : ¬3 ∣ 3*k+1+1 := by omega
  simp [h]
private lemma ss_three (Q : ℝ) (k : ℕ) : ss Q (3*(k+1)) = ss Q (3*k) + (Q : ℂ)^(k+1) := by
  rw [show 3*(k+1) = (3*k+2)+1 by omega, ss_succ, ss_mod_two]
  have h : 3 ∣ 3*k+2+1 := by omega
  simp only [h, ↓reduceIte]
  congr 1
  rw [show (((3*k+2+1 : ℕ) : ℝ)/3) = ((k+1 : ℕ) : ℝ) by push_cast; ring]
  simp only [Real.rpow_eq_pow, Real.rpow_natCast, Complex.ofReal_pow]
private lemma geom (Q : ℝ) (hQ : 1 < Q) (k : ℕ) :
    (1 - (Q⁻¹ : ℝ) : ℂ) * ss Q (3*k) = (Q : ℂ)^k - 1 := by
  have hn : (Q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hQ))
  induction k with
  | zero => simp [ss, Finset.sum_filter]
  | succ k ih =>
    rw [ss_three, mul_add, ih, pow_succ]
    push_cast
    field_simp
    ring
abbrev rp (Q x : ℝ) : ℂ := (Real.rpow Q x : ℂ)
private lemma rp_mul (Q : ℝ) (hQ : 1 < Q) (x y : ℝ) :
    rp Q x * rp Q y = rp Q (x+y) := by
  simp only [rp, Real.rpow_eq_pow, ← Complex.ofReal_mul, ← Real.rpow_add (by linarith : 0 < Q)]
private lemma rp_nat (Q : ℝ) (k : ℕ) : rp Q k = (Q : ℂ)^k := by
  simp [rp]
private lemma shell_residue (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) (k c : ℕ) (hc : c < 3) :
    shell Q g₂ g₄ (3*k+c) =
    rp Q (-2*((3*k+c : ℕ) : ℝ)/3) •
      (rp Q k • basis (-(c : ℤ)) +
      (rp Q ((((3*k+c : ℕ) : ℝ)+1)/3) * tameFactor Q g₂ g₄ (3*k+c+1)) • basis ((c : ℤ)+2)) := by
  have hs : ss Q (3*k+c) = ss Q (3*k) := by
    interval_cases c
    · rfl
    · exact ss_mod_one Q k
    · exact ss_mod_two Q k
  have hb : basis (-((3*k+c : ℕ) : ℤ)) = basis (-(c : ℤ)) := by
    apply basis_mod
    push_cast
    omega
  have hb' : basis (-((3*k+c : ℕ) : ℤ) + 2*(((3*k+c : ℕ) : ℤ)+1)) = basis ((c : ℤ)+2) := by
    apply basis_mod
    push_cast
    omega
  unfold shell
  rw [vs, hs, hb, hb', smul_smul, geom Q hQ k]
  rw [sub_smul, one_smul]
  simp only [add_sub_cancel, rp_nat]
private lemma zero_formula (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) (k : ℕ) :
    shell Q g₂ g₄ (3*k) =
    rp Q (-(k : ℝ)) • basis 0 + (rp Q (-(k : ℝ)-1/6)*g₄) • basis 2 := by
  have hf := shell_residue Q hQ g₂ g₄ k 0 (by omega)
  simp only [add_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Int.cast_ofNat,
    Int.ofNat_zero, neg_zero, zero_add] at hf
  have ht : tameFactor Q g₂ g₄ (3*k+1) = rp Q (-1/2) * g₄ := by
    simp [tameFactor, rp, Nat.add_mod, Nat.mul_mod]
  rw [hf, ht, smul_add, smul_smul, smul_smul]
  rw [rp_mul Q hQ]
  congr 1
  · congr 2
    ring
  · rw [← mul_assoc, rp_mul Q hQ]
    rw [← mul_assoc, rp_mul Q hQ]
    congr 2
    ring
private lemma one_formula (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) (k : ℕ) :
    shell Q g₂ g₄ (3*k+1) =
    rp Q (-(k : ℝ)-2/3) • basis 2 + (rp Q (-(k : ℝ)-1/2)*g₂) • basis 0 := by
  have hf := shell_residue Q hQ g₂ g₄ k 1 (by omega)
  have hb : basis (-1) = basis 2 := by apply basis_mod; norm_num
  have hb' : basis (1+2) = basis 0 := by apply basis_mod; norm_num
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.ofNat_one, hb, hb'] at hf
  have ht : tameFactor Q g₂ g₄ (3*k+1+1) = rp Q (-1/2) * g₂ := by
    simp [tameFactor, rp, Nat.add_mod, Nat.mul_mod]
  rw [hf, ht, smul_add, smul_smul, smul_smul]
  rw [rp_mul Q hQ]
  congr 1
  · congr 2
    ring
  · rw [← mul_assoc, rp_mul Q hQ]
    rw [← mul_assoc, rp_mul Q hQ]
    congr 2
    ring
private lemma two_formula (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) (k : ℕ) :
    shell Q g₂ g₄ (3*k+2) = 0 := by
  have hf := shell_residue Q hQ g₂ g₄ k 2 (by omega)
  have hb : basis (-2) = basis 1 := by apply basis_mod; norm_num
  have hb' : basis (2+2) = basis 1 := by apply basis_mod; norm_num
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hb, hb'] at hf
  have ht : tameFactor Q g₂ g₄ (3*k+2+1) = -(Q⁻¹ : ℝ) := by
    simp [tameFactor, Nat.add_mod, Nat.mul_mod]
  have hi : (Q⁻¹ : ℝ) = Real.rpow Q (-1) := by
    rw [Real.rpow_eq_pow, Real.rpow_neg (by linarith : 0 ≤ Q), Real.rpow_one]
  rw [hf, ht, hi]
  change rp Q _ • (rp Q _ • basis 1 + (rp Q _ * (-rp Q (-1))) • basis 1) = 0
  rw [mul_neg, rp_mul Q hQ]
  have he : (3*(k : ℝ)+2+1)/3+-1 = (k : ℝ) := by ring
  rw [he, neg_smul, add_neg_cancel, smul_zero]
private lemma zero_final (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) :
    shell Q g₂ g₄ 0 = basis 0 + (rp Q (-1/6)*g₄) • basis 2 := by
  convert zero_formula Q hQ g₂ g₄ 0 using 1 <;> norm_num [rp]
private lemma three_final (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) (k : ℕ) :
    shell Q g₂ g₄ (3*k) = rp Q (-(k : ℝ)) • shell Q g₂ g₄ 0 := by
  rw [zero_formula Q hQ, zero_final Q hQ, smul_add, smul_smul]
  rw [← mul_assoc, rp_mul Q hQ]
  congr 2
  congr 1
  ring
private lemma one_final (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) (hg : g₂*g₄=1) (k : ℕ) :
    shell Q g₂ g₄ (3*k+1) = (rp Q (-(k : ℝ)-1/2)*g₂) • shell Q g₂ g₄ 0 := by
  rw [one_formula Q hQ, zero_final Q hQ, smul_add, smul_smul]
  have hm : (rp Q (-(k : ℝ)-1/2)*g₂) * (rp Q (-1/6)*g₄) = rp Q (-(k : ℝ)-2/3) := by
    calc
      _ = (rp Q (-(k : ℝ)-1/2)*rp Q (-1/6))*(g₂*g₄) := by ring
      _ = _ := by rw [hg, mul_one, rp_mul Q hQ]; congr 1; ring
  rw [hm, add_comm]

theorem shell_zero (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ) :
    shell Q g₂ g₄ 0 = basis 0 + ((Real.rpow Q (-(1 : ℝ) / 6) : ℂ) * g₄) • basis 2 := by
  exact zero_final Q hQ g₂ g₄

theorem shell_three_mul (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ)
    (hg : g₂ * g₄ = 1) (k : ℕ) :
    shell Q g₂ g₄ (3 * k) = (Real.rpow Q (-(k : ℝ)) : ℂ) • shell Q g₂ g₄ 0 := by
  exact three_final Q hQ g₂ g₄ k

theorem shell_three_mul_add_one (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ)
    (hg : g₂ * g₄ = 1) (k : ℕ) :
    shell Q g₂ g₄ (3 * k + 1) =
      ((Real.rpow Q (-(k : ℝ) - (1 : ℝ) / 2) : ℂ) * g₂) • shell Q g₂ g₄ 0 := by
  exact one_final Q hQ g₂ g₄ hg k

theorem shell_three_mul_add_two (Q : ℝ) (hQ : 1 < Q) (g₂ g₄ : ℂ)
    (hg : g₂ * g₄ = 1) (k : ℕ) :
    shell Q g₂ g₄ (3 * k + 2) = 0 := by
  exact two_formula Q hQ g₂ g₄ k

end

end DedekindZetaZeroFree.KPThreeShell

end

-- Begin source: DedekindZetaZeroFree.Algebra.ThreePeriodicBasisCoordinates
section






namespace DedekindZetaZeroFree.KPExteriorSpherical
noncomputable section
set_option autoImplicit false

theorem periodic_basis_coordinate_equiv
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℤ → V) (hperiod : ∀ j, c (j + 3) = c j)
    (hbasis : ∃ B : Module.Basis (Fin 3) ℂ V, ∀ i : Fin 3, B i = c (i.val : ℤ)) :
    ∃! E : (Fin 3 → ℂ) ≃ₗ[ℂ] V, ∀ j : ℤ, E (KPThreeShell.basis j) = c j := by
  classical
  obtain ⟨B, hB⟩ := hbasis
  have hstd (i : Fin 3) : KPThreeShell.basis (i.val : ℤ) = Pi.basisFun ℂ (Fin 3) i := by
    ext k
    have hm : (i.val : ℤ) % 3 = i.val := by omega
    simp [KPThreeShell.basis, Pi.basisFun_apply, hm, Pi.single_apply,
      Fin.ext_iff, eq_comm]
  have hcoord (i : Fin 3) :
      B.equivFun.symm (KPThreeShell.basis (i.val : ℤ)) = B i := by
    apply B.equivFun.injective
    rw [B.equivFun.apply_symm_apply]
    ext k
    have hm : (i.val : ℤ) % 3 = i.val := by omega
    simp only [KPThreeShell.basis, hm, Int.toNat_natCast,
      Module.Basis.equivFun_self]
    simp only [Fin.ext_iff, eq_comm]
  refine ⟨B.equivFun.symm, ?_, ?_⟩
  · intro j
    let i : Fin 3 := ⟨(j % 3).toNat, by omega⟩
    have hi : (i.val : ℤ) = j % 3 := by dsimp [i]; omega
    have hb : KPThreeShell.basis j = KPThreeShell.basis (i.val : ℤ) := by
      rw [hi]
      unfold KPThreeShell.basis
      rw [Int.emod_emod]
    have hc : c (i.val : ℤ) = c j := by
      rw [hi]
      have hp : Function.Periodic c 3 := hperiod
      simpa only [Int.cast_id, show j - j / 3 * 3 = j % 3 by omega] using
        hp.sub_int_mul_eq (j / 3) (x := j)
    rw [hb, hcoord, hB, hc]
  · intro E hE
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℂ (Fin 3)).ext
    intro i
    change E (Pi.basisFun ℂ (Fin 3) i) = B.equivFun.symm (Pi.basisFun ℂ (Fin 3) i)
    rw [← hstd, hE, hcoord, hB]
end
end DedekindZetaZeroFree.KPExteriorSpherical

end

-- Begin source: DedekindZetaZeroFree.Algebra.TensorProduct.RestrictedTensorSimplicity
section






namespace DedekindZetaZeroFree
namespace RestrictedTensorSimple

open scoped TensorProduct Classical

universe u v a
variable {J : Type u} (V : J → Type v)
  [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

abbrev Stage (s : Finset J) := ⨂[ℂ] j : s, V j

noncomputable def extend (e : ∀ j, V j) (s t : Finset J) (x : ∀ j : s, V j) :
    ∀ j : t, V j := fun j => if h : (j : J) ∈ s then x ⟨j, h⟩ else e j

private theorem extend_update (e : ∀ j, V j) (s t : Finset J) (hst : s ⊆ t)
    [DecidableEq s] [DecidableEq t] (x : ∀ j : s, V j) (i : s) (z : V i) :
    extend V e s t (Function.update x i z) =
      Function.update (extend V e s t x) ⟨i, hst i.property⟩ z := by
  classical
  funext j
  by_cases hji : (j : J) = i
  · have hj : j = (⟨i, hst i.property⟩ : t) := Subtype.ext hji
    subst j
    simp [extend]
  · have hj : j ≠ (⟨i, hst i.property⟩ : t) := by
      intro h
      exact hji (congrArg Subtype.val h)
    rw [Function.update_of_ne hj]
    simp only [extend]
    split_ifs with h
    · rw [Function.update_of_ne (by
        intro heq
        exact hji (congrArg Subtype.val heq))]
    · rfl

theorem exists_insert (e : ∀ j, V j) (s t : Finset J) (hst : s ⊆ t) :
    ∃ f : Stage V s →ₗ[ℂ] Stage V t,
      ∀ x : ∀ j : s, V j,
        f (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (fun j : t =>
            if h : (j : J) ∈ s then x ⟨j, h⟩ else e j) := by
  classical
  let m : MultilinearMap (RingHom.id ℂ) (fun j : s => V j) (Stage V t) :=
    { toFun := fun x => PiTensorProduct.tprod ℂ (extend V e s t x)
      map_update_add' := fun x i z w => by
        simp only [extend_update V e s t hst]
        exact (PiTensorProduct.tprod ℂ).map_update_add _ _ _ _
      map_update_smul' := fun x i c z => by
        simp only [extend_update V e s t hst]
        exact (PiTensorProduct.tprod ℂ).map_update_smul _ _ _ _ }
  exact ⟨PiTensorProduct.lift m, fun x => PiTensorProduct.lift.tprod x⟩

noncomputable def insert (e : ∀ j, V j) (s t : Finset J) (hst : s ⊆ t) :
    Stage V s →ₗ[ℂ] Stage V t :=
  Classical.choose (exists_insert V e s t hst)

theorem insert_pure (e : ∀ j, V j) (s t : Finset J) (hst : s ⊆ t)
    (x : ∀ j : s, V j) :
    insert V e s t hst (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (fun j : t =>
        if h : (j : J) ∈ s then x ⟨j, h⟩ else e j) :=
  (Classical.choose_spec (exists_insert V e s t hst)) x

theorem insert_refl (e : ∀ j, V j) (s : Finset J) :
    insert V e s s le_rfl = LinearMap.id := by
  classical
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, insert_pure, LinearMap.id_apply]
  congr 1
  funext j
  simp [j.property]

theorem insert_comp (e : ∀ j, V j) (s t u : Finset J)
    (hst : s ⊆ t) (htu : t ⊆ u) :
    (insert V e t u htu).comp (insert V e s t hst) =
      insert V e s u (hst.trans htu) := by
  classical
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insert_pure]
  congr 1
  funext j
  by_cases hs : (j : J) ∈ s
  · simp [hs, hst hs]
  · by_cases ht : (j : J) ∈ t <;> simp [hs, ht]

noncomputable def restrict (s t : Finset J) (hst : s ⊆ t)
    (x : ∀ j : t, V j) : ∀ j : s, V j := fun j => x ⟨j, hst j.property⟩

theorem restrict_update_mem (s t : Finset J) (hst : s ⊆ t)
    [DecidableEq s] [DecidableEq t] (x : ∀ j : t, V j) (i : t) (hi : (i : J) ∈ s)
    (z : V i) : restrict V s t hst (Function.update x i z) =
      Function.update (restrict V s t hst x) ⟨i, hi⟩ z := by
  funext j
  by_cases hji : (j : J) = i
  · have hj : j = (⟨i, hi⟩ : s) := Subtype.ext hji
    subst j
    simp [restrict]
  · simp only [restrict]
    rw [Function.update_of_ne (by intro h; exact hji (congrArg Subtype.val h)),
      Function.update_of_ne (by intro h; exact hji (congrArg Subtype.val h))]
    rfl

theorem restrict_update_notMem (s t : Finset J) (hst : s ⊆ t)
    [DecidableEq t] (x : ∀ j : t, V j) (i : t) (hi : (i : J) ∉ s)
    (z : V i) : restrict V s t hst (Function.update x i z) = restrict V s t hst x := by
  funext j
  simp only [restrict]
  rw [Function.update_of_ne (by
    intro h
    exact hi ((congrArg Subtype.val h) ▸ j.property))]

noncomputable def contract (s t : Finset J) (hst : s ⊆ t)
    (φ : ∀ j : t, Module.Dual ℂ (V j)) : Stage V t →ₗ[ℂ] Stage V s := by
  classical
  let p (x : ∀ j : t, V j) (j : t) : ℂ := if (j : J) ∈ s then 1 else φ j (x j)
  have hp : ∀ (d : DecidableEq t), letI := d; ∀ (x : ∀ j : t, V j) (i : t) (z : V i),
      p (Function.update x i z) = Function.update (p x) i
        (if (i : J) ∈ s then 1 else φ i z) := by
    intro d x i z
    funext j
    by_cases hj : j = i
    · subst j; simp [p]
    · simp [p, Function.update_of_ne hj]
  let m : MultilinearMap (RingHom.id ℂ) (fun j : t => V j) (Stage V s) :=
    { toFun := fun x => (∏ j, p x j) • PiTensorProduct.tprod ℂ (restrict V s t hst x)
      map_update_add' := fun x i z w => by
        by_cases hi : (i : J) ∈ s
        · have hp' (q : V i) : p (Function.update x i q) = p x := by
            rw [hp]
            simp [hi, p, Function.update_eq_self]
          simp only [hp', restrict_update_mem V s t hst _ _ hi,
            MultilinearMap.map_update_add, smul_add]
        · simp only [hp, Finset.prod_update_of_mem (Finset.mem_univ i), if_neg hi,
            restrict_update_notMem V s t hst _ _ hi, map_add, add_mul, add_smul]
      map_update_smul' := fun x i c z => by
        by_cases hi : (i : J) ∈ s
        · have hp' (q : V i) : p (Function.update x i q) = p x := by
            rw [hp]
            simp [hi, p, Function.update_eq_self]
          simp only [hp', restrict_update_mem V s t hst _ _ hi,
            MultilinearMap.map_update_smul, RingHom.id_apply, smul_comm c]
        · simp only [hp, Finset.prod_update_of_mem (Finset.mem_univ i), if_neg hi,
            restrict_update_notMem V s t hst _ _ hi, map_smul, smul_eq_mul,
            mul_assoc, mul_smul, RingHom.id_apply] }
  exact PiTensorProduct.lift m

private theorem contract_insert (e : ∀ j, V j) (s t : Finset J) (hst : s ⊆ t)
    (φ : ∀ j : t, Module.Dual ℂ (V j))
    (hφ : ∀ j : t, (j : J) ∉ s → φ j (e j) = 1) :
    (contract V s t hst φ).comp (insert V e s t hst) = LinearMap.id := by
  classical
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    insert_pure, LinearMap.id_apply, contract, PiTensorProduct.lift.tprod]
  have hprod : (∏ j : t,
      if (j : J) ∈ s then (1 : ℂ) else φ j
        (if h : (j : J) ∈ s then x ⟨j, h⟩ else e j)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    split_ifs with h
    · rfl
    · exact hφ j h
  change (∏ j : t, if (j : J) ∈ s then (1 : ℂ) else φ j
    (if h : (j : J) ∈ s then x ⟨j, h⟩ else e j)) •
      PiTensorProduct.tprod ℂ (restrict V s t hst
        (fun j : t => if h : (j : J) ∈ s then x ⟨j, h⟩ else e j)) = _
  rw [hprod, one_smul]
  congr 1
  funext j
  simp [restrict, j.property]

def Level (E : Finset J) := {s : Finset J // E ⊆ s}

instance (E : Finset J) : PartialOrder (Level E) :=
  PartialOrder.lift (fun s : Level E => s.1) (fun _ _ h => Subtype.ext h)

instance (E : Finset J) : IsDirectedOrder (Level E) where
  directed s t := ⟨⟨s.1 ∪ t.1, s.property.trans Finset.subset_union_left⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩

noncomputable def transition (e : ∀ j, V j) (E : Finset J)
    (s t : Level E) (hst : s ≤ t) : Stage V s.1 →ₗ[ℂ] Stage V t.1 :=
  insert V e s.1 t.1 hst

noncomputable abbrev Core (e : ∀ j, V j) (E : Finset J) : Type _ :=
  Module.DirectLimit (R := ℂ) (ι := Level E) (G := fun s : Level E => Stage V s.1)
    (transition V e E)

noncomputable def stageInclusion (e : ∀ j, V j) (E : Finset J) (s : Level E) :
    Stage V s.1 →ₗ[ℂ] Core V e E :=
  Module.DirectLimit.of ℂ (Level E) (fun t : Level E => Stage V t.1)
    (transition V e E) s

theorem insert_injective (e : ∀ j, V j) (E : Finset J)
    (he : ∀ j ∉ E, e j ≠ 0) (s t : Level E) (hst : s ≤ t) :
    Function.Injective (transition V e E s t hst) := by
  classical
  have hnonzero (j : t.1) (hj : (j : J) ∉ s.1) : e j ≠ 0 :=
    he j (fun h => hj (s.property h))
  let φ : ∀ j : t.1, Module.Dual ℂ (V j) := fun j =>
    if h : (j : J) ∈ s.1 then 0
    else Classical.choose (Module.Projective.exists_dual_eq_one ℂ (hnonzero j h))
  have hφ (j : t.1) (hj : (j : J) ∉ s.1) : φ j (e j) = 1 := by
    simp only [φ, dif_neg hj]
    exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ (hnonzero j hj))
  have hleft := contract_insert V e s.1 t.1 hst φ hφ
  intro x y hxy
  have h := congrArg (contract V s.1 t.1 hst φ) hxy
  have hx := congrArg (fun f : Stage V s.1 →ₗ[ℂ] Stage V s.1 => f x) hleft
  have hy := congrArg (fun f : Stage V s.1 →ₗ[ℂ] Stage V s.1 => f y) hleft
  exact hx.symm.trans (h.trans hy)

noncomputable instance directedSystem (e : ∀ j, V j) (E : Finset J) :
    DirectedSystem (fun s : Level E => Stage V s.1)
      (fun {i j} h => transition V e E i j h) := by
  constructor
  · intro s x
    exact congrArg (fun f : Stage V s.1 →ₗ[ℂ] Stage V s.1 => f x)
      (insert_refl V e s.1)
  · intro u t s hst htu x
    exact congrArg (fun f : Stage V s.1 →ₗ[ℂ] Stage V u.1 => f x)
      (insert_comp V e s.1 t.1 u.1 hst htu)

theorem stageInclusion_injective (e : ∀ j, V j) (E : Finset J)
    (he : ∀ j ∉ E, e j ≠ 0) (s : Level E) :
    Function.Injective (stageInclusion V e E s) := by
  intro x y hxy
  obtain ⟨t, hst, ht⟩ := Module.DirectLimit.exists_eq_of_of_eq hxy
  exact insert_injective V e E he s t hst ht

section Actions

variable (A : J → Type a) [∀ j, Ring (A j)] [∀ j, Algebra ℂ (A j)]
  [∀ j, Module (A j) (V j)] [∀ j, IsScalarTower ℂ (A j) (V j)]
  [∀ j, SMulCommClass (A j) ℂ (V j)]

noncomputable def localOperator (j : J) (a : A j) : V j →ₗ[ℂ] V j where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' c x := smul_comm a c x

noncomputable def stageOperator (s : Finset J) (j : J) (hj : j ∈ s)
    (a : A j) : Module.End ℂ (Stage V s) :=
  PiTensorProduct.map (Function.update (fun k : s => (LinearMap.id : V k →ₗ[ℂ] V k))
    ⟨j, hj⟩ (localOperator V A j a))

private theorem stageOperator_pure (s : Finset J) (j : J) (hj : j ∈ s)
    (a : A j) (x : ∀ k : s, V k) :
    stageOperator V A s j hj a (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (Function.update x ⟨j, hj⟩ (a • x ⟨j, hj⟩)) := by
  classical
  rw [stageOperator, PiTensorProduct.map_tprod]
  congr 1
  funext k
  by_cases h : k = ⟨j, hj⟩
  · subst k; simp [localOperator]
  · simp [Function.update_of_ne h]

private theorem stageOperator_insert (e : ∀ j, V j) (s t : Finset J)
    (hst : s ⊆ t) (j : J) (hj : j ∈ s) (a : A j) :
    (stageOperator V A t j (hst hj) a).comp (insert V e s t hst) =
      (insert V e s t hst).comp (stageOperator V A s j hj a) := by
  classical
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, insert_pure,
    stageOperator_pure]
  change PiTensorProduct.tprod ℂ (Function.update (extend V e s t x)
    ⟨j, hst hj⟩ (a • (extend V e s t x) ⟨j, hst hj⟩)) =
    PiTensorProduct.tprod ℂ (extend V e s t (Function.update x ⟨j, hj⟩ (a • x ⟨j, hj⟩)))
  rw [extend_update V e s t hst]
  simp [extend, hj]

theorem inclusion_insert (e : ∀ j, V j) (E : Finset J)
    (s t : Level E) (hst : s ≤ t) :
    (stageInclusion V e E t).comp (insert V e s.1 t.1 hst) =
      stageInclusion V e E s := by
  ext x
  exact Module.DirectLimit.of_f

theorem exists_slotAction (e : ∀ j, V j) (E : Finset J) (j : J) (a : A j) :
    ∃ f : Module.End ℂ (Core V e E),
      ∀ (s : Level E) (hj : j ∈ s.1) (x : ∀ k : s.1, V k),
        f (stageInclusion V e E s (PiTensorProduct.tprod ℂ x)) =
          stageInclusion V e E s (PiTensorProduct.tprod ℂ
            (Function.update x ⟨j, hj⟩ (a • x ⟨j, hj⟩))) := by
  classical
  let enlarge : Level E → Level E := fun s =>
    ⟨Insert.insert j s.1, s.property.trans (Finset.subset_insert j s.1)⟩
  let g (s : Level E) : Stage V s.1 →ₗ[ℂ] Core V e E :=
    (stageInclusion V e E (enlarge s)).comp
      ((stageOperator V A (enlarge s).1 j (Finset.mem_insert_self _ _) a).comp
        (insert V e s.1 (enlarge s).1 (Finset.subset_insert _ _)))
  have hg (s t : Level E) (hst : s ≤ t) :
      (g t).comp (transition V e E s t hst) = g s := by
    have hlarge : enlarge s ≤ enlarge t := Finset.insert_subset_insert j hst
    have h1 := stageOperator_insert V A e (enlarge s).1 (enlarge t).1 hlarge j
      (Finset.mem_insert_self _ _) a
    have h2 := inclusion_insert V e E (enlarge s) (enlarge t) hlarge
    dsimp [g, transition]
    simp only [LinearMap.comp_assoc]
    rw [insert_comp V e s.1 t.1 (enlarge t).1 hst]
    rw [← insert_comp V e s.1 (enlarge s).1 (enlarge t).1
      (Finset.subset_insert _ _) hlarge]
    rw [← LinearMap.comp_assoc _ _ (stageOperator V A (enlarge t).1 j _ a), h1]
    simp only [← LinearMap.comp_assoc]
    rw [h2]
  refine ⟨Module.DirectLimit.lift ℂ (Level E) (fun s : Level E => Stage V s.1)
    (transition V e E) g (fun s t hst x => LinearMap.congr_fun (hg s t hst) x), ?_⟩
  intro s hj x
  simp only [stageInclusion, Module.DirectLimit.lift_of]
  have hs : g s = (stageInclusion V e E s).comp (stageOperator V A s.1 j hj a) := by
    dsimp [g]
    rw [stageOperator_insert V A e s.1 (enlarge s).1
      (Finset.subset_insert _ _) j hj a, ← LinearMap.comp_assoc,
      inclusion_insert V e E s (enlarge s) (Finset.subset_insert _ _)]
  rw [hs, LinearMap.comp_apply, stageOperator_pure]
  rfl

noncomputable def slotAction (e : ∀ j, V j) (E : Finset J) (j : J) (a : A j) :
    Module.End ℂ (Core V e E) :=
  Classical.choose (exists_slotAction V A e E j a)

noncomputable abbrev actionAlgebra (e : ∀ j, V j) (E : Finset J) :
    Subalgebra ℂ (Module.End ℂ (Core V e E)) :=
  Algebra.adjoin ℂ {f | ∃ j a, f = slotAction V A e E j a}

noncomputable instance actionModule (e : ∀ j, V j) (E : Finset J) :
    Module (actionAlgebra V A e E) (Core V e E) :=
  Module.compHom (Core V e E) (actionAlgebra V A e E).val.toRingHom

end Actions

end RestrictedTensorSimple
end DedekindZetaZeroFree

section

namespace DedekindZetaZeroFree
namespace RestrictedTensorSimple

open scoped TensorProduct Classical

universe u v a
variable {J : Type u} (V : J → Type v)
  [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

theorem core_nontrivial (e : ∀ j, V j) (E : Finset J)
    (he : ∀ j ∉ E, e j ≠ 0) [∀ j, Nontrivial (V j)] :
    Nontrivial (Core V e E) := by
  classical
  let x : ∀ j : E, V j := fun j => Classical.choose (exists_ne (0 : V j))
  have hx (j : E) : x j ≠ 0 := Classical.choose_spec (exists_ne (0 : V j))
  let φ : ∀ j : E, Module.Dual ℂ (V j) := fun j =>
    Classical.choose (Module.Projective.exists_dual_eq_one ℂ (hx j))
  have hφ (j : E) : φ j (x j) = 1 :=
    Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ (hx j))
  let f : Module.Dual ℂ (Stage V E) :=
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ φ)
  have hfx : f (PiTensorProduct.tprod ℂ x) = 1 := by
    simp [f, PiTensorProduct.dualDistrib_apply, hφ]
  have hne : PiTensorProduct.tprod ℂ x ≠ 0 := by
    intro h
    rw [h, map_zero] at hfx
    exact zero_ne_one hfx
  let s : Level E := ⟨E, le_rfl⟩
  refine ⟨⟨stageInclusion V e E s (PiTensorProduct.tprod ℂ x), 0, ?_⟩⟩
  intro h
  apply hne
  exact stageInclusion_injective V e E he s (h.trans (map_zero _).symm)

section Actions

variable (A : J → Type a) [∀ j, Ring (A j)] [∀ j, Algebra ℂ (A j)]
  [∀ j, Module (A j) (V j)] [∀ j, IsScalarTower ℂ (A j) (V j)]
  [∀ j, SMulCommClass (A j) ℂ (V j)]

def ScalarCommutant : Prop :=
  ∀ j, ∀ f : Module.End (A j) (V j), ∃ c : ℂ, ∀ x, f x = c • x

theorem slotAction_pure (e : ∀ j, V j) (E : Finset J) (j : J) (a : A j)
    (s : Level E) (hj : j ∈ s.1) (x : ∀ k : s.1, V k) :
    slotAction V A e E j a (stageInclusion V e E s (PiTensorProduct.tprod ℂ x)) =
      stageInclusion V e E s (PiTensorProduct.tprod ℂ
        (Function.update x ⟨j, hj⟩ (a • x ⟨j, hj⟩))) :=
  Classical.choose_spec (exists_slotAction V A e E j a) s hj x

private theorem density_complex [∀ j, IsSimpleModule (A j) (V j)]
    (hcommutant : ScalarCommutant V A) (j : J) (f : Module.End ℂ (V j))
    (s : Finset (V j)) : ∃ a : A j, ∀ x ∈ s, f x = a • x := by
  let g : Module.End (Module.End (A j) (V j)) (V j) :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun d x => by
        obtain ⟨c, hc⟩ := hcommutant j d
        change f (d x) = d (f x)
        rw [hc, hc, f.map_smul] }
  exact jacobson_density g s

private noncomputable def linearSlot (s : Finset J) (i : s) (f : Module.End ℂ (V i)) :
    Module.End ℂ (Stage V s) :=
  PiTensorProduct.map (Function.update (fun k : s => (LinearMap.id : V k →ₗ[ℂ] V k)) i f)

private theorem linearSlot_pure (s : Finset J) (i : s) (f : Module.End ℂ (V i))
    (x : ∀ k : s, V k) : linearSlot V s i f (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (Function.update x i (f (x i))) := by
  classical
  rw [linearSlot, PiTensorProduct.map_tprod]
  congr 1
  funext k
  by_cases h : k = i
  · subst k; simp
  · simp [Function.update_of_ne h]

private theorem slot_finite_test (s : Finset J) (i : s) (x : Stage V s) :
    ∃ t : Finset (V i), ∀ f g : Module.End ℂ (V i),
      (∀ z ∈ t, f z = g z) → linearSlot V s i f x = linearSlot V s i g x := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨{x i}, fun f g h => ?_⟩
    simp only [map_smul, linearSlot_pure, h _ (Finset.mem_singleton_self _)]
  | add x y hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨u, hu⟩ := hy
    refine ⟨t ∪ u, fun f g h => ?_⟩
    simp only [map_add, ht f g (fun z hz => h z (Finset.mem_union_left _ hz)),
      hu f g (fun z hz => h z (Finset.mem_union_right _ hz))]

private theorem slotAction_stage (e : ∀ j, V j) (E : Finset J) (s : Level E)
    (i : s.1) (a : A i) (x : Stage V s.1) :
    slotAction V A e E i a (stageInclusion V e E s x) =
      stageInclusion V e E s (linearSlot V s.1 i (localOperator V A i a) x) := by
  have h : (slotAction V A e E i a).comp (stageInclusion V e E s) =
      (stageInclusion V e E s).comp (linearSlot V s.1 i (localOperator V A i a)) := by
    apply PiTensorProduct.ext
    ext y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      linearSlot_pure]
    exact slotAction_pure V A e E i a s i.property y
  exact LinearMap.congr_fun h x

private theorem linearSlot_mem [∀ j, IsSimpleModule (A j) (V j)]
    (hcommutant : ScalarCommutant V A) (e : ∀ j, V j) (E : Finset J)
    (N : Submodule (actionAlgebra V A e E) (Core V e E)) (s : Level E)
    (i : s.1) (f : Module.End ℂ (V i)) (x : Stage V s.1)
    (hx : stageInclusion V e E s x ∈ N) :
    stageInclusion V e E s (linearSlot V s.1 i f x) ∈ N := by
  obtain ⟨t, ht⟩ := slot_finite_test V s.1 i x
  obtain ⟨a, ha⟩ := density_complex V A hcommutant i f t
  rw [ht f (localOperator V A i a) ha, ← slotAction_stage V A e E s i a x]
  let b : actionAlgebra V A e E := ⟨slotAction V A e E i a,
    Algebra.subset_adjoin ⟨i, a, rfl⟩⟩
  exact N.smul_mem b hx

private theorem tensorMap_mem [∀ j, IsSimpleModule (A j) (V j)]
    (hcommutant : ScalarCommutant V A) (e : ∀ j, V j) (E : Finset J)
    (N : Submodule (actionAlgebra V A e E) (Core V e E)) (s : Level E)
    (f : ∀ i : s.1, Module.End ℂ (V i)) (x : Stage V s.1)
    (hx : stageInclusion V e E s x ∈ N) :
    stageInclusion V e E s (PiTensorProduct.map f x) ∈ N := by
  classical
  have h (t : Finset s.1) : stageInclusion V e E s
      (PiTensorProduct.map (fun i => if i ∈ t then f i else LinearMap.id) x) ∈ N := by
    induction t using Finset.induction_on with
    | empty => simpa [PiTensorProduct.map_id] using hx
    | @insert i t hi ih =>
      have hmap : PiTensorProduct.map (fun k => if k ∈ Insert.insert i t then f k else LinearMap.id) =
          (linearSlot V s.1 i (f i)).comp
            (PiTensorProduct.map (fun k => if k ∈ t then f k else LinearMap.id)) := by
        apply PiTensorProduct.ext
        ext y
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          PiTensorProduct.map_tprod, linearSlot_pure]
        congr 1
        funext k
        by_cases hk : k = i
        · subst k; simp [hi]
        · simp [hk, Function.update_of_ne hk]
      rw [hmap, LinearMap.comp_apply]
      exact linearSlot_mem V A hcommutant e E N s i (f i) _ ih
  simpa using h Finset.univ

private theorem stage_cyclic [∀ j, IsSimpleModule (A j) (V j)]
    (hcommutant : ScalarCommutant V A) (e : ∀ j, V j) (E : Finset J)
    (N : Submodule (actionAlgebra V A e E) (Core V e E)) (s : Level E)
    (x : Stage V s.1) (hzero : x ≠ 0) (hx : stageInclusion V e E s x ∈ N) :
    ∀ z : Stage V s.1, stageInclusion V e E s z ∈ N := by
  classical
  have scalar_mem (c : ℂ) (z : Core V e E) (hz : z ∈ N) : c • z ∈ N := by
    exact N.smul_mem (algebraMap ℂ (actionAlgebra V A e E) c) hz
  let b (i : s.1) := Module.Free.chooseBasis ℂ (V i)
  let B := Basis.piTensorProduct b
  obtain ⟨p, hp⟩ : ∃ p, B.repr x p ≠ 0 := by
    by_contra h
    apply hzero
    apply B.repr.injective
    ext p
    simp only [map_zero, Finsupp.zero_apply]
    exact not_ne_iff.mp (not_exists.mp h p)
  have hpure (y : ∀ i : s.1, V i) : stageInclusion V e E s (PiTensorProduct.tprod ℂ y) ∈ N := by
    let f (i : s.1) : Module.End ℂ (V i) := (b i).coord (p i) |>.smulRight (y i)
    have hmap : PiTensorProduct.map f = (B.coord p).smulRight (PiTensorProduct.tprod ℂ y) := by
      apply PiTensorProduct.ext
      ext z
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        LinearMap.smulRight_apply]
      change PiTensorProduct.tprod ℂ (fun i => (b i).repr (z i) (p i) • y i) =
        B.repr (PiTensorProduct.tprod ℂ z) p • PiTensorProduct.tprod ℂ y
      rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
      rw [Basis.piTensorProduct_repr_tprod_apply]
      simp only [RingHom.id_apply]
    have hm := tensorMap_mem V A hcommutant e E N s f x hx
    rw [hmap, LinearMap.smulRight_apply, map_smul] at hm
    have hm' := scalar_mem ((B.repr x p)⁻¹) _ hm
    simpa [smul_smul, hp] using hm'
  intro z
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    rw [map_smul]
    exact scalar_mem c _ (hpure y)
  | add z w hz hw => simpa using N.add_mem hz hw

theorem core_simple (e : ∀ j, V j) (E : Finset J)
    (he : ∀ j ∉ E, e j ≠ 0) [∀ j, Nontrivial (V j)]
    [∀ j, IsSimpleModule (A j) (V j)] (hcommutant : ScalarCommutant V A) :
    IsSimpleOrder (Submodule (actionAlgebra V A e E) (Core V e E)) := by
  classical
  letI : Nonempty (Level E) := ⟨⟨E, le_rfl⟩⟩
  letI : Nontrivial (Core V e E) := core_nontrivial V e E he
  apply (isSimpleOrder_iff _).mpr
  refine ⟨(Submodule.nontrivial_iff _).mpr inferInstance, fun N => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  obtain ⟨z, hz, hzero⟩ := (Submodule.ne_bot_iff N).mp hN
  obtain ⟨s, x, hx⟩ := Module.DirectLimit.exists_of z
  change stageInclusion V e E s x = z at hx
  have hxn : x ≠ 0 := by
    intro h; apply hzero; rw [← hx, h, map_zero]
  apply Submodule.eq_top_iff'.mpr
  intro w
  obtain ⟨t, y, hy⟩ := Module.DirectLimit.exists_of w
  change stageInclusion V e E t y = w at hy
  obtain ⟨r, hsr, htr⟩ := exists_ge_ge s t
  let xr := transition V e E s r hsr x
  have hxr : stageInclusion V e E r xr = z := by
    exact (LinearMap.congr_fun (inclusion_insert V e E s r hsr) x).trans hx
  have hxrn : xr ≠ 0 := by
    intro h; apply hzero; rw [← hxr, h, map_zero]
  have hm := stage_cyclic V A hcommutant e E N r xr hxrn (hxr.symm ▸ hz)
    (transition V e E t r htr y)
  have hyr := (LinearMap.congr_fun (inclusion_insert V e E t r htr) y).trans hy
  exact hyr ▸ hm

end Actions

theorem scalarCommutant_of_finiteLevel
    (A : Type a) [Ring A] [Algebra ℂ A]
    (W : Type v) [AddCommGroup W] [Module ℂ W] [Module A W]
    [IsScalarTower ℂ A W] [SMulCommClass A ℂ W] [IsSimpleModule A W]
    (L : Submodule ℂ W) [Module.Finite ℂ L] (hL : L ≠ ⊥)
    (hpreserve : ∀ f : Module.End A W, ∀ x ∈ L, f x ∈ L) :
    ∀ f : Module.End A W, ∃ c : ℂ, ∀ x, f x = c • x := by
  classical
  intro f
  haveI : Nontrivial L := (Submodule.nontrivial_iff_ne_bot).mpr hL
  let g : Module.End ℂ L :=
    { toFun := fun x => ⟨f x, hpreserve f x x.property⟩
      map_add' := fun x y => Subtype.ext (f.map_add x y)
      map_smul' := fun c x => Subtype.ext (by
        change f (c • (x : W)) = c • f (x : W)
        exact f.map_smul_of_tower c x) }
  obtain ⟨c, hc⟩ := g.exists_eigenvalue
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  let d : Module.End A W := f - c • LinearMap.id
  have hdx : d (x : W) = 0 := by
    have h := congrArg Subtype.val hx.apply_eq_smul
    change f (x : W) = c • (x : W) at h
    change f (x : W) - c • (x : W) = 0
    exact sub_eq_zero.mpr h
  have hd : d = 0 := by
    rcases d.injective_or_eq_zero with hinj | hz
    · have : (x : W) = 0 := hinj (hdx.trans d.map_zero.symm)
      exact False.elim (hx.2 (Subtype.ext this))
    · exact hz
  refine ⟨c, fun y => ?_⟩
  have h := congrArg (fun q : Module.End A W => q y) hd
  exact sub_eq_zero.mp h

end RestrictedTensorSimple
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RestrictedTensorProductFunctional
section






noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation
universe u v
variable {J : Type u} (V : J → Type v)
variable [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
variable (e : ∀ j, V j) (bad : Finset J) (ell : ∀ j, V j →ₗ[ℂ] ℂ)

def stageMultilinear (s : Finset J) : MultilinearMap (RingHom.id ℂ) (fun j : s => V j) ℂ :=
  (MultilinearMap.mkPiRing ℂ s (1 : ℂ)).compLinearMap (fun j => ell j)

@[simp] theorem stageMultilinear_apply (s : Finset J) (x : ∀ j : s, V j) :
    stageMultilinear V ell s x = ∏ j : s, ell j (x j) := by
  simp [stageMultilinear, MultilinearMap.mkPiRing_apply]

def stageFunctional (s : Finset J) : RestrictedTensorSimple.Stage V s →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift (stageMultilinear V ell s)

@[simp] theorem stageFunctional_pure (s : Finset J) (x : ∀ j : s, V j) :
    stageFunctional V ell s (PiTensorProduct.tprod ℂ x) = ∏ j : s, ell j (x j) := by
  simp [stageFunctional, PiTensorProduct.lift.tprod]

theorem stageFunctional_insert (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (s t : RestrictedTensorSimple.Level bad) (hst : s ≤ t) :
    (stageFunctional V ell t.val).comp (RestrictedTensorSimple.transition V e bad s t hst) =
      stageFunctional V ell s.val := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure, stageFunctional_pure]
  have he : ∀ j : t.val, (j : J) ∉ s.val → ell j (e j) = 1 := by
    intro j hj
    exact hnorm j (fun hb => hj (s.property hb))
  let f : J → ℂ := fun j => if h : j ∈ s.val then ell j (x ⟨j, h⟩) else 1
  have hleft : (∏ j : t.val, ell j
      (if h : (j : J) ∈ s.val then x ⟨j, h⟩ else e j)) = ∏ j : t.val, f j := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : (j : J) ∈ s.val
    · simp [f, hj]
    · simp [f, hj, he j hj]
  rw [hleft]
  change (∏ j : t.val, f j) = ∏ j : s.val, ell j (x j)
  rw [Finset.prod_coe_sort]
  have hprod : (∏ j ∈ t.val, f j) = ∏ j ∈ s.val, f j := by
    exact (Finset.prod_subset hst (fun j _ hj => by simp [f, hj])).symm
  rw [hprod, ← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro j _
  simp [f, j.property]

def productFunctional (hnorm : ∀ j ∉ bad, ell j (e j) = 1) :
    RestrictedTensorSimple.Core V e bad →ₗ[ℂ] ℂ :=
  Module.DirectLimit.lift ℂ _ _ _
    (fun s => stageFunctional V ell s.val)
    (fun s t hst x => LinearMap.congr_fun (stageFunctional_insert V e bad ell hnorm s t hst) x)

@[simp] theorem productFunctional_stage (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j) :
    productFunctional V e bad ell hnorm
      (RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ x)) =
        ∏ j : s.val, ell j (x j) := by
  unfold productFunctional RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of]
  exact stageFunctional_pure V ell s.val x

theorem stageFunctional_absorb (slot : bad) (c : ℂ)
    (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j) :
    stageFunctional V (Function.update ell slot.val (c • ell slot.val)) s.val
      (PiTensorProduct.tprod ℂ x) =
        c * stageFunctional V ell s.val (PiTensorProduct.tprod ℂ x) := by
  rw [stageFunctional_pure, stageFunctional_pure]
  let i : s.val := ⟨slot.val, s.property slot.property⟩
  have hi : (fun j : s.val => Function.update ell slot.val (c • ell slot.val) j (x j)) =
      Function.update (fun j : s.val => ell j (x j)) i (c * ell i (x i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [i, LinearMap.smul_apply, smul_eq_mul]
    · have hj' : j.val ≠ slot.val := by
        intro hh
        exact hj (Subtype.ext hh)
      simp [Function.update_of_ne hj, Function.update_of_ne hj']
  rw [hi, Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

theorem productFunctional_unique (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (L : RestrictedTensorSimple.Core V e bad →ₗ[ℂ] ℂ)
    (hL : ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j),
      L (RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ x)) =
        ∏ j : s.val, ell j (x j)) :
    L = productFunctional V e bad ell hnorm := by
  apply LinearMap.ext
  intro z
  letI : Nonempty (RestrictedTensorSimple.Level bad) := ⟨⟨bad, le_rfl⟩⟩
  obtain ⟨s, w, rfl⟩ := Module.DirectLimit.exists_of z
  have heq : L.comp (RestrictedTensorSimple.stageInclusion V e bad s) =
      (productFunctional V e bad ell hnorm).comp
        (RestrictedTensorSimple.stageInclusion V e bad s) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, hL,
      productFunctional_stage]
  exact LinearMap.congr_fun heq w

theorem absorb_reference_value (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (slot : bad) (c : ℂ) (j : J) (hj : j ∉ bad) :
    Function.update ell slot.val (c • ell slot.val) j (e j) = 1 := by
  have hjs : j ≠ slot.val := by
    intro h
    exact hj (h ▸ slot.property)
  rw [Function.update_of_ne hjs]
  exact hnorm j hj

theorem absorb_global_coefficient (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (slot : bad) (c : ℂ)
    (L : RestrictedTensorSimple.Core V e bad →ₗ[ℂ] ℂ)
    (hL : ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j),
      L (RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ x)) =
        c * ∏ j : s.val, ell j (x j)) :
    L = productFunctional V e bad (Function.update ell slot.val (c • ell slot.val))
      (fun j hj => absorb_reference_value V e bad ell hnorm slot c j hj) := by
  apply productFunctional_unique
  intro s x
  rw [hL]
  have h := stageFunctional_absorb V bad ell slot c s x
  simpa only [stageFunctional_pure] using h.symm

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ArchimedeanScalarEquivalence
section






noncomputable section
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ScalarAbsorption
universe u v
variable {A : Type u} {Q : Type v} (V : Q → Type)
  [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]

abbrev FullV : A ⊕ Q → Type
  | .inl _ => ℂ
  | .inr q => V q
instance (j : A ⊕ Q) : AddCommGroup (FullV V j) := by cases j <;> dsimp [FullV] <;> infer_instance
instance (j : A ⊕ Q) : Module ℂ (FullV V j) := by cases j <;> dsimp [FullV] <;> infer_instance

 def scalarEquiv (J : Type*) [Fintype J] : PiTensorProduct ℂ (fun _ : J => ℂ) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofLinearMap (PiTensorProduct.lift (MultilinearMap.mkPiRing ℂ J (1 : ℂ)))
    (LinearMap.toSpanSingleton ℂ _ (PiTensorProduct.tprod ℂ (fun _ => (1 : ℂ))))
    (by
      apply LinearMap.ext
      intro c
      simp [PiTensorProduct.lift.tprod])
    (by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearMap.id_apply, PiTensorProduct.lift.tprod, MultilinearMap.mkPiRing_apply,
        smul_eq_mul, mul_one, LinearMap.toSpanSingleton_apply]
      have h := (PiTensorProduct.tprod ℂ (s := fun _ : J => ℂ)).map_smul_univ x (fun _ => 1)
      simpa only [RingHom.id_apply, smul_eq_mul, mul_one] using h.symm)

 def split (s : Finset (A ⊕ Q)) : s ≃ s.toLeft ⊕ s.toRight where
  toFun j := match j with
    | ⟨.inl a, ha⟩ => .inl ⟨a, Finset.mem_toLeft.mpr ha⟩
    | ⟨.inr q, hq⟩ => .inr ⟨q, Finset.mem_toRight.mpr hq⟩
  invFun j := match j with
    | .inl a => ⟨.inl a.val, Finset.mem_toLeft.mp a.property⟩
    | .inr q => ⟨.inr q.val, Finset.mem_toRight.mp q.property⟩
  left_inv j := by rcases j with ⟨a | q, h⟩ <;> rfl
  right_inv j := by cases j <;> rfl

 def slotEquiv (s : Finset (A ⊕ Q)) (j : s.toLeft ⊕ s.toRight) :
    FullV V ((split s).symm j).val ≃ₗ[ℂ]
      FullV (fun q : s.toRight => V q.val) j := by
  cases j with
  | inl a => exact LinearEquiv.refl ℂ ℂ
  | inr q => exact LinearEquiv.refl ℂ (V q.val)

def stageEquiv (s : Finset (A ⊕ Q)) :
    RestrictedTensorSimple.Stage (FullV V) s ≃ₗ[ℂ] RestrictedTensorSimple.Stage V s.toRight :=
  (PiTensorProduct.reindex ℂ (fun j : s => FullV V j.val) (split s)).trans
    ((PiTensorProduct.congr (slotEquiv V s)).trans ((PiTensorProduct.tmulEquivDep ℂ
      (FullV (fun q : s.toRight => V q.val) : s.toLeft ⊕ s.toRight → Type)).symm.trans
      ((TensorProduct.congr (scalarEquiv s.toLeft) (LinearEquiv.refl ℂ _)).trans
        (TensorProduct.lid ℂ _))))

theorem stageEquiv_pure (s : Finset (A ⊕ Q))
    (x : ∀ j : s, FullV V j.val) :
    stageEquiv V s (PiTensorProduct.tprod ℂ x) =
      (∏ a : s.toLeft, x ⟨.inl a.val, Finset.mem_toLeft.mp a.property⟩) •
        PiTensorProduct.tprod ℂ (fun q : s.toRight =>
          x ⟨.inr q.val, Finset.mem_toRight.mp q.property⟩) := by
  simp only [stageEquiv, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.congr_tprod, PiTensorProduct.tmulEquivDep_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul]
  change (scalarEquiv s.toLeft (PiTensorProduct.tprod ℂ (fun a =>
    x ⟨.inl a.val, Finset.mem_toLeft.mp a.property⟩))) •
      PiTensorProduct.tprod ℂ (fun q : s.toRight => x ⟨.inr q.val, Finset.mem_toRight.mp q.property⟩) = _
  simp [scalarEquiv, PiTensorProduct.lift.tprod, MultilinearMap.mkPiRing_apply]

 instance level_nonempty {J : Type*} (E : Finset J) :
    Nonempty (RestrictedTensorSimple.Level E) := ⟨⟨E, le_rfl⟩⟩

variable [Fintype A]

abbrev fullReference (e : ∀ q, V q) : ∀ j : A ⊕ Q, FullV V j
  | .inl _ => 1
  | .inr q => e q

def fullBad (E : Finset Q) : Finset (A ⊕ Q) := Finset.univ.disjSum E

def rightLevel (E : Finset Q) (s : RestrictedTensorSimple.Level (fullBad (A := A) E)) :
    RestrictedTensorSimple.Level E :=
  ⟨s.val.toRight, by intro q hq; exact Finset.mem_toRight.mpr (s.property (by simp [fullBad, hq]))⟩

private theorem left_eq_univ (E : Finset Q)
    (s : RestrictedTensorSimple.Level (fullBad (A := A) E)) : s.val.toLeft = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro a
  exact Finset.mem_toLeft.mpr (s.property (by simp [fullBad]))

 theorem stageEquiv_insert (e : ∀ q, V q) (E : Finset Q)
    (s t : RestrictedTensorSimple.Level (fullBad (A := A) E)) (hst : s ≤ t) :
    (stageEquiv V t.val).toLinearMap.comp
      (RestrictedTensorSimple.transition (FullV V) (fullReference V e) (fullBad E) s t hst) =
    (RestrictedTensorSimple.transition V e E (rightLevel E s) (rightLevel E t)
      (Finset.toRight_subset_toRight hst)).comp (stageEquiv V s.val).toLinearMap := by
  classical
  letI : DecidableEq (A ⊕ Q) := fun a b => Classical.propDecidable (a = b)
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change stageEquiv V t.val
    (RestrictedTensorSimple.insert (FullV V) (fullReference V e) s.val t.val hst
      (PiTensorProduct.tprod ℂ x)) =
    RestrictedTensorSimple.insert V e s.val.toRight t.val.toRight _
      (stageEquiv V s.val (PiTensorProduct.tprod ℂ x))
  rw [RestrictedTensorSimple.insert_pure, stageEquiv_pure, stageEquiv_pure,
    map_smul, RestrictedTensorSimple.insert_pure]
  have hl : t.val.toLeft = s.val.toLeft := (left_eq_univ E t).trans (left_eq_univ E s).symm
  have hp : (∏ a : t.val.toLeft,
      (if h : (.inl a.val : A ⊕ Q) ∈ s.val then x ⟨.inl a.val, h⟩
       else fullReference V e (.inl a.val))) =
      ∏ a : s.val.toLeft, x ⟨.inl a.val, Finset.mem_toLeft.mp a.property⟩ := by
    have hm (a : A) : (.inl a : A ⊕ Q) ∈ s.val := s.property (by simp [fullBad])
    simp only [dif_pos (hm _)]
    exact Fintype.prod_equiv (Set.equivOfEq (congrArg (fun r : Finset A => (r : Set A)) hl))
      _ _ (by intro a; rfl)
  change ((∏ a : t.val.toLeft,
      (if h : (.inl a.val : A ⊕ Q) ∈ s.val then x ⟨.inl a.val, h⟩
       else fullReference V e (.inl a.val))) •
      PiTensorProduct.tprod ℂ (fun q : t.val.toRight =>
        if h : (.inr q.val : A ⊕ Q) ∈ s.val then x ⟨.inr q.val, h⟩
        else fullReference V e (.inr q.val))) =
      (∏ a : s.val.toLeft, x ⟨.inl a.val, Finset.mem_toLeft.mp a.property⟩) •
      PiTensorProduct.tprod ℂ (fun q : t.val.toRight =>
        if h : q.val ∈ s.val.toRight then x ⟨.inr q.val, Finset.mem_toRight.mp h⟩ else e q.val)
  rw [hp]
  congr 2
  funext q
  by_cases hq : q.val ∈ s.val.toRight
  · simp [Finset.mem_toRight.mp hq, hq]
  · simp [show (.inr q.val : A ⊕ Q) ∉ s.val from fun h => hq (Finset.mem_toRight.mpr h), hq,
      fullReference]

def absorb (e : ∀ q, V q) (E : Finset Q) :
    RestrictedTensorSimple.Core (FullV V) (fullReference V e) (fullBad (A := A) E) →ₗ[ℂ]
      RestrictedTensorSimple.Core V e E :=
  Module.DirectLimit.lift ℂ _ _ _
    (fun s => (RestrictedTensorSimple.stageInclusion V e E (rightLevel E s)).comp
      (stageEquiv V s.val).toLinearMap)
    (by
      intro s t hst x
      change ((RestrictedTensorSimple.stageInclusion V e E (rightLevel E t)).comp
        ((stageEquiv V t.val).toLinearMap.comp
          (RestrictedTensorSimple.transition (FullV V) (fullReference V e) (fullBad E) s t hst))) x = _
      rw [stageEquiv_insert V e E s t hst]
      exact Module.DirectLimit.of_f)

theorem absorb_stage (e : ∀ q, V q) (E : Finset Q)
    (s : RestrictedTensorSimple.Level (fullBad (A := A) E))
    (x : RestrictedTensorSimple.Stage (FullV V) s.val) :
    absorb V e E (RestrictedTensorSimple.stageInclusion (FullV V) (fullReference V e)
      (fullBad E) s x) =
    RestrictedTensorSimple.stageInclusion V e E (rightLevel E s) (stageEquiv V s.val x) := by
  unfold absorb RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of]
  rfl

theorem absorb_injective (e : ∀ q, V q) (E : Finset Q)
    (he : ∀ q ∉ E, e q ≠ 0) : Function.Injective (absorb (A := A) V e E) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨s, x, rfl⟩ := Module.DirectLimit.exists_of z
  change absorb V e E (RestrictedTensorSimple.stageInclusion (FullV V) (fullReference V e)
    (fullBad E) s x) = 0 at hz
  rw [absorb_stage] at hz
  have hx : stageEquiv V s.val x = 0 :=
    RestrictedTensorSimple.stageInclusion_injective V e E he (rightLevel E s)
      (hz.trans (map_zero _).symm)
  have hx0 : x = 0 := (stageEquiv V s.val).injective (hx.trans (map_zero _).symm)
  rw [hx0, map_zero]
  exact Submodule.zero_mem _

theorem absorb_surjective (e : ∀ q, V q) (E : Finset Q) :
    Function.Surjective (absorb (A := A) V e E) := by
  intro z
  obtain ⟨s, x, rfl⟩ := Module.DirectLimit.exists_of z
  let t : RestrictedTensorSimple.Level (fullBad (A := A) E) :=
    ⟨Finset.univ.disjSum s.val, Finset.disjSum_mono le_rfl s.property⟩
  have ht : t.val.toRight = s.val := Finset.toRight_disjSum
  let y : RestrictedTensorSimple.Stage V t.val.toRight :=
    Eq.mp (congrArg (RestrictedTensorSimple.Stage V) ht.symm) x
  refine ⟨RestrictedTensorSimple.stageInclusion (FullV V) (fullReference V e) (fullBad E) t
    ((stageEquiv V t.val).symm y), ?_⟩
  rw [absorb_stage, LinearEquiv.apply_symm_apply]
  have general (T S : Finset Q) (hTS : T = S) (hE : E ⊆ T) (hES : E ⊆ S)
      (x : RestrictedTensorSimple.Stage V S) :
      RestrictedTensorSimple.stageInclusion V e E ⟨T, hE⟩
        (Eq.mp (congrArg (RestrictedTensorSimple.Stage V) hTS.symm) x) =
        RestrictedTensorSimple.stageInclusion V e E ⟨S, hES⟩ x := by
    subst T
    rfl
  exact general t.val.toRight s.val ht (rightLevel E t).property s.property x

def equivalence (e : ∀ q, V q) (E : Finset Q)
    (he : ∀ q ∉ E, e q ≠ 0) :
    RestrictedTensorSimple.Core (FullV V) (fullReference V e) (fullBad (A := A) E) ≃ₗ[ℂ]
      RestrictedTensorSimple.Core V e E :=
  LinearEquiv.ofBijective (absorb V e E)
    ⟨absorb_injective V e E he, absorb_surjective V e E⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ScalarAbsorption

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RestrictedTensors.ExceptionalSetEquivalence
section






noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.RestrictedTensorSimple
variable {J : Type} (V : J → Type) [∀j, AddCommGroup (V j)] [∀j, Module ℂ (V j)]
variable (e : ∀j, V j) (B D : Finset J) (h : B = D)
def equalBadEquiv : Core V e B ≃ₗ[ℂ] Core V e D := by
  subst D
  exact LinearEquiv.refl ℂ _

theorem equalBadEquiv_stage (s : Level B) (x : Stage V s.val) :
    equalBadEquiv V e B D h (stageInclusion V e B s x) =
      stageInclusion V e D ⟨s.val, h ▸ s.property⟩ x := by
  subst D
  rfl
end DedekindZetaZeroFree.RestrictedTensorSimple

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ExteriorFactors.EulerInsertion
section






noncomputable section
open scoped Classical TensorProduct BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource
universe u v w
variable {I : Type u} (V : I → Type v) (W : I → Type w)
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (e : ∀ i, V i) (e' : ∀ i, W i)

theorem euler_insertion (s t : Finset I) (hst : s ⊆ t)
    (A : ∀ i, V i →ₗ[ℂ] W i) (b : I → ℂ)
    (hA : ∀ i ∈ t, i ∉ s → A i (e i) = b i • e' i) :
    (PiTensorProduct.map (fun i : t => A i)).comp
      (RestrictedTensorSimple.insert V e s t hst) =
    (∏ i ∈ t \ s, b i) •
      ((RestrictedTensorSimple.insert W e' s t hst).comp
        (PiTensorProduct.map (fun i : s => A i))) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, RestrictedTensorSimple.insert_pure, PiTensorProduct.map_tprod]
  have hp : (∏ i : t, if (i : I) ∈ s then (1 : ℂ) else b i) =
      ∏ i ∈ t \ s, b i := by
    change (∏ i : t, (fun j : I => if j ∈ s then (1 : ℂ) else b j) i) = _
    rw [← Finset.prod_subtype t (by simp) (fun j : I => if j ∈ s then (1 : ℂ) else b j)]
    simp only [Finset.sdiff_eq_filter, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    split_ifs <;> simp_all
  have hsmul := (PiTensorProduct.tprod ℂ (s := fun i : t => W i)).map_smul_univ
    (fun i : t => if (i : I) ∈ s then (1 : ℂ) else b i)
  simp only [RingHom.id_apply] at hsmul
  rw [← hp, ← hsmul]
  congr 1
  funext i
  by_cases hi : (i : I) ∈ s
  · simp only [dite_eq_left hi, ite_eq_left hi, one_smul]
  · simp only [dite_eq_right hi, ite_eq_right hi]
    exact hA i i.property hi

theorem euler_core_insertion (E : Finset I)
    (s t : RestrictedTensorSimple.Level E) (hst : s ≤ t)
    (A : ∀ i, V i →ₗ[ℂ] W i) (b : I → ℂ)
    (hA : ∀ i ∈ t.val, i ∉ s.val → A i (e i) = b i • e' i)
    (y : RestrictedTensorSimple.Stage V s.val) :
    RestrictedTensorSimple.stageInclusion W e' E t
      (PiTensorProduct.map (fun i : t.val => A i)
        (RestrictedTensorSimple.transition V e E s t hst y)) =
    (∏ i ∈ t.val \ s.val, b i) •
      RestrictedTensorSimple.stageInclusion W e' E s
        (PiTensorProduct.map (fun i : s.val => A i) y) := by
  have hm := LinearMap.congr_fun (euler_insertion V W e e' s.val t.val hst A b hA) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hm
  change RestrictedTensorSimple.stageInclusion W e' E t
    (PiTensorProduct.map (fun i : t.val => A i)
      (RestrictedTensorSimple.insert V e s.val t.val hst y)) = _
  rw [hm, map_smul]
  congr 1
  exact Module.DirectLimit.of_f

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompactSublevels.SchurLemma
section







section

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeRepresentationAlgebra

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

def algebra (ρ : Representation ℂ G V) : Subalgebra ℂ (Module.End ℂ V) :=
  Algebra.adjoin ℂ (Set.range ρ)

instance (ρ : Representation ℂ G V) : Module (algebra ρ) V :=
  Module.compHom V (algebra ρ).val.toRingHom

instance (ρ : Representation ℂ G V) : IsScalarTower ℂ (algebra ρ) V where
  smul_assoc c a v := rfl

instance (ρ : Representation ℂ G V) : SMulCommClass (algebra ρ) ℂ V where
  smul_comm a c v := a.val.map_smul c v

theorem simple (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    IsSimpleOrder (Submodule (algebra ρ) V) := by
  haveI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  apply (isSimpleOrder_iff _).mpr
  refine ⟨(Submodule.nontrivial_iff _).mpr inferInstance, fun N => ?_⟩
  let S : Subrepresentation ρ :=
    { toSubmodule := N.restrictScalars ℂ
      apply_mem_toSubmodule := by
        intro g v hv
        exact N.smul_mem ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ hv }
  rcases eq_bot_or_eq_top S with h | h
  · left
    ext v
    change v ∈ S ↔ v ∈ (⊥ : Submodule (algebra ρ) V)
    rw [h]
    rfl
  · right
    ext v
    change v ∈ S ↔ v ∈ (⊤ : Submodule (algebra ρ) V)
    rw [h]
    rfl

def intertwiner (ρ : Representation ℂ G V) (T : Module.End (algebra ρ) V) :
    ρ.IntertwiningMap ρ where
  toLinearMap := T.restrictScalars ℂ
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    exact T.map_smul ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ v

theorem scalar_commutant (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (U : Subgroup G) [Module.Finite ℂ (fixedSubmodule ρ U)]
    (hne : fixedSubmodule ρ U ≠ ⊥) :
    ∀ T : Module.End (algebra ρ) V, ∃ c : ℂ, ∀ v, T v = c • v := by
  letI := simple ρ
  letI : IsSimpleModule (algebra ρ) V := (isSimpleModule_iff (algebra ρ) V).mpr inferInstance
  apply RestrictedTensorSimple.scalarCommutant_of_finiteLevel
    (algebra ρ) V (fixedSubmodule ρ U) hne
  intro T v hv
  intro u
  have ht := (intertwiner ρ T).isIntertwining' u.val
  have hh := LinearMap.congr_fun ht v
  change T (ρ u.val v) = ρ u.val (T v) at hh
  rw [hv u] at hh
  exact hh.symm

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeRepresentationAlgebra

end

end

section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeRepresentationAlgebra
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

theorem scalar_commutant_of_compact_sublevels
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ) (K : CompactOpenLevel G)
    (hfinite : ∀ J : CompactOpenLevel G, J.toOpenSubgroup ≤ K.toOpenSubgroup →
      Module.Finite ℂ (fixedSubmodule ρ J.toOpenSubgroup.toSubgroup)) :
    ∀ T : Module.End (algebra ρ) V, ∃ c : ℂ, ∀ v, T v = c • v := by
  haveI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨U, hU⟩ := hρ v
  let J : CompactOpenLevel G :=
    ⟨U ⊓ K.toOpenSubgroup, by
      change IsCompact ((U : Set G) ∩ (K.toOpenSubgroup : Set G))
      exact K.isCompact.inter_left U.isClosed⟩
  have hJK : J.toOpenSubgroup ≤ K.toOpenSubgroup := inf_le_right
  letI := hfinite J hJK
  apply scalar_commutant ρ J.toOpenSubgroup.toSubgroup
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨v, ?_, hv⟩
  intro u
  exact hU u.val u.property.1

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeRepresentationAlgebra

end

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.TensorProducts.PureTensorSlotCancellation
section






noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation
universe u v
variable {J : Type u} [Fintype J] [DecidableEq J] {V : J → Type v}
variable [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

theorem pure_tensor_ne_zero (x : ∀ j, V j) (hx : ∀ j, x j ≠ 0) :
    PiTensorProduct.tprod ℂ x ≠ 0 := by
  let ell : ∀ j, Module.Dual ℂ (V j) := fun j =>
    Classical.choose (Module.Projective.exists_dual_eq_one ℂ (hx j))
  have hell : ∀ j, ell j (x j) = 1 := fun j =>
    Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ (hx j))
  let f : Module.Dual ℂ (PiTensorProduct ℂ V) :=
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ ell)
  have hfx : f (PiTensorProduct.tprod ℂ x) = 1 := by
    simp [f, PiTensorProduct.dualDistrib_apply, hell]
  intro hz
  rw [hz, map_zero] at hfx
  exact zero_ne_one hfx

theorem pure_tensor_coordinates_ne_zero (x : ∀ j, V j)
    (hx : PiTensorProduct.tprod ℂ x ≠ 0) (i : J) : x i ≠ 0 := by
  intro hz
  have he : (PiTensorProduct.tprod ℂ).toLinearMap x i (x i) =
      PiTensorProduct.tprod ℂ x := by
    simp only [MultilinearMap.toLinearMap_apply, Function.update_eq_self]
  rw [hz, map_zero] at he
  exact hx he.symm

theorem pure_tensor_slot_injective (x : ∀ j, V j) (i : J)
    (hx : ∀ j, j ≠ i → x j ≠ 0) :
    Function.Injective ((PiTensorProduct.tprod ℂ).toLinearMap x i) := by
  intro a b hab
  apply sub_eq_zero.mp
  by_contra hzne
  have hz : (PiTensorProduct.tprod ℂ).toLinearMap x i (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  apply pure_tensor_ne_zero (Function.update x i (a - b)) _ hz
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hzne
  · simpa only [Function.update_of_ne hj] using hx j hj

theorem pure_tensor_update_cancel (x : ∀ j, V j)
    (hx : PiTensorProduct.tprod ℂ x ≠ 0) (i : J) (z : V i)
    (he : PiTensorProduct.tprod ℂ (Function.update x i z) = PiTensorProduct.tprod ℂ x) :
    z = x i := by
  apply pure_tensor_slot_injective x i (fun j _ => pure_tensor_coordinates_ne_zero x hx j)
  simpa only [MultilinearMap.toLinearMap_apply, Function.update_eq_self] using he

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorStageFactorization
section






noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation
universe u v
variable {J : Type u} [Fintype J] [DecidableEq J] {V : J → Type v}
variable [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

theorem multilinear_factorization_of_normalized
    (m : MultilinearMap (RingHom.id ℂ) V ℂ) (W : ∀ j, Submodule ℂ (V j →ₗ[ℂ] ℂ))
    (hmem : ∀ x j, m.toLinearMap x j ∈ W j)
    (hdim : ∀ j, Module.finrank ℂ (W j) = 1)
    (ell : ∀ j, V j →ₗ[ℂ] ℂ) (hell : ∀ j, ell j ∈ W j)
    (x₀ : ∀ j, V j) (hnorm : ∀ j, ell j (x₀ j) = 1) :
    ∀ x, m x = m x₀ * ∏ j, ell j (x j) := by
  have slot (x : ∀ j, V j) (i : J) (y : V i) :
      m (Function.update x i y) = m (Function.update x i (x₀ i)) * ell i y := by
    have hn : (⟨ell i, hell i⟩ : W i) ≠ 0 := by
      intro h
      have hh := congrArg (fun f : W i => f.val (x₀ i)) h
      exact one_ne_zero (by simpa only [hnorm, ZeroMemClass.coe_zero, LinearMap.zero_apply] using hh)
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hdim i)
      (x := (⟨ell i, hell i⟩ : W i)) hn (⟨m.toLinearMap x i, hmem x i⟩ : W i)
    have hc' : c • ell i = m.toLinearMap x i := congrArg Subtype.val hc
    have hce : c = m (Function.update x i (x₀ i)) := by
      simpa only [LinearMap.smul_apply, hnorm, smul_eq_mul, mul_one,
        MultilinearMap.toLinearMap_apply] using congrArg (fun f : V i →ₗ[ℂ] ℂ => f (x₀ i)) hc'
    rw [← MultilinearMap.toLinearMap_apply, ← hc', LinearMap.smul_apply, smul_eq_mul, hce]
  have finite_product (s : Finset J) : ∀ x : ∀ j, V j,
      (∀ j, x j ≠ x₀ j → j ∈ s) → m x = m x₀ * ∏ j ∈ s, ell j (x j) := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      have he : x = x₀ := funext (fun j => by
        by_contra hn
        exact Finset.notMem_empty j (hx j hn))
      simp [he]
    | @insert i s hi ih =>
      intro x hx
      let y := Function.update x i (x₀ i)
      have hy : ∀ j, y j ≠ x₀ j → j ∈ s := by
        intro j hj
        have hji : j ≠ i := by
          intro h; subst j; exact hj (by simp [y])
        have hjx : x j ≠ x₀ j := by simpa only [y, Function.update_of_ne hji] using hj
        exact (Finset.mem_insert.mp (hx j hjx)).resolve_left hji
      have hp : (∏ j ∈ s, ell j (y j)) = ∏ j ∈ s, ell j (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := by intro h; subst j; exact hi hj
        simp only [y, Function.update_of_ne hji]
      have hs := slot x i (x i)
      rw [Function.update_eq_self] at hs
      rw [hs, ih y hy, hp, Finset.prod_insert hi]
      ring
  intro x
  exact finite_product Finset.univ x (fun j _ => Finset.mem_univ j)

variable {i : J}

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TensorFactorizationAndDetection
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation
universe u v
variable {J : Type u} (V : J → Type v)
variable [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
variable (e : ∀ j, V j) (bad : Finset J)
variable (L : RestrictedTensorSimple.Core V e bad →ₗ[ℂ] ℂ)

def coreStageMultilinear (s : RestrictedTensorSimple.Level bad) : MultilinearMap (RingHom.id ℂ) (fun j : s.val => V j) ℂ :=
  (L.comp (RestrictedTensorSimple.stageInclusion V e bad s)).compMultilinearMap
    (PiTensorProduct.tprod ℂ)

theorem core_factorization_one_scalar
    (W : ∀ j, Submodule ℂ (V j →ₗ[ℂ] ℂ))
    (hmem : ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j) (i : s.val),
      (coreStageMultilinear V e bad L s).toLinearMap x i ∈ W i)
    (hdim : ∀ j, Module.finrank ℂ (W j) = 1)
    (ell : ∀ j, V j →ₗ[ℂ] ℂ) (hell : ∀ j, ell j ∈ W j)
    (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (x₀ : ∀ j : bad, V j) (hx₀ : ∀ j : bad, ell j (x₀ j) = 1) :
    ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j),
      L (RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ x)) =
        L (RestrictedTensorSimple.stageInclusion V e bad ⟨bad, le_rfl⟩
          (PiTensorProduct.tprod ℂ x₀)) * ∏ j : s.val, ell j (x j) := by
  intro s x
  let b : RestrictedTensorSimple.Level bad := ⟨bad, le_rfl⟩
  let xs : ∀ j : s.val, V j := fun j => if h : (j : J) ∈ bad then x₀ ⟨j, h⟩ else e j
  have hxs (j : s.val) : ell j (xs j) = 1 := by
    dsimp only [xs]
    split_ifs with h
    · exact hx₀ ⟨j, h⟩
    · exact hnorm j h
  have hf := multilinear_factorization_of_normalized (coreStageMultilinear V e bad L s)
    (fun j : s.val => W j) (hmem s) (fun j => hdim j)
    (fun j : s.val => ell j) (fun j => hell j) xs hxs x
  have htrans : RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ xs) =
      RestrictedTensorSimple.stageInclusion V e bad b (PiTensorProduct.tprod ℂ x₀) := by
    have hinsert : RestrictedTensorSimple.transition V e bad b s s.property
        (PiTensorProduct.tprod ℂ x₀) = PiTensorProduct.tprod ℂ xs :=
      RestrictedTensorSimple.insert_pure V e bad s.val s.property x₀
    rw [← hinsert]
    exact Module.DirectLimit.of_f
  change L (RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ x)) =
    L (RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ xs)) *
      ∏ j : s.val, ell j (x j) at hf
  rw [htrans] at hf
  exact hf

theorem core_factorization_absorbed
    (W : ∀ j, Submodule ℂ (V j →ₗ[ℂ] ℂ))
    (hmem : ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j) (i : s.val),
      (coreStageMultilinear V e bad L s).toLinearMap x i ∈ W i)
    (hdim : ∀ j, Module.finrank ℂ (W j) = 1)
    (ell : ∀ j, V j →ₗ[ℂ] ℂ) (hell : ∀ j, ell j ∈ W j)
    (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (x₀ : ∀ j : bad, V j) (hx₀ : ∀ j : bad, ell j (x₀ j) = 1)
    (slot : bad) :
    let c := L (RestrictedTensorSimple.stageInclusion V e bad ⟨bad, le_rfl⟩
      (PiTensorProduct.tprod ℂ x₀))
    L = productFunctional V e bad (Function.update ell slot.val (c • ell slot.val))
      (fun j hj => absorb_reference_value V e bad ell hnorm slot c j hj) := by
  apply absorb_global_coefficient V e bad ell hnorm slot _ L
  exact core_factorization_one_scalar V e bad L W hmem hdim ell hell hnorm x₀ hx₀

theorem core_reference_detected
    (W : ∀ j, Submodule ℂ (V j →ₗ[ℂ] ℂ))
    (hmem : ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ j : s.val, V j) (i : s.val),
      (coreStageMultilinear V e bad L s).toLinearMap x i ∈ W i)
    (hdim : ∀ j, Module.finrank ℂ (W j) = 1)
    (ell : ∀ j, V j →ₗ[ℂ] ℂ) (hell : ∀ j, ell j ∈ W j)
    (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (x₀ : ∀ j : bad, V j) (hx₀ : ∀ j : bad, ell j (x₀ j) = 1)
    (hne : L ≠ 0) :
    L (RestrictedTensorSimple.stageInclusion V e bad ⟨bad, le_rfl⟩
      (PiTensorProduct.tprod ℂ x₀)) ≠ 0 := by
  intro hz
  apply hne
  apply LinearMap.ext
  intro z
  letI : Nonempty (RestrictedTensorSimple.Level bad) := ⟨⟨bad, le_rfl⟩⟩
  obtain ⟨s, w, rfl⟩ := Module.DirectLimit.exists_of z
  have hp : ∀ x : ∀ j : s.val, V j,
      L (RestrictedTensorSimple.stageInclusion V e bad s (PiTensorProduct.tprod ℂ x)) = 0 := by
    intro x
    rw [core_factorization_one_scalar V e bad L W hmem hdim ell hell hnorm x₀ hx₀, hz, zero_mul]
  change L (RestrictedTensorSimple.stageInclusion V e bad s w) = 0
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c x => simp only [map_smul, hp x, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.QuadraticCharacterKernelIndex
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve

theorem quadraticCharacter_quotient_card_two
    {G : Type*} [Group G] (ψ : G →* ℂˣ)
    (hsq : ∀ g, ψ g ^ 2 = 1) (hn : ψ ≠ 1) :
    Nat.card (G ⧸ ψ.ker) = 2 := by
  have hval : ∀ g, ((ψ g : ℂ)) ^ 2 = 1 := by
    intro g
    have := congrArg (fun u : ℂˣ => (u : ℂ)) (hsq g)
    simpa using this
  have hmem : ∀ g, ψ g = 1 ∨ ψ g = -1 := by
    intro g
    rcases sq_eq_one_iff.mp (hval g) with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  obtain ⟨g₀, hg₀⟩ : ∃ g, ψ g ≠ 1 := by
    obtain ⟨g, hg⟩ := DFunLike.exists_ne hn
    exact ⟨g, by simpa using hg⟩
  have hg₀' : ψ g₀ = -1 := (hmem g₀).resolve_left hg₀
  have hrange : Set.range ψ = ({1, -1} : Set ℂˣ) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      rcases hmem g with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨1, map_one ψ⟩
      · exact ⟨g₀, hg₀'⟩
  have hne : (1 : ℂˣ) ≠ -1 := fun h => by
    have h' : (1 : ℂ) = -1 := congrArg Units.val h
    norm_num at h'
  have hcard : Nat.card (Set.range ψ) = 2 := by
    rw [Nat.card_coe_set_eq, hrange, Set.ncard_pair hne]
  calc Nat.card (G ⧸ ψ.ker) = Nat.card (Set.range ψ) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    _ = 2 := hcard

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.QuadraticArtinCharacter
section







open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve

theorem quadraticCharacter_of_rayClassRealization
    {F : Type} [Field F] [NumberField F]
    (m : ClassFieldTheory.RayClassModulus F)
    (ψ : ClassFieldTheory.RayClassGroup m →* ℂˣ)
    (hsq : ∀ x, ψ x ^ 2 = 1) (hn : ψ ≠ 1)
    (R : ClassFieldTheory.RayClassSubgroupRealization F m ψ.ker) :
    ∃ χ : (R.extension ≃ₐ[F] R.extension) →* ℂˣ,
      Function.Injective χ ∧
      (∀ σ, χ σ ^ 2 = 1) ∧
      (∀ x : ClassFieldTheory.RayClassGroup m, χ (R.artin x) = ψ x) ∧
      Module.finrank F R.extension = 2 := by
  classical
  let e : (ClassFieldTheory.RayClassGroup m ⧸ ψ.ker) ≃*
      (R.extension ≃ₐ[F] R.extension) :=
    ClassFieldTheory.rayClassSubgroupQuotientEquiv F m ψ.ker R
  let j : (ClassFieldTheory.RayClassGroup m ⧸ ψ.ker) ≃* ψ.range :=
    QuotientGroup.quotientKerEquivRange ψ
  let χ₀ : (R.extension ≃ₐ[F] R.extension) →* ψ.range :=
    j.toMonoidHom.comp e.symm.toMonoidHom
  let χ : (R.extension ≃ₐ[F] R.extension) →* ℂˣ :=
    ψ.range.subtype.comp χ₀
  have hval : ∀ σ, χ σ = (χ₀ σ : ℂˣ) := fun σ => rfl
  have he : ∀ x : ClassFieldTheory.RayClassGroup m,
      e (QuotientGroup.mk x) = R.artin x := by
    intro x
    have : QuotientGroup.quotientKerEquivOfSurjective R.artin R.artin_surjective
        (QuotientGroup.mk x) = R.artin x := by
      change (QuotientGroup.kerLift R.artin) (QuotientGroup.mk x) = R.artin x
      rw [QuotientGroup.kerLift_mk]
    simpa only [e, ClassFieldTheory.rayClassSubgroupQuotientEquiv, MulEquiv.trans_apply,
      QuotientGroup.quotientMulEquivOfEq_mk] using this
  have hj : ∀ x : ClassFieldTheory.RayClassGroup m,
      j (QuotientGroup.mk x) = ⟨ψ x, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ := by
    intro x
    change (QuotientGroup.quotientKerEquivRange ψ) (QuotientGroup.mk x) =
      ψ.rangeRestrict x
    rfl
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : χ₀ a = χ₀ b := Subtype.ext hab
    exact e.symm.injective (j.injective h1)
  · intro σ
    obtain ⟨x, hx⟩ := (χ₀ σ).2
    rw [hval σ, ← hx, hsq x]
  · intro x
    have hsymm : e.symm (R.artin x) = QuotientGroup.mk x := by
      rw [← he x, MulEquiv.symm_apply_apply]
    have h1 : χ₀ (R.artin x) = ⟨ψ x, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩ := by
      rw [show χ₀ (R.artin x) = j (e.symm (R.artin x)) from rfl, hsymm, hj x]
    rw [hval (R.artin x), h1]
  · have hcard : Nat.card (ClassFieldTheory.RayClassGroup m ⧸ ψ.ker) = 2 :=
      quadraticCharacter_quotient_card_two ψ hsq hn
    have hgal : Nat.card (R.extension ≃ₐ[F] R.extension) = 2 :=
      (Nat.card_congr e.symm.toEquiv).trans hcard
    rw [← IsGalois.card_aut_eq_finrank F R.extension]
    exact hgal

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Algebra.RootsOfUnityEulerPolynomial
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped BigOperators

theorem rootsEulerPolynomial (f : ℕ) (hf : 0 < f) (x : ℂ) :
    letI : NeZero f := ⟨Nat.ne_of_gt hf⟩
    letI : Fintype (rootsOfUnity f ℂ) := Fintype.ofFinite _
    ∏ ζ : rootsOfUnity f ℂ, (1 - (ζ.val : ℂ) * x) = 1 - x ^ f := by
  classical
  letI : NeZero f := ⟨Nat.ne_of_gt hf⟩
  letI : Fintype (rootsOfUnity f ℂ) := Fintype.ofFinite _
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ f
  let g : Fin f → rootsOfUnity f ℂ := fun i => hζ.toRootsOfUnity ^ (i : ℕ)
  have hg (i : Fin f) : ((g i).val : ℂ) = ζ ^ (i : ℕ) := by
    simp [g, IsPrimitiveRoot.toRootsOfUnity]
  have hbij : Function.Bijective g := by
    constructor
    · intro i j hij
      apply Fin.ext
      apply hζ.pow_inj i.isLt j.isLt
      simpa only [hg] using congrArg (fun z : rootsOfUnity f ℂ => (z.val : ℂ)) hij
    · intro z
      have hz : (z.val : ℂ) ^ f = 1 := by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
          congrArg Units.val ((mem_rootsOfUnity f z.val).mp z.property)
      obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one hz
      refine ⟨⟨i, hi⟩, ?_⟩
      apply Subtype.ext
      apply Units.ext
      simpa only [hg] using he
  let e : Fin f ≃ rootsOfUnity f ℂ := Equiv.ofBijective g hbij
  have hp := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_sub_C_eq_prod hζ hf (rfl : x ^ f = x ^ f))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_C, Polynomial.eval_prod] at hp
  calc
    _ = ∏ i : Fin f, (1 - ζ ^ (i : ℕ) * x) := by
      symm
      apply Fintype.prod_equiv e
      intro i
      simp only [e, Equiv.ofBijective_apply, hg]
    _ = ∏ i ∈ Finset.range f, (1 - ζ ^ i * x) := Fin.prod_univ_eq_prod_range (fun i => 1 - ζ ^ i * x) f
    _ = 1 - x ^ f := hp.symm

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.FiniteAbelian.RegularCharacterEulerPolynomial
section







namespace DedekindZetaZeroFree.AbelianQuotient

open scoped BigOperators

theorem regularCharacterDeterminant
    {G : Type*} [CommGroup G] [Finite G] (g : G) (x : ℂ) :
    ∏ ρ : ComplexDual G, (1 - (ρ g : ℂ) * x) =
      (1 - x ^ orderOf g) ^ (Nat.card G / orderOf g) := by
  classical
  have hf := dualEvaluation_orderOf_pos g
  letI : NeZero (orderOf g) := ⟨Nat.ne_of_gt hf⟩
  letI : Fintype (rootsOfUnity (orderOf g) ℂ) := Fintype.ofFinite _
  let e : ComplexDual G → rootsOfUnity (orderOf g) ℂ := fun ρ =>
    ⟨ρ g, (mem_rootsOfUnity _ _).mpr (dualEvaluation_pow_orderOf g ρ)⟩
  have hcard (ζ : rootsOfUnity (orderOf g) ℂ) :
      Fintype.card {ρ : ComplexDual G // e ρ = ζ} = Nat.card G / orderOf g := by
    rw [← Nat.card_eq_fintype_card]
    have he : {ρ : ComplexDual G // e ρ = ζ} ≃ {ρ : ComplexDual G // ρ g = ζ.val} :=
      Equiv.subtypeEquivRight (fun ρ => by simp [e, Subtype.ext_iff])
    rw [Nat.card_congr he]
    exact dualEvaluationFibers g ζ.val ((mem_rootsOfUnity _ _).mp ζ.property)
  calc
    ∏ ρ : ComplexDual G, (1 - (ρ g : ℂ) * x) =
        ∏ ζ : rootsOfUnity (orderOf g) ℂ, ∏ _ρ : {ρ : ComplexDual G // e ρ = ζ},
          (1 - (ζ.val : ℂ) * x) :=
      (Fintype.prod_fiberwise' e (fun ζ => 1 - (ζ.val : ℂ) * x)).symm
    _ = ∏ ζ : rootsOfUnity (orderOf g) ℂ,
          (1 - (ζ.val : ℂ) * x) ^ (Nat.card G / orderOf g) := by
      apply Finset.prod_congr rfl
      intro ζ _
      simp only [Finset.prod_const, Finset.card_univ, hcard]
    _ = (∏ ζ : rootsOfUnity (orderOf g) ℂ, (1 - (ζ.val : ℂ) * x)) ^
          (Nat.card G / orderOf g) := Finset.prod_pow _ _ _
    _ = (1 - x ^ orderOf g) ^ (Nat.card G / orderOf g) := by
      rw [rootsEulerPolynomial (orderOf g) hf x]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.InertiaCharacterEulerPolynomial
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped BigOperators Classical

theorem inertiaCharacterDeterminant
    {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) (g : G) (x : ℂ) :
    let f := orderOf ((QuotientGroup.mk' H) g)
    ∏ ρ : ComplexDual G, (1 - (if H ≤ ρ.ker then (ρ g : ℂ) else 0) * x) =
      (1 - x ^ f) ^ (Nat.card (G ⧸ H) / f) := by
  dsimp only
  classical

  let e1 : {ρ : ComplexDual G // H ≤ ρ.ker} ≃ (MonoidHom.domRestrictHom H ℂˣ).ker :=
    { toFun := fun ρ => ⟨ρ.val, by
        rw [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply, MonoidHom.domRestrict_eq_one_iff]
        intro y hy; exact ρ.property hy⟩
      invFun := fun ρ => ⟨ρ.val, by
        intro y hy
        have h := ρ.property
        rw [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply, MonoidHom.domRestrict_eq_one_iff] at h
        exact h y hy⟩
      left_inv := fun ρ => rfl
      right_inv := fun ρ => rfl }
  let e : {ρ : ComplexDual G // H ≤ ρ.ker} ≃ ComplexDual (G ⧸ H) :=
    e1.trans (MonoidHom.domRestrictHomKerEquiv ℂˣ H).toEquiv

  have heval : ∀ (ρ : {ρ : ComplexDual G // H ≤ ρ.ker}),
      (e ρ) ((QuotientGroup.mk' H) g) = ρ.val g := by
    intro ρ
    change (MonoidHom.domRestrictHomKerEquiv ℂˣ H (e1 ρ)) (g : G ⧸ H) = ρ.val g
    rw [MonoidHom.domRestrictHomKerEquiv_apply_coe]
    rfl

  have hprod : (∏ ρ : ComplexDual G, (1 - (if H ≤ ρ.ker then (ρ g : ℂ) else 0) * x))
      = ∏ ρ : {ρ : ComplexDual G // H ≤ ρ.ker}, (1 - (ρ.val g : ℂ) * x) := by
    refine Finset.prod_congr_set {ρ : ComplexDual G | H ≤ ρ.ker}
      (fun ρ : ComplexDual G => (1 - (if H ≤ ρ.ker then (ρ g : ℂ) else 0) * x))
      (fun ρ : {ρ : ComplexDual G // H ≤ ρ.ker} => (1 - (ρ.val g : ℂ) * x)) ?_ ?_
    · intro ρ hρ
      by_cases hp : H ≤ ρ.ker
      · rw [if_pos hp]
      · exact absurd (show H ≤ ρ.ker from hρ) hp
    · intro ρ hρ
      by_cases hp : H ≤ ρ.ker
      · exact absurd hp (show ¬ (H ≤ ρ.ker) from hρ)
      · rw [if_neg hp]; ring
  rw [hprod]
  have hstep : (∏ ρ : {ρ : ComplexDual G // H ≤ ρ.ker}, (1 - (ρ.val g : ℂ) * x))
      = ∏ τ : ComplexDual (G ⧸ H), (1 - (τ ((QuotientGroup.mk' H) g) : ℂ) * x) := by
    rw [← Equiv.prod_comp e (fun τ : ComplexDual (G ⧸ H) =>
        1 - (τ ((QuotientGroup.mk' H) g) : ℂ) * x)]
    apply Finset.prod_congr rfl
    intro ρ _
    rw [heval]
  rw [hstep]
  exact regularCharacterDeterminant ((QuotientGroup.mk' H) g) x

end DedekindZetaZeroFree.AbelianQuotient

end
