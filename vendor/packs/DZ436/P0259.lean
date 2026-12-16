-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0255
public import DZ436.P0254
public import Mathlib

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalFieldInverseSubstitution
section







open scoped Valued Topology ENNReal WithZeroTopology
open MeasureTheory
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport
open KPLocalPrincipalSeries
noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
private lemma no_atoms (μ : Measure K) [μ.IsAddHaarMeasure] : NullSingletonClass μ := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  infer_instance
private lemma units_borel : BorelSpace Kˣ := by
  constructor
  unfold Units.instMeasurableSpace
  rw [‹BorelSpace K›.measurable_eq, ← borel_comap]
  rw [← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]
private lemma haar (μ : Measure K) [μ.IsAddHaarMeasure] : (KPCubicHaar.multiplicativeHaar K μ).IsHaarMeasure := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hc : IsCompact (KPCubicUnitIndices.Integers K : Set K) :=
    IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have ho : IsOpen (KPCubicUnitIndices.Integers K : Set K) := Valued.isOpen_integer K
  have hp : 0 < μ (KPCubicUnitIndices.Integers K : Set K) :=
    ho.measure_pos (μ := μ) ⟨0, by simp⟩
  exact (kp_rankone_cubic_haar_power_measure K μ _
    (ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hc.measure_lt_top.ne).symm).1
private lemma abs_measurable : Measurable (KPCubicHaar.abs K) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  apply ContinuousOn.measurable_of_countable_compl (s := ({0} : Set K)ᶜ)
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx0 : x ≠ 0 := by simpa using hx
    have hv : ValuativeRel.valuation K x ≠ 0 := by simpa using hx0
    have he : ∀ᶠ y in 𝓝 x, ValuativeRel.valuation K y = ValuativeRel.valuation K x :=
      (WithZeroTopology.tendsto_of_ne_zero hv).mp
        (IsValuativeTopology.continuous_valuation.continuousAt :
          ContinuousAt (ValuativeRel.valuation K) x)
    apply (continuousAt_const (y := KPCubicHaar.abs K x)).congr
    filter_upwards [he] with y hy
    have hy0 : y ≠ 0 := by intro h; simp [h] at hy; exact hv hy.symm
    simp [KPCubicHaar.abs, hx0, hy0, hy]
  · simp

theorem inverse_substitution
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (g : K → ℂ) (G : Kˣ → ℂ) (hg : Integrable g μ)
    (hG : ∀ v : Kˣ, g (-((v⁻¹ : Kˣ) : K)) = (KPCubicHaar.abs K (v : K) : ℂ) * G v) :
    Integrable G (KPCubicHaar.multiplicativeHaar K μ) ∧
      (∫ x : K, g x ∂μ) = ∫ v : Kˣ, G v ∂KPCubicHaar.multiplicativeHaar K μ := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI := units_borel K
  letI := no_atoms K μ
  letI := haar K μ
  let D : K → ℝ≥0∞ := fun x => ENNReal.ofReal ((KPCubicHaar.abs K x)⁻¹)
  let f : K → ℂ := fun x => (KPCubicHaar.abs K x : ℂ) * g x
  have hD : Measurable D := (abs_measurable K).inv.ennreal_ofReal
  have hc : (fun x => (D x).toReal • f x) =ᵐ[μ] g := by
    filter_upwards [μ.ae_ne 0] with x hx
    have hp := KPCubicHaar.abs_pos K hx
    simp [D, f, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
      Complex.real_smul, ← mul_assoc, hp.ne']
  have hf : Integrable f (μ.withDensity D) := by
    apply (integrable_withDensity_iff_integrable_smul' hD (by simp [D])).mpr
    exact hg.congr hc.symm
  have hi : (∫ x, f x ∂μ.withDensity D) = ∫ x, g x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hD (by simp [D])]
    exact integral_congr_ae hc
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  have hr : μ.restrict (Set.range (Units.val : Kˣ → K)) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [μ.ae_ne 0] with x hx
    exact ⟨Units.mk0 x hx, rfl⟩
  have hmap : Measure.map (Units.val : Kˣ → K) (KPCubicHaar.multiplicativeHaar K μ) =
      μ.withDensity D := by
    change Measure.map Units.val ((μ.withDensity D).comap Units.val) = _
    rw [ev.map_comap, restrict_withDensity ev.measurableSet_range, hr]
  have hF : Integrable (fun v : Kˣ => f (v : K)) (KPCubicHaar.multiplicativeHaar K μ) := by
    exact (ev.integrable_map_iff (g := f)).mp (hmap.symm ▸ hf)
  have hI : (∫ v : Kˣ, f (v : K) ∂KPCubicHaar.multiplicativeHaar K μ) = ∫ x, g x ∂μ := by
    rw [← ev.integral_map, hmap, hi]
  have hneg : KPCubicHaar.abs K (-1 : K) = 1 := by
    have hh : 0 ≤ KPCubicHaar.abs K (-1 : K) := (KPCubicHaar.abs_pos K (by simp)).le
    have he := KPCubicHaar.abs_mul K (-1 : K) (-1 : K)
    simp only [neg_mul_neg, one_mul, KPCubicHaar.abs_one] at he
    nlinarith
  have heq (v : Kˣ) : f ((-v⁻¹ : Kˣ) : K) = G v := by
    have hp := KPCubicHaar.abs_pos K v.ne_zero
    have ha : KPCubicHaar.abs K (-((v⁻¹ : Kˣ) : K)) = (KPCubicHaar.abs K (v : K))⁻¹ := by
      rw [neg_eq_neg_one_mul, KPCubicHaar.abs_mul, hneg, one_mul,
        Units.val_inv_eq_inv_val, KPCubicHaar.abs_inv]
    simp only [f, Units.val_neg, hG, ha, Complex.ofReal_inv]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hp.ne'), one_mul]
  have hinv : (KPCubicHaar.multiplicativeHaar K μ).IsInvInvariant := by
    letI : (Valued.v (R := K)).RankOne :=
      { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
          MonoidWithZeroHom.ValueGroup₀.embedding
        strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
          MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
    haveI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    haveI : SecondCountableTopology K := inferInstance
    haveI : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
    haveI : (KPCubicHaar.multiplicativeHaar K μ).Regular := inferInstance
    infer_instance
  letI := hinv
  have htrans := (hF.comp_mul_left (-1 : Kˣ)).comp_inv
  have htransI := integral_inv_eq_self (fun v : Kˣ => f ((-1 * v : Kˣ) : K))
    (KPCubicHaar.multiplicativeHaar K μ)
  simp only [neg_one_mul] at htrans htransI
  simp only [heq] at htrans htransI
  refine ⟨htrans, ?_⟩
  rw [htransI]
  have hn := integral_mul_left_eq_self (μ := KPCubicHaar.multiplicativeHaar K μ)
    (fun v : Kˣ => f (v : K)) (-1 : Kˣ)
  simpa only [neg_one_mul] using hI.symm.trans hn.symm

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGLAffineCoordinates
section






section

noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AffineLie
open MeasureTheory Topology
open scoped Matrix.Norms.Operator Manifold ContDiff

abbrev RawGroup := Matrix.ProjGenLinGroup (Fin 2) ℂ
abbrev RawCoordinates := Fin 6 → ℝ

local instance : TopologicalSpace RawGroup := inferInstanceAs
  (TopologicalSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))
local instance : IsTopologicalGroup RawGroup := inferInstanceAs
  (IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

def rawComplexCoordinates (x : RawCoordinates) : Fin 3 → ℂ :=
  ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩]

def rawMatrix (x : RawCoordinates) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, rawComplexCoordinates x 1; rawComplexCoordinates x 2, 1 + rawComplexCoordinates x 0]

def rawDelta (x : RawCoordinates) : ℂ :=
  1 + rawComplexCoordinates x 0 - rawComplexCoordinates x 1 * rawComplexCoordinates x 2

theorem rawMatrix_det (x : RawCoordinates) : (rawMatrix x).det = rawDelta x := by
  simp [rawMatrix, rawDelta, Matrix.det_fin_two]

structure NormalizedChart (h : OpenPartialHomeomorph RawCoordinates RawGroup) : Prop where
  source : h.source = {x | rawDelta x ≠ 0}
  target : h.target = {g | g.out.val 0 0 ≠ 0}
  displayed : ∀ (x : RawCoordinates) (hx : rawDelta x ≠ 0), h x =
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero (rawMatrix x)
      (by rwa [rawMatrix_det]))

def rawRatios (a : Matrix (Fin 2) (Fin 2) ℂ) : RawCoordinates :=
  let u := a 1 1 / a 0 0 - 1
  let b := a 0 1 / a 0 0
  let c := a 1 0 / a 0 0
  ![u.re, u.im, b.re, b.im, c.re, c.im]

def rawMultiply (p : RawCoordinates × RawCoordinates) : RawCoordinates :=
  rawRatios (rawMatrix p.1 * rawMatrix p.2)

end DedekindZetaZeroFree.PGLComplex.AffineLie

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AffineLie
open MeasureTheory Topology Set
open scoped Matrix.Norms.Operator Manifold ContDiff
local instance translationJacobianTopology : TopologicalSpace RawGroup := inferInstanceAs
  (TopologicalSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))
local instance translationJacobianTopologicalGroup : IsTopologicalGroup RawGroup := inferInstanceAs
  (IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

private theorem tj_rawMatrix_rawRatios (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : a 0 0 ≠ 0) :
    rawMatrix (rawRatios a) = (a 0 0)⁻¹ • a := by
  have h0 : rawComplexCoordinates (rawRatios a) 0 = a 1 1 / a 0 0 - 1 := by
    apply Complex.ext <;> simp [rawComplexCoordinates, rawRatios]
  have h1 : rawComplexCoordinates (rawRatios a) 1 = a 0 1 / a 0 0 := by
    apply Complex.ext <;> simp [rawComplexCoordinates, rawRatios]
  have h2 : rawComplexCoordinates (rawRatios a) 2 = a 1 0 / a 0 0 := by
    apply Complex.ext <;> simp [rawComplexCoordinates, rawRatios]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawMatrix, h0, h1, h2, Matrix.smul_apply, ha, div_eq_mul_inv, mul_comm]

private theorem tj_rawDelta_rawRatios (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : a 0 0 ≠ 0) :
    rawDelta (rawRatios a) = a.det / (a 0 0) ^ 2 := by
  rw [← rawMatrix_det, tj_rawMatrix_rawRatios a ha, Matrix.det_smul]
  simp [Fintype.card_fin, div_eq_mul_inv, mul_comm]

private theorem tj_rawDelta_multiply (x y : RawCoordinates)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    rawDelta (rawMultiply (x, y)) = rawDelta x * rawDelta y /
      (1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2) ^ 2 := by
  have h00 : (rawMatrix x * rawMatrix y) 0 0 =
      1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, rawMatrix]
  rw [rawMultiply, tj_rawDelta_rawRatios _ (h00 ▸ hxy), Matrix.det_mul,
    rawMatrix_det, rawMatrix_det, h00]

private theorem tj_rawMultiply_mem_source
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    (x y : RawCoordinates) (hx : x ∈ h.source) (hy : y ∈ h.source)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    rawMultiply (x, y) ∈ h.source := by
  rw [hn.source] at hx hy ⊢
  change rawDelta (rawMultiply (x,y)) ≠ 0
  rw [tj_rawDelta_multiply x y hxy]
  exact div_ne_zero (mul_ne_zero hx hy) (pow_ne_zero 2 hxy)

private theorem tj_rawMultiply_chart
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    (x y : RawCoordinates) (hx : x ∈ h.source) (hy : y ∈ h.source)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    h (rawMultiply (x, y)) = h x * h y := by
  have hx' : rawDelta x ≠ 0 := by simpa [hn.source] using hx
  have hy' : rawDelta y ≠ 0 := by simpa [hn.source] using hy
  have hm := tj_rawMultiply_mem_source h hn x y hx hy hxy
  have hm' : rawDelta (rawMultiply (x, y)) ≠ 0 := by simpa [hn.source] using hm
  set_option backward.isDefEq.respectTransparency false in
    simp only [hn.displayed _ hm', hn.displayed _ hx', hn.displayed _ hy']
  rw [← map_mul Matrix.ProjGenLinGroup.mk]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  have h00 : (rawMatrix x * rawMatrix y) 0 0 =
      1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, rawMatrix]
  have hnz : (rawMatrix x * rawMatrix y) 0 0 ≠ 0 := h00 ▸ hxy
  refine ⟨Units.mk0 ((rawMatrix x * rawMatrix y) 0 0) hnz, Units.ext ?_⟩
  change rawMatrix (rawMultiply (x,y)) *
    Matrix.scalar (Fin 2) ((rawMatrix x * rawMatrix y) 0 0) = rawMatrix x * rawMatrix y
  rw [rawMultiply, tj_rawMatrix_rawRatios _ hnz]
  ext i j
  simp [Matrix.mul_diagonal, smul_eq_mul, hnz]
  field_simp

private theorem tj_rawMultiply_inverse_chart
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    (x y : RawCoordinates) (hx : x ∈ h.source) (hy : y ∈ h.source)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    h.symm (h x * h y) = rawMultiply (x, y) := by
  rw [← tj_rawMultiply_chart h hn x y hx hy hxy]
  exact h.left_inv (tj_rawMultiply_mem_source h hn x y hx hy hxy)

private theorem tj_zero_mem (h : OpenPartialHomeomorph RawCoordinates RawGroup)
    (hn : NormalizedChart h) : (0 : RawCoordinates) ∈ h.source := by
  simp [hn.source, rawDelta, rawComplexCoordinates, Complex.mk_eq_add_mul_I]

private theorem tj_chart_zero (h : OpenPartialHomeomorph RawCoordinates RawGroup)
    (hn : NormalizedChart h) : h 0 = 1 := by
  set_option backward.isDefEq.respectTransparency false in
    rw [hn.displayed 0 (by simp [rawDelta, rawComplexCoordinates, Complex.mk_eq_add_mul_I])]
  rw [← map_one Matrix.ProjGenLinGroup.mk]
  congr 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rawMatrix, rawComplexCoordinates, Complex.mk_eq_add_mul_I]

private theorem tj_multiply_zero (x : RawCoordinates) : rawMultiply (x, 0) = x := by
  ext i
  fin_cases i <;> simp [rawMultiply, rawRatios, rawMatrix, rawComplexCoordinates,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.mk_eq_add_mul_I]

private theorem tj_eventually_chart (h : OpenPartialHomeomorph RawCoordinates RawGroup)
    (hn : NormalizedChart h) (x : RawCoordinates) (hx : x ∈ h.source) :
    (fun y => h.symm (h x * h y)) =ᶠ[𝓝 (0 : RawCoordinates)]
      (fun y => rawMultiply (x, y)) := by
  have hc : Continuous (fun y : RawCoordinates =>
      1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2) := by
    simp [rawComplexCoordinates, Complex.mk_eq_add_mul_I]
    fun_prop
  have he : ∀ᶠ y in 𝓝 (0 : RawCoordinates),
      1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0 :=
    hc.continuousAt.eventually_ne (by simp [rawComplexCoordinates, Complex.mk_eq_add_mul_I])
  filter_upwards [he, h.open_source.mem_nhds (tj_zero_mem h hn)] with y hy hy'
  exact tj_rawMultiply_inverse_chart h hn x y hx hy' hy

private theorem tj_eventually_comp (h : OpenPartialHomeomorph RawCoordinates RawGroup)
    (hn : NormalizedChart h) (g : RawGroup) (x z : RawCoordinates)
    (hx : x ∈ h.source) (hz : z ∈ h.source) (hgz : h z = g * h x) :
    (fun y => h.symm (g * h (rawMultiply (x, y)))) =ᶠ[𝓝 (0 : RawCoordinates)]
      (fun y => rawMultiply (z, y)) := by
  have he (a : RawCoordinates) : ∀ᶠ y in 𝓝 (0 : RawCoordinates),
      1 + rawComplexCoordinates a 1 * rawComplexCoordinates y 2 ≠ 0 := by
    have hc : Continuous (fun y : RawCoordinates =>
        1 + rawComplexCoordinates a 1 * rawComplexCoordinates y 2) := by
      simp [rawComplexCoordinates, Complex.mk_eq_add_mul_I]
      fun_prop
    exact hc.continuousAt.eventually_ne (by simp [rawComplexCoordinates,
      Complex.mk_eq_add_mul_I])
  filter_upwards [he x, he z, h.open_source.mem_nhds (tj_zero_mem h hn)] with y hyx hyz hy
  rw [tj_rawMultiply_chart h hn x y hx hy hyx, ← mul_assoc, ← hgz]
  exact tj_rawMultiply_inverse_chart h hn z y hz hy hyz

private theorem tj_translation_diff
    (h : OpenPartialHomeomorph RawCoordinates RawGroup)
    [C : ChartedSpace RawCoordinates RawGroup]
    [LieGroup (𝓘(ℝ, RawCoordinates)) (↑(⊤ : ℕ∞) : ℕ∞ω) RawGroup]
    (hchart : ∀ g, C.chartAt g =
      (h.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).symm)
    (g : RawGroup) (x : RawCoordinates) (hx : x ∈ h.source)
    (hgx : g * h x ∈ h.target) :
    DifferentiableAt ℝ (fun y => h.symm (g * h y)) x := by
  let e := (chartAt RawCoordinates g).symm.trans (chartAt RawCoordinates (1 : RawGroup))
  have he : e ∈ contDiffGroupoid (↑(⊤ : ℕ∞) : ℕ∞ω) (𝓘(ℝ, RawCoordinates)) :=
    StructureGroupoid.compatible _ (chart_mem_atlas _ g) (chart_mem_atlas _ 1)
  have hs : ContDiffOn ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) (⇑e) e.source := by
    simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using
      (mem_groupoid_of_pregroupoid.mp he).1
  have hx' : x ∈ e.source := by
    simpa [e, Homeomorph.mulLeft_symm, hchart, OpenPartialHomeomorph.trans_source, hx] using hgx
  have hd := (hs.contDiffAt (e.open_source.mem_nhds hx')).differentiableAt (by simp)
  simpa [e, Homeomorph.mulLeft_symm, hchart, Function.comp_def] using hd

theorem normalized_chart_translation_jacobian
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    [C : ChartedSpace RawCoordinates RawGroup]
    [LieGroup (𝓘(ℝ, RawCoordinates)) (↑(⊤ : ℕ∞) : ℕ∞ω) RawGroup]
    (hchart : ∀ g, C.chartAt g =
      (h.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).symm)
    (F : RawCoordinates → RawCoordinates →L[ℝ] RawCoordinates)
    (hderiv : ∀ x, HasFDerivAt (fun y => rawMultiply (x, y)) (F x) 0)
    (hdet : ∀ x, (F x).toLinearMap.det = ‖rawDelta x‖ ^ 4)
    (g : RawGroup) :
    ∃ J : RawCoordinates → RawCoordinates →L[ℝ] RawCoordinates,
      ∀ x ∈ h.source, g * h x ∈ h.target →
        HasFDerivAt (fun y => h.symm (g * h y)) (J x) x ∧
        (1 / ‖rawDelta (h.symm (g * h x))‖ ^ 4) * |(J x).toLinearMap.det| =
          1 / ‖rawDelta x‖ ^ 4 := by
  classical
  let T : RawCoordinates → RawCoordinates := fun y => h.symm (g * h y)
  refine ⟨fun x => fderiv ℝ T x, ?_⟩
  intro x hx hgx
  have hd : HasFDerivAt T (fderiv ℝ T x) x :=
    (tj_translation_diff h hchart g x hx hgx).hasFDerivAt
  refine ⟨hd, ?_⟩
  let z := T x
  have hz : z ∈ h.source := h.symm.map_source hgx
  have hgz : h z = g * h x := h.right_inv hgx
  have hcomp : HasFDerivAt (fun y => rawMultiply (z, y))
      ((fderiv ℝ T x).comp (F x)) 0 := by
    have hd' : HasFDerivAt T (fderiv ℝ T x) (rawMultiply (x, 0)) := by
      simpa only [tj_multiply_zero] using hd
    have H := hd'.comp 0 (hderiv x)
    exact H.congr_of_eventuallyEq (tj_eventually_comp h hn g x z hx hz hgz).symm
  have hmaps := hcomp.unique (hderiv z)
  have heq : (fderiv ℝ T x).toLinearMap.det * ‖rawDelta x‖ ^ 4 =
      ‖rawDelta z‖ ^ 4 := by
    have H := congrArg (fun A : RawCoordinates →L[ℝ] RawCoordinates =>
      A.toLinearMap.det) hmaps
    simpa only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdet] using H
  have hxpos : 0 < ‖rawDelta x‖ ^ 4 := pow_pos (norm_pos_iff.mpr
    (by simpa only [hn.source, mem_setOf_eq] using hx)) 4
  have hzpos : 0 < ‖rawDelta z‖ ^ 4 := pow_pos (norm_pos_iff.mpr
    (by simpa only [hn.source, mem_setOf_eq] using hz)) 4
  have hJpos : 0 < (fderiv ℝ T x).toLinearMap.det := by
    nlinarith
  change (1 / ‖rawDelta z‖ ^ 4) * |(fderiv ℝ T x).toLinearMap.det| =
    1 / ‖rawDelta x‖ ^ 4
  rw [abs_of_pos hJpos]
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_eq_div_iff hzpos.ne' hxpos.ne').mpr
  simpa only [one_mul] using heq

end DedekindZetaZeroFree.PGLComplex.AffineLie

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AffineLie
local instance secondCountableQuotientTopology : TopologicalSpace RawGroup := inferInstanceAs
  (TopologicalSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

local instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))

local instance : SecondCountableTopology ((Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ) :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology

local instance : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  Units.isInducing_embedProduct.secondCountableTopology

theorem rawGroup_secondCountableTopology : SecondCountableTopology RawGroup :=
  inferInstanceAs (SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

end DedekindZetaZeroFree.PGLComplex.AffineLie

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AffineLie
open MeasureTheory Topology Set

private lemma preimage_inter_source {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] (f : X → Y) (U : Set X) (hf : ContinuousOn f U)
    (hU : MeasurableSet U) (s : Set Y) (hs : MeasurableSet s) :
    MeasurableSet (f ⁻¹' s ∩ U) := by
  classical
  let c : Y := Classical.choice inferInstance
  have hm := hf.measurable_piecewise (g := fun _ => c) continuousOn_const hU
  have he : f ⁻¹' s ∩ U = (U.piecewise f (fun _ => c)) ⁻¹' s ∩ U := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [he]
  exact (hm hs).inter hU

theorem translated_chart_measures_compatible_of_jacobian
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {n : ℕ}
    (h : OpenPartialHomeomorph (Fin n → ℝ) G)
    (w : (Fin n → ℝ) → ℝ) (hw : ContinuousOn w h.source)
    (hp : ∀ x ∈ h.source, 0 < w x) (hm : Measurable w)
    (hjac : ∀ g : G, ∃ J : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      ∀ x ∈ h.source, g * h x ∈ h.target →
        HasFDerivAt (fun y => h.symm (g * h y)) (J x) x ∧
        w (h.symm (g * h x)) * |(J x).toLinearMap.det| = w x) :
    ∀ g k : G,
      (Measure.map (g * ·) (Measure.map h
        ((volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source))).restrict
        ({x | g⁻¹ * x ∈ h.target} ∩ {x | k⁻¹ * x ∈ h.target}) =
      (Measure.map (k * ·) (Measure.map h
        ((volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source))).restrict
        ({x | g⁻¹ * x ∈ h.target} ∩ {x | k⁻¹ * x ∈ h.target}) := by
  classical
  intro g k
  let ρ : Measure (Fin n → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (w x))
  let p (a : G) : (Fin n → ℝ) → G := fun x => a * h x
  have hc (a : G) : ContinuousOn (p a) h.source :=
    continuousOn_const.mul h.continuousOn
  have ha (a : G) : AEMeasurable (p a) (ρ.restrict h.source) :=
    (hc a).aemeasurable h.open_source.measurableSet
  have hh : AEMeasurable h (ρ.restrict h.source) :=
    h.continuousOn.aemeasurable h.open_source.measurableSet
  have hmmap (a : G) : Measure.map (a * ·) (Measure.map h (ρ.restrict h.source)) =
      Measure.map (p a) (ρ.restrict h.source) :=
    AEMeasurable.map_map_of_aemeasurable
      (measurable_id.const_mul a).aemeasurable hh
  change (Measure.map (g * ·) (Measure.map h (ρ.restrict h.source))).restrict _ =
    (Measure.map (k * ·) (Measure.map h (ρ.restrict h.source))).restrict _
  rw [hmmap g, hmmap k]
  let O : Set G := {x | g⁻¹ * x ∈ h.target} ∩ {x | k⁻¹ * x ∈ h.target}
  have hO : MeasurableSet O :=
    (h.open_target.preimage (continuous_const.mul continuous_id)).measurableSet.inter
      (h.open_target.preimage (continuous_const.mul continuous_id)).measurableSet
  apply Measure.ext
  intro t ht
  let s := t ∩ O
  have hs : MeasurableSet s := ht.inter hO
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
  change Measure.map (p g) (ρ.restrict h.source) s =
    Measure.map (p k) (ρ.restrict h.source) s
  rw [Measure.map_apply_of_aemeasurable (ha g) hs,
      Measure.map_apply_of_aemeasurable (ha k) hs,
      Measure.restrict_apply' h.open_source.measurableSet,
      Measure.restrict_apply' h.open_source.measurableSet]
  let D (a : G) := p a ⁻¹' s ∩ h.source
  have hD (a : G) : MeasurableSet (D a) :=
    preimage_inter_source (p a) h.source (hc a) h.open_source.measurableSet s hs
  change ρ (D g) = ρ (D k)
  change (volume.withDensity (fun x => ENNReal.ofReal (w x))) (D g) =
    (volume.withDensity (fun x => ENNReal.ofReal (w x))) (D k)
  rw [withDensity_apply _ (hD g), withDensity_apply _ (hD k)]
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x => h.symm (k⁻¹ * (g * h x))
  obtain ⟨J, hJ⟩ := hjac (k⁻¹ * g)
  have htarget (x : Fin n → ℝ) (hx : x ∈ D g) : k⁻¹ * (g * h x) ∈ h.target :=
    hx.1.2.2
  have hFx (x : Fin n → ℝ) (hx : x ∈ D g) :
      h (F x) = k⁻¹ * (g * h x) := h.right_inv (htarget x hx)
  have himage : F '' D g = D k := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, h.map_target (htarget x hx)⟩
      change k * h (F x) ∈ s
      rw [hFx x hx, mul_inv_cancel_left]
      exact hx.1
    · intro hy
      let x := h.symm (g⁻¹ * (k * h y))
      have hxt : g⁻¹ * (k * h y) ∈ h.target := hy.1.2.1
      have hxs : x ∈ h.source := h.map_target hxt
      have hxh : h x = g⁻¹ * (k * h y) := h.right_inv hxt
      have hx : x ∈ D g := by
        refine ⟨?_, hxs⟩
        change g * h x ∈ s
        rw [hxh, mul_inv_cancel_left]
        exact hy.1
      refine ⟨x, hx, ?_⟩
      change h.symm (k⁻¹ * (g * h x)) = y
      rw [hxh, mul_inv_cancel_left, inv_mul_cancel_left, h.left_inv hy.2]
  have hd : ∀ x ∈ D g, HasFDerivWithinAt F (J x) (D g) x := by
    intro x hx
    have H := (hJ x hx.2 (by simpa only [mul_assoc] using htarget x hx)).1
    exact (show HasFDerivAt F (J x) x by simpa only [F, mul_assoc] using H).hasFDerivWithinAt
  have hinj : InjOn F (D g) := by
    intro x hx y hy he
    apply h.injOn hx.2 hy.2
    exact mul_left_cancel (mul_left_cancel (by simpa only [hFx x hx, hFx y hy] using congrArg h he))
  have heq : ∀ x ∈ D g,
      ENNReal.ofReal |(J x).toLinearMap.det| * ENNReal.ofReal (w (F x)) =
        ENNReal.ofReal (w x) := by
    intro x hx
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    exact congrArg ENNReal.ofReal
      (by simpa only [F, mul_assoc] using
        (hJ x hx.2 (by simpa only [mul_assoc] using htarget x hx)).2)
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hD g) hd hinj]
  exact setLIntegral_congr_fun (hD g) (fun x hx => (heq x hx).symm)

end DedekindZetaZeroFree.PGLComplex.AffineLie

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AffineLie
open MeasureTheory Topology Set
open scoped Matrix.Norms.Operator Manifold ContDiff
local instance affineTopology : TopologicalSpace RawGroup := inferInstanceAs
  (TopologicalSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))
local instance affineTopologicalGroup : IsTopologicalGroup RawGroup := inferInstanceAs
  (IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

theorem glue_measures {X : Type*} [MeasurableSpace X]
    (s : ℕ → Set X) (hs : ∀ i, MeasurableSet (s i)) (hcover : ⋃ i, s i = univ)
    (μ : ℕ → Measure X)
    (hcompat : ∀ i j, (μ i).restrict (s i ∩ s j) = (μ j).restrict (s i ∩ s j)) :
    ∃ ν : Measure X, ∀ i, ν.restrict (s i) = (μ i).restrict (s i) := by
  classical
  let d := disjointed s
  have hd : ∀ i, MeasurableSet (d i) := fun i => MeasurableSet.disjointed hs i
  have hdc : ⋃ i, d i = univ := by rw [iUnion_disjointed, hcover]
  refine ⟨Measure.sum (fun i => (μ i).restrict (d i)), fun j => ?_⟩
  rw [Measure.restrict_sum _ (hs j)]
  calc
    Measure.sum (fun i => ((μ i).restrict (d i)).restrict (s j)) =
        Measure.sum (fun i => ((μ j).restrict (s j)).restrict (d i)) := by
      apply Measure.sum_congr
      intro i
      rw [Measure.restrict_restrict (hs j), Measure.restrict_restrict (hd i)]
      have hi : s j ∩ d i ⊆ s i ∩ s j := by
        intro x hx
        exact ⟨disjointed_subset s i hx.2, hx.1⟩
      have H := congrArg (fun ν : Measure X => ν.restrict (s j ∩ d i)) (hcompat i j)
      rw [Measure.restrict_restrict ((hs j).inter (hd i)),
        Measure.restrict_restrict ((hs j).inter (hd i)), inter_eq_left.mpr hi] at H
      simpa only [inter_comm] using H
    _ = (μ j).restrict (s j) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed s) hd, hdc, Measure.restrict_univ]

theorem glue_open_measures {X I : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty I]
    (s : I → Set X) (hs : ∀ i, IsOpen (s i)) (hcover : ⋃ i, s i = univ)
    (μ : I → Measure X)
    (hcompat : ∀ i j, (μ i).restrict (s i ∩ s j) = (μ j).restrict (s i ∩ s j)) :
    ∃ ν : Measure X, ∀ i, ν.restrict (s i) = (μ i).restrict (s i) := by
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover s hs (by rw [hcover])
  have hc : ⋃ j, s (f j) = univ := univ_subset_iff.mp hf
  obtain ⟨ν, hν⟩ := glue_measures (s ∘ f) (fun j => (hs (f j)).measurableSet) hc
    (μ ∘ f) (fun i j => hcompat (f i) (f j))
  simp only [Function.comp_apply] at hν
  refine ⟨ν, fun i => ?_⟩
  apply Measure.ext_of_iUnion_eq_univ hc
  intro j
  rw [Measure.restrict_restrict (hs (f j)).measurableSet]
  rw [inter_comm, ← Measure.restrict_restrict (hs i).measurableSet,
    hν j, Measure.restrict_restrict (hs i).measurableSet]
  rw [Measure.restrict_restrict (hs (f j)).measurableSet]
  simpa only [inter_comm] using hcompat (f j) i

theorem rawDelta_continuous : Continuous rawDelta := by
  have hu : ∀ i, Continuous (fun x : RawCoordinates => rawComplexCoordinates x i) := by
    intro i
    fin_cases i <;> simp [rawComplexCoordinates, Complex.mk_eq_add_mul_I] <;> fun_prop
  exact continuous_const.add (hu 0) |>.sub ((hu 1).mul (hu 2))
theorem rawDensity_measurable : Measurable (fun x : RawCoordinates =>
    ENNReal.ofReal (1 / ‖rawDelta x‖ ^ 4)) := by
  exact (measurable_const.div (rawDelta_continuous.measurable.norm.pow_const 4)).ennreal_ofReal
theorem rawDensity_positive (h : OpenPartialHomeomorph RawCoordinates RawGroup)
    (hn : NormalizedChart h) (x : RawCoordinates) (hx : x ∈ h.source) :
    0 < 1 / ‖rawDelta x‖ ^ 4 := by
  have hd : rawDelta x ≠ 0 := by simpa only [hn.source, Set.mem_setOf_eq] using hx
  exact one_div_pos.mpr (pow_pos (norm_pos_iff.mpr hd) 4)
theorem rawDensity_continuousOn (h : OpenPartialHomeomorph RawCoordinates RawGroup)
    (hn : NormalizedChart h) : ContinuousOn (fun x : RawCoordinates =>
    1 / ‖rawDelta x‖ ^ 4) h.source := by
  apply continuousOn_const.div (rawDelta_continuous.norm.pow 4).continuousOn
  intro x hx
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  simpa only [hn.source, Set.mem_setOf_eq] using hx

theorem partial_homeomorph_local_map {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (h : OpenPartialHomeomorph X Y) (μ : Measure X) :
    Measure.map h.symm ((Measure.map h (μ.restrict h.source)).restrict h.target) =
      μ.restrict h.source := by
  have hf : AEMeasurable (⇑h) (μ.restrict h.source) :=
    h.continuousOn_toFun.aemeasurable h.open_source.measurableSet
  have hm : (Measure.map h (μ.restrict h.source)).restrict h.target =
      Measure.map h (μ.restrict h.source) := by
    rw [Measure.restrict_map_of_aemeasurable hf h.open_target.measurableSet]
    congr 1
    apply (Measure.restrict_eq_self_of_ae_mem ?_)
    filter_upwards [ae_restrict_mem h.open_source.measurableSet] with x hx
    exact h.mapsTo hx
  have hi : AEMeasurable (⇑h.symm) (Measure.map h (μ.restrict h.source)) := by
    rw [← hm]
    exact h.continuousOn_invFun.aemeasurable h.open_target.measurableSet
  rw [hm, AEMeasurable.map_map_of_aemeasurable hi hf]
  calc
    Measure.map (h.symm ∘ h) (μ.restrict h.source) =
        Measure.map id (μ.restrict h.source) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem h.open_source.measurableSet] with x hx
      exact h.left_inv hx
    _ = μ.restrict h.source := Measure.map_id

theorem translated_local_measure_extension
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (U : Set G) (hU : IsOpen U) (hne : U.Nonempty) (μ : Measure G)
    (hcompat : ∀ g k : G,
      (Measure.map (g * ·) μ).restrict ({x | g⁻¹ * x ∈ U} ∩ {x | k⁻¹ * x ∈ U}) =
      (Measure.map (k * ·) μ).restrict ({x | g⁻¹ * x ∈ U} ∩ {x | k⁻¹ * x ∈ U})) :
    ∃ ν : Measure G, ν.IsMulLeftInvariant ∧
      ∀ g : G, ν.restrict {x | g⁻¹ * x ∈ U} =
        (Measure.map (g * ·) μ).restrict {x | g⁻¹ * x ∈ U} := by
  let s : G → Set G := fun g => {x | g⁻¹ * x ∈ U}
  have hs : ∀ g, IsOpen (s g) := fun g => hU.preimage (continuous_const.mul continuous_id)
  have hcover : ⋃ g, s g = univ := by
    apply univ_subset_iff.mp
    intro x _
    obtain ⟨u, hu⟩ := hne
    apply mem_iUnion.mpr
    refine ⟨x * u⁻¹, ?_⟩
    simpa [s, mul_inv_rev, mul_assoc] using hu
  obtain ⟨ν, hν⟩ := glue_open_measures s hs hcover (fun g => Measure.map (g * ·) μ) hcompat
  refine ⟨ν, ⟨fun k => ?_⟩, hν⟩
  have hpre : ∀ g, (fun x => k * x) ⁻¹' s g = s (k⁻¹ * g) := by
    intro g
    ext x
    simp [s, mul_inv_rev, mul_assoc]
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover s hs (by rw [hcover])
  apply Measure.ext_of_iUnion_eq_univ (univ_subset_iff.mp hf)
  intro i
  let g := f i
  have hk : Measurable (fun x : G => k * x) := (continuous_const.mul continuous_id).measurable
  rw [Measure.restrict_map hk (hs g).measurableSet, hpre, hν]
  rw [← hpre, ← Measure.restrict_map hk (hs g).measurableSet,
    Measure.map_map hk (show Measurable (fun x : G => (k⁻¹ * g) * x) from
      (continuous_const.mul continuous_id).measurable)]
  have hfun : (fun x : G => k * x) ∘ (fun x => (k⁻¹ * g) * x) = (fun x => g * x) := by
    funext x
    simp [Function.comp_def, mul_assoc]
  rw [hfun, hν]

theorem chart_measure_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (h : OpenPartialHomeomorph X Y) (μ : Measure X) (ν : Measure Y)
    (hd : Measure.map h.symm (ν.restrict h.target) = μ.restrict h.source)
    {s : Set X} (hs : MeasurableSet s) (hsub : s ⊆ h.source) : ν (h '' s) = μ s := by
  have hm : AEMeasurable (⇑h.symm) (ν.restrict h.target) :=
    h.continuousOn_invFun.aemeasurable h.open_target.measurableSet
  have himage : h.symm ⁻¹' s ∩ h.target = h '' s := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      exact ⟨h.symm y, hy, h.right_inv hyt⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [mem_preimage, h.left_inv (hsub hx)] using hx,
        h.map_source (hsub hx)⟩
  have H := congrArg (fun m : Measure X => m s) hd
  rw [Measure.map_apply_of_aemeasurable hm hs,
    Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage hs),
    himage, Measure.restrict_apply hs, inter_eq_left.mpr hsub] at H
  exact H

theorem invariant_measure_isHaar_of_local_data
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsMulLeftInvariant]
    (U : Set G) (hU : IsOpen U) (hne : U.Nonempty) (hfinite : ν U ≠ ⊤)
    (K : Set G) (hK : IsCompact K) (hpos : ν K ≠ 0) : ν.IsHaarMeasure := by
  letI : IsFiniteMeasureOnCompacts ν := ⟨fun L hL =>
    measure_lt_top_of_isCompact_of_isMulLeftInvariant U hU hne hfinite hL⟩
  letI : ν.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact K hK hpos
  exact ⟨⟩

theorem invariant_measure_isHaar_of_chart_density
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {n : ℕ}
    (ν : Measure G) [ν.IsMulLeftInvariant]
    (h : OpenPartialHomeomorph (Fin n → ℝ) G) (hne : h.source.Nonempty)
    (w : (Fin n → ℝ) → ℝ) (hw : ContinuousOn w h.source)
    (hp : ∀ x ∈ h.source, 0 < w x) (hm : Measurable w)
    (hd : Measure.map h.symm (ν.restrict h.target) =
      (volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source) :
    ν.IsHaarMeasure := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h.open_source x hx
  let K := Metric.closedBall x (r / 2)
  let U := Metric.ball x (r / 2)
  have hK : IsCompact K := isCompact_closedBall x (r / 2)
  have hKU : K ⊆ h.source :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hUs : U ⊆ h.source := hUK.trans hKU
  have hi : IntegrableOn w K volume := (hw.mono hKU).integrableOn_compact hK
  have hnonneg : 0 ≤ᵐ[volume.restrict K] w := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact (hp y (hKU hy)).le
  have hfinite : (volume.withDensity (fun y => ENNReal.ofReal (w y))) K ≠ ⊤ := by
    rw [withDensity_apply _ hK.measurableSet]
    exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hnonneg).mpr hi
  have hKpos : 0 < (volume.withDensity (fun y => ENNReal.ofReal (w y))) K := by
    rw [withDensity_apply _ hK.measurableSet, lintegral_pos_iff_support hm.ennreal_ofReal]
    apply lt_of_lt_of_le (show 0 < volume U from
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by linarith)))
    have hsupport : MeasurableSet (Function.support (fun y => ENNReal.ofReal (w y))) := by
      convert (hm.ennreal_ofReal (measurableSet_singleton 0)).compl using 1
      ext y
      simp [Function.support]
    rw [Measure.restrict_apply hsupport]
    apply measure_mono
    intro y hy
    exact ⟨(ENNReal.ofReal_pos.mpr (hp y (hUs hy))).ne', hUK hy⟩
  apply invariant_measure_isHaar_of_local_data ν (h '' U)
    (h.isOpen_image_of_subset_source Metric.isOpen_ball hUs)
    ((Metric.nonempty_ball.mpr (by linarith)).image h) (K := h '' K)
  · have H := chart_measure_image h _ ν hd Metric.isOpen_ball.measurableSet hUs
    rw [H]
    exact ne_top_of_le_ne_top hfinite (measure_mono hUK)
  · exact hK.image_of_continuousOn (h.continuousOn_toFun.mono hKU)
  · rw [chart_measure_image h _ ν hd hK.measurableSet hKU]
    exact hKpos.ne'
theorem rawMatrix_rawRatios (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : a 0 0 ≠ 0) :
    rawMatrix (rawRatios a) = (a 0 0)⁻¹ • a := by
  have h0 : rawComplexCoordinates (rawRatios a) 0 = a 1 1 / a 0 0 - 1 := by
    apply Complex.ext <;> simp [rawComplexCoordinates, rawRatios]
  have h1 : rawComplexCoordinates (rawRatios a) 1 = a 0 1 / a 0 0 := by
    apply Complex.ext <;> simp [rawComplexCoordinates, rawRatios]
  have h2 : rawComplexCoordinates (rawRatios a) 2 = a 1 0 / a 0 0 := by
    apply Complex.ext <;> simp [rawComplexCoordinates, rawRatios]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawMatrix, h0, h1, h2, Matrix.smul_apply, ha, div_eq_mul_inv, mul_comm]

theorem rawDelta_rawRatios (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : a 0 0 ≠ 0) :
    rawDelta (rawRatios a) = a.det / (a 0 0) ^ 2 := by
  rw [← rawMatrix_det, rawMatrix_rawRatios a ha, Matrix.det_smul]
  simp [Fintype.card_fin, div_eq_mul_inv, mul_comm]

theorem rawDelta_multiply (x y : RawCoordinates)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    rawDelta (rawMultiply (x, y)) = rawDelta x * rawDelta y /
      (1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2) ^ 2 := by
  have h00 : (rawMatrix x * rawMatrix y) 0 0 =
      1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, rawMatrix]
  rw [rawMultiply, rawDelta_rawRatios _ (h00 ▸ hxy), Matrix.det_mul,
    rawMatrix_det, rawMatrix_det, h00]

theorem normalized_chart_haar_of_compatible_translates
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {n : ℕ}
    (h : OpenPartialHomeomorph (Fin n → ℝ) G) (hne : h.source.Nonempty)
    (w : (Fin n → ℝ) → ℝ) (hw : ContinuousOn w h.source)
    (hp : ∀ x ∈ h.source, 0 < w x) (hm : Measurable w)
    (hcompat : ∀ g k : G,
        (Measure.map (g * ·) (Measure.map h
          ((volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source))).restrict
          ({x | g⁻¹ * x ∈ h.target} ∩ {x | k⁻¹ * x ∈ h.target}) =
        (Measure.map (k * ·) (Measure.map h
          ((volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source))).restrict
          ({x | g⁻¹ * x ∈ h.target} ∩ {x | k⁻¹ * x ∈ h.target})) :
    ∃ ν : Measure G, ν.IsHaarMeasure ∧
      Measure.map h.symm (ν.restrict h.target) =
        (volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source := by
  let μ := Measure.map h
      ((volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source)
  have ht : h.target.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨h x, h.map_source hx⟩
  obtain ⟨ν, hν, hlocal⟩ := translated_local_measure_extension
    h.target h.open_target ht μ hcompat
  letI := hν
  have hid : ν.restrict h.target = μ.restrict h.target := by
    simpa using hlocal 1
  have hd : Measure.map h.symm (ν.restrict h.target) =
      (volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source := by
    rw [hid]
    exact partial_homeomorph_local_map h _
  exact ⟨ν, invariant_measure_isHaar_of_chart_density ν h hne w hw hp hm hd, hd⟩
theorem rawMultiply_mem_source
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    (x y : RawCoordinates) (hx : x ∈ h.source) (hy : y ∈ h.source)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    rawMultiply (x, y) ∈ h.source := by
  rw [hn.source] at hx hy ⊢
  change rawDelta (rawMultiply (x,y)) ≠ 0
  rw [rawDelta_multiply x y hxy]
  exact div_ne_zero (mul_ne_zero hx hy) (pow_ne_zero 2 hxy)

theorem rawMultiply_chart
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    (x y : RawCoordinates) (hx : x ∈ h.source) (hy : y ∈ h.source)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    h (rawMultiply (x, y)) = h x * h y := by
  have hx' : rawDelta x ≠ 0 := by simpa [hn.source] using hx
  have hy' : rawDelta y ≠ 0 := by simpa [hn.source] using hy
  have hm := rawMultiply_mem_source h hn x y hx hy hxy
  have hm' : rawDelta (rawMultiply (x, y)) ≠ 0 := by simpa [hn.source] using hm
  set_option backward.isDefEq.respectTransparency false in
    simp only [hn.displayed _ hm', hn.displayed _ hx', hn.displayed _ hy']
  rw [← map_mul Matrix.ProjGenLinGroup.mk]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  have h00 : (rawMatrix x * rawMatrix y) 0 0 =
      1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, rawMatrix]
  have hnz : (rawMatrix x * rawMatrix y) 0 0 ≠ 0 := h00 ▸ hxy
  refine ⟨Units.mk0 ((rawMatrix x * rawMatrix y) 0 0) hnz, Units.ext ?_⟩
  change rawMatrix (rawMultiply (x,y)) *
    Matrix.scalar (Fin 2) ((rawMatrix x * rawMatrix y) 0 0) = rawMatrix x * rawMatrix y
  rw [rawMultiply, rawMatrix_rawRatios _ hnz]
  ext i j
  simp [Matrix.mul_diagonal, smul_eq_mul, hnz]
  field_simp

theorem rawMultiply_inverse_chart
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    (x y : RawCoordinates) (hx : x ∈ h.source) (hy : y ∈ h.source)
    (hxy : 1 + rawComplexCoordinates x 1 * rawComplexCoordinates y 2 ≠ 0) :
    h.symm (h x * h y) = rawMultiply (x, y) := by
  rw [← rawMultiply_chart h hn x y hx hy hxy]
  exact h.left_inv (rawMultiply_mem_source h hn x y hx hy hxy)

section RawSmooth
open scoped Matrix.Norms.Elementwise

theorem contDiffAt_rawRatios (a : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : a 0 0 ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) rawRatios a := by
  have hd (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x : Matrix (Fin 2) (Fin 2) ℂ => x i j / x 0 0) a := by
    have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Matrix (Fin 2) (Fin 2) ℂ => x i j) :=
      (contDiff_apply ℝ (fun _ => ℂ) j).comp (contDiff_apply ℝ (fun _ => Fin 2 → ℂ) i)
    simpa only [div_eq_mul_inv] using!
      (he i j).contDiffAt.mul ((he 0 0).contDiffAt.inv ha)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp only [rawRatios, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  · exact (Complex.reCLM.contDiff.comp_contDiffAt a (hd 1 1)).sub contDiffAt_const
  · exact Complex.imCLM.contDiff.comp_contDiffAt a (hd 1 1)
  · exact Complex.reCLM.contDiff.comp_contDiffAt a (hd 0 1)
  · exact Complex.imCLM.contDiff.comp_contDiffAt a (hd 0 1)
  · exact Complex.reCLM.contDiff.comp_contDiffAt a (hd 1 0)
  · exact Complex.imCLM.contDiff.comp_contDiffAt a (hd 1 0)

theorem contDiff_rawComplexCoordinates : ContDiff ℝ (⊤ : ℕ∞) rawComplexCoordinates := by
  apply contDiff_pi.mpr
  intro i
  have hc (j k : Fin 6) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : RawCoordinates => (x j : ℂ) + (x k : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) j)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) k)).mul contDiff_const))
  fin_cases i <;> simp [rawComplexCoordinates, Complex.mk_eq_add_mul_I] <;> exact hc _ _

theorem contDiff_rawMatrix : ContDiff ℝ (⊤ : ℕ∞) rawMatrix := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [rawMatrix]
  · exact contDiff_const
  · exact (contDiff_pi.mp contDiff_rawComplexCoordinates) 1
  · exact (contDiff_pi.mp contDiff_rawComplexCoordinates) 2
  · exact contDiff_const.add ((contDiff_pi.mp contDiff_rawComplexCoordinates) 0)

theorem contDiffAt_rawMultiply (p : RawCoordinates × RawCoordinates)
    (hp : 1 + rawComplexCoordinates p.1 1 * rawComplexCoordinates p.2 2 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) rawMultiply p := by
  have hm : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : RawCoordinates × RawCoordinates => rawMatrix p.1 * rawMatrix p.2) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : RawCoordinates => rawMatrix x i j) :=
      (contDiff_pi.mp ((contDiff_pi.mp contDiff_rawMatrix) i)) j
    exact ((he i 0).comp contDiff_fst |>.mul ((he 0 j).comp contDiff_snd)).add
      ((he i 1).comp contDiff_fst |>.mul ((he 1 j).comp contDiff_snd))
  apply (contDiffAt_rawRatios _ ?_).comp p hm.contDiffAt
  simpa [Matrix.mul_apply, Fin.sum_univ_two, rawMatrix] using hp
end RawSmooth

theorem normalized_frame_haar
    [MeasurableSpace RawGroup] [BorelSpace RawGroup]
    (h : OpenPartialHomeomorph RawCoordinates RawGroup) (hn : NormalizedChart h)
    [C : ChartedSpace RawCoordinates RawGroup]
    [LieGroup (𝓘(ℝ, RawCoordinates)) (↑(⊤ : ℕ∞) : ℕ∞ω) RawGroup]
    (hchart : ∀ g, C.chartAt g =
      (h.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).symm)
    (F : RawCoordinates → RawCoordinates →L[ℝ] RawCoordinates)
    (hderiv : ∀ x, HasFDerivAt (fun y => rawMultiply (x, y)) (F x) 0)
    (hdet : ∀ x, (F x).toLinearMap.det = ‖rawDelta x‖ ^ 4) :
    ∃ ν : Measure RawGroup, ν.IsHaarMeasure ∧
      Measure.map h.symm (ν.restrict h.target) =
        (volume.withDensity (fun x : RawCoordinates =>
          ENNReal.ofReal (1 / ‖rawDelta x‖ ^ 4))).restrict h.source := by
  letI : SecondCountableTopology RawGroup := rawGroup_secondCountableTopology
  have hne : h.source.Nonempty := by
    refine ⟨0, ?_⟩
    rw [hn.source]
    have hz : rawDelta 0 = 1 := by
      apply Complex.ext <;> simp [rawDelta, rawComplexCoordinates]
    simpa only [Set.mem_setOf_eq, hz] using (one_ne_zero : (1 : ℂ) ≠ 0)
  have hm : Measurable (fun x : RawCoordinates => 1 / ‖rawDelta x‖ ^ 4) :=
    measurable_const.div (rawDelta_continuous.measurable.norm.pow_const 4)
  apply normalized_chart_haar_of_compatible_translates h hne
    (fun x => 1 / ‖rawDelta x‖ ^ 4) (rawDensity_continuousOn h hn)
    (rawDensity_positive h hn) hm
  apply translated_chart_measures_compatible_of_jacobian h
    (fun x => 1 / ‖rawDelta x‖ ^ 4) (rawDensity_continuousOn h hn)
    (rawDensity_positive h hn) hm
  set_option backward.isDefEq.respectTransparency false in
    exact normalized_chart_translation_jacobian h hn (C := C) hchart F hderiv hdet

end DedekindZetaZeroFree.PGLComplex.AffineLie

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGLChartNormalization
section






noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AffineLie
open MeasureTheory Topology

theorem haar_chart_density_comparison
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {n : ℕ} (h : OpenPartialHomeomorph (Fin n → ℝ) G)
    (w : (Fin n → ℝ) → ℝ) (hw : Measurable w)
    (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (hdensity : Measure.map h.symm (ν.restrict h.target) =
      (volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict h.source) :
    ∃ c : ℝ, 0 < c ∧
      Measure.map h.symm (μ.restrict h.target) =
        (volume.withDensity (fun x => ENNReal.ofReal (c * w x))).restrict h.source := by
  have hμν : μ = μ.haarScalarFactor ν • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  have ha_pos : 0 < (μ.haarScalarFactor ν : ℝ) := by
    have := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
    exact_mod_cast this
  refine ⟨(μ.haarScalarFactor ν : ℝ), ha_pos, ?_⟩
  have hsymm_ae : AEMeasurable (⇑h.symm) (ν.restrict h.target) :=
    h.continuousOn_invFun.aemeasurable h.open_target.measurableSet
  have hsource_meas : MeasurableSet h.source := h.open_source.measurableSet
  conv_lhs => rw [hμν]
  rw [Measure.restrict_smul, Measure.map_smul (μ.haarScalarFactor ν) hsymm_ae, hdensity]
  rw [← Measure.coe_nnreal_smul (μ.haarScalarFactor ν), ← withDensity_const,
    ← restrict_withDensity hsource_meas,
    ← withDensity_mul volume hw.ennreal_ofReal measurable_const]
  have hfun : ((fun x => ENNReal.ofReal (w x)) * fun x => ((μ.haarScalarFactor ν : ENNReal)))
      = (fun x => ENNReal.ofReal ((μ.haarScalarFactor ν : ℝ) * w x)) := by
    funext x
    simp only [Pi.mul_apply]
    rw [ENNReal.coe_nnreal_eq (μ.haarScalarFactor ν),
      mul_comm (ENNReal.ofReal (w x)) _,
      ← ENNReal.ofReal_mul (le_of_lt ha_pos)]
  rw [hfun]

end DedekindZetaZeroFree.PGLComplex.AffineLie

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGLComplex.AffineLieDensity
section







noncomputable section
namespace DedekindZetaZeroFree.PGLComplex
open MeasureTheory Topology
open scoped Matrix.Norms.Operator Manifold ContDiff

abbrev Group := Matrix.ProjGenLinGroup (Fin 2) ℂ
abbrev Coordinates := Fin 6 → ℝ

instance : TopologicalSpace Group := inferInstanceAs
  (TopologicalSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))
instance : IsTopologicalGroup Group := inferInstanceAs
  (IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

instance : MeasurableSpace Group := borel _

instance : BorelSpace Group := ⟨rfl⟩

def complexCoordinates (x : Coordinates) : Fin 3 → ℂ :=
  ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩]

def affineMatrix (x : Coordinates) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, complexCoordinates x 1; complexCoordinates x 2, 1 + complexCoordinates x 0]

def delta (x : Coordinates) : ℂ :=
  1 + complexCoordinates x 0 - complexCoordinates x 1 * complexCoordinates x 2

def affineSource : Set Coordinates := {x | delta x ≠ 0}

theorem affineMatrix_det (x : Coordinates) : (affineMatrix x).det = delta x := by
  simp [affineMatrix, delta, Matrix.det_fin_two]

def affinePoint (x : Coordinates) : Group :=
  if h : delta x ≠ 0 then Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (affineMatrix x)
      (by rwa [affineMatrix_det])) else 1

def affineTarget : Set Group := {g | g.out.val 0 0 ≠ 0}

def affineInverse (g : Group) : Coordinates :=
  let u := g.out.val 1 1 / g.out.val 0 0 - 1
  let b := g.out.val 0 1 / g.out.val 0 0
  let c := g.out.val 1 0 / g.out.val 0 0
  ![u.re, u.im, b.re, b.im, c.re, c.im]

abbrev AffineGL := Matrix.GeneralLinearGroup (Fin 2) ℂ
def rawInverse (a : AffineGL) : Coordinates :=
  let u := a.val 1 1 / a.val 0 0 - 1
  let b := a.val 0 1 / a.val 0 0
  let c := a.val 1 0 / a.val 0 0
  ![u.re, u.im, b.re, b.im, c.re, c.im]
private theorem scalar_val (a : AffineGL) (z : ℂˣ) (i j : Fin 2) :
    (a * Matrix.GeneralLinearGroup.scalar (Fin 2) z).val i j = a.val i j * (z : ℂ) := by
  simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal]
private theorem rawInverse_scalar (a : AffineGL) (z : ℂˣ) :
    rawInverse (a * Matrix.GeneralLinearGroup.scalar (Fin 2) z) = rawInverse a := by
  simp [rawInverse, scalar_val, mul_div_mul_right _ _ (Units.ne_zero z)]
private theorem rawInverse_mk (a : AffineGL) : affineInverse (Matrix.ProjGenLinGroup.mk a) = rawInverse a := by
  have he : Matrix.ProjGenLinGroup.mk a = Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk a).out := (Quotient.out_eq _).symm
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  change rawInverse (Matrix.ProjGenLinGroup.mk a).out = rawInverse a
  rw [← hz, rawInverse_scalar]
theorem target_mk (a : AffineGL) : Matrix.ProjGenLinGroup.mk a ∈ affineTarget ↔ a.val 0 0 ≠ 0 := by
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp ((Quotient.out_eq (Matrix.ProjGenLinGroup.mk a)).symm)
  change (Matrix.ProjGenLinGroup.mk a).out.val 0 0 ≠ 0 ↔ a.val 0 0 ≠ 0
  rw [← hz, scalar_val]
  simp
private theorem complex_raw (a : AffineGL) : complexCoordinates (rawInverse a) =
    ![a.val 1 1 / a.val 0 0 - 1, a.val 0 1 / a.val 0 0, a.val 1 0 / a.val 0 0] := by
  ext i
  fin_cases i <;> apply Complex.ext <;> simp [complexCoordinates, rawInverse]
private theorem raw_matrix (a : AffineGL) (ha : a.val 0 0 ≠ 0) :
    affineMatrix (rawInverse a) = (a.val 0 0)⁻¹ • a.val := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineMatrix, complex_raw, smul_eq_mul, div_eq_mul_inv, ha, mul_comm]
  exact mul_comm _ _
private theorem raw_source (a : AffineGL) (ha : a.val 0 0 ≠ 0) : rawInverse a ∈ affineSource := by
  change delta (rawInverse a) ≠ 0
  rw [← affineMatrix_det, raw_matrix a ha, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) (Matrix.GeneralLinearGroup.det_ne_zero a)
private theorem raw_point (a : AffineGL) (ha : a.val 0 0 ≠ 0) :
    affinePoint (rawInverse a) = Matrix.ProjGenLinGroup.mk a := by
  have hs := raw_source a ha
  unfold affinePoint
  rw [dif_pos (show delta (rawInverse a) ≠ 0 from hs)]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (a.val 0 0) ha, Units.ext ?_⟩
  change (affineMatrix (rawInverse a)) * Matrix.scalar (Fin 2) (a.val 0 0) = a.val
  rw [raw_matrix a ha]
  ext i j
  simp [Matrix.mul_diagonal, smul_eq_mul, ha]
  field_simp
private theorem complex_zero : complexCoordinates (0 : Coordinates) = 0 := by
  ext i
  fin_cases i <;> rfl
private theorem raw_affine (x : Coordinates) (hx : x ∈ affineSource) :
    rawInverse (Matrix.GeneralLinearGroup.mkOfDetNeZero (affineMatrix x)
      (by rwa [affineMatrix_det])) = x := by
  ext i
  fin_cases i <;> simp [rawInverse, Matrix.GeneralLinearGroup.mkOfDetNeZero,
    affineMatrix, complexCoordinates]
private theorem point_target (x : Coordinates) (hx : x ∈ affineSource) :
    affinePoint x ∈ affineTarget := by
  unfold affinePoint
  rw [dif_pos (show delta x ≠ 0 from hx), target_mk]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, affineMatrix]
private theorem inverse_point (x : Coordinates) (hx : x ∈ affineSource) :
    affineInverse (affinePoint x) = x := by
  unfold affinePoint
  rw [dif_pos (show delta x ≠ 0 from hx), rawInverse_mk, raw_affine x hx]
private theorem inverse_source (g : Group) (hg : g ∈ affineTarget) :
    affineInverse g ∈ affineSource := by
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  rw [rawInverse_mk]
  exact raw_source a ((target_mk a).mp hg)
private theorem point_inverse (g : Group) (hg : g ∈ affineTarget) :
    affinePoint (affineInverse g) = g := by
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  rw [rawInverse_mk]
  exact raw_point a ((target_mk a).mp hg)
private theorem continuous_complex_pair (i j : Fin 6) :
    Continuous (fun x : Coordinates => (⟨x i, x j⟩ : ℂ)) := by
  have h : Continuous (fun x : Coordinates => (x i : ℂ) + (x j : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_apply i)).add
      ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)
  convert h using 1
  funext x
  apply Complex.ext <;> simp
private theorem continuous_complexCoordinates : Continuous complexCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [complexCoordinates]
  · exact continuous_complex_pair 0 1
  · exact continuous_complex_pair 2 3
  · exact continuous_complex_pair 4 5
private theorem continuous_coordinate (i : Fin 3) :
    Continuous (fun x : Coordinates => complexCoordinates x i) :=
  (continuous_apply i).comp continuous_complexCoordinates
private theorem continuous_affineMatrix : Continuous affineMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [affineMatrix]
  · exact continuous_const
  · exact continuous_coordinate 1
  · exact continuous_coordinate 2
  · exact continuous_const.add (continuous_coordinate 0)
private theorem continuous_delta : Continuous delta :=
  (continuous_const.add (continuous_coordinate 0)).sub
    ((continuous_coordinate 1).mul (continuous_coordinate 2))
private theorem open_source : IsOpen affineSource :=
  isOpen_ne_fun continuous_delta continuous_const
private theorem quotient_open : IsOpenQuotientMap (Matrix.ProjGenLinGroup.mk : AffineGL → Group) :=
  ⟨Matrix.ProjGenLinGroup.mk_surjective, QuotientGroup.continuous_mk,
    QuotientGroup.isOpenMap_coe⟩
private theorem continuous_entry (i j : Fin 2) : Continuous (fun a : AffineGL => a.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℂ)))
private theorem open_target : IsOpen affineTarget := by
  rw [← quotient_open.isQuotientMap.isOpen_preimage]
  have he : (Matrix.ProjGenLinGroup.mk : AffineGL → Group) ⁻¹' affineTarget =
      {a | a.val 0 0 ≠ 0} := by ext a; exact target_mk a
  rw [he]
  exact isOpen_ne_fun (continuous_entry 0 0) continuous_const
private theorem continuous_rawAt (a : AffineGL) (ha : a.val 0 0 ≠ 0) :
    ContinuousAt rawInverse a := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [rawInverse]
  all_goals fun_prop (disch := first | exact ha | exact (continuous_entry _ _).continuousAt)
private theorem continuous_inverse : ContinuousOn affineInverse affineTarget := by
  intro g hg
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  apply ContinuousAt.continuousWithinAt
  apply quotient_open.continuousAt_comp_iff.mp
  have he : affineInverse ∘ Matrix.ProjGenLinGroup.mk = rawInverse := funext rawInverse_mk
  rw [he]
  exact continuous_rawAt a ((target_mk a).mp hg)
private theorem continuous_point : ContinuousOn affinePoint affineSource := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hx' : delta x ≠ 0 := hx
  have he : affinePoint =ᶠ[𝓝 x] (fun y => Matrix.ProjGenLinGroup.mk
      (if h : delta y ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero (affineMatrix y)
        (by rwa [affineMatrix_det]) else 1)) := by
    filter_upwards [] with y
    unfold affinePoint
    split_ifs <;> rfl
  apply ContinuousAt.congr_of_eventuallyEq _ he
  apply quotient_open.continuous.continuousAt.comp
  apply Units.isOpenEmbedding_val.isEmbedding.isInducing.continuousAt_iff.mpr
  have hne : ∀ᶠ y in 𝓝 x, delta y ≠ 0 := open_source.mem_nhds hx
  apply ContinuousAt.congr_of_eventuallyEq continuous_affineMatrix.continuousAt
  filter_upwards [hne] with y hy
  simp [Function.comp_def, hy, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private theorem smooth_complex_pair (i j : Fin 6) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Coordinates => (⟨x i, x j⟩ : ℂ)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Coordinates => (x i : ℂ) + (x j : ℂ) * Complex.I) := by
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) i)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) j)).mul contDiff_const)
  convert h using 1
  funext x
  apply Complex.ext <;> simp
theorem contDiff_complexCoordinates : ContDiff ℝ (⊤ : ℕ∞) complexCoordinates := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [complexCoordinates]
  · exact smooth_complex_pair 0 1
  · exact smooth_complex_pair 2 3
  · exact smooth_complex_pair 4 5

theorem affine_chart_exists : ∃ C : OpenPartialHomeomorph Coordinates Group,
    C.source = affineSource ∧ C.target = affineTarget ∧
    (∀ x ∈ affineSource, C x = affinePoint x) ∧
    (∀ g ∈ affineTarget, C.symm g = affineInverse g) := by
  let C : OpenPartialHomeomorph Coordinates Group :=
    { toFun := affinePoint
      invFun := affineInverse
      source := affineSource
      target := affineTarget
      map_source' := fun _ hx => point_target _ hx
      map_target' := fun _ hg => inverse_source _ hg
      left_inv' := fun _ hx => inverse_point _ hx
      right_inv' := fun _ hg => point_inverse _ hg
      continuousOn_toFun := continuous_point
      continuousOn_invFun := continuous_inverse
      open_source := open_source
      open_target := open_target }
  exact ⟨C, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def affineChart : OpenPartialHomeomorph Coordinates Group := affine_chart_exists.choose

@[simp] theorem affineChart_source : affineChart.source = affineSource :=
  affine_chart_exists.choose_spec.1

@[simp] theorem affineChart_target : affineChart.target = affineTarget :=
  affine_chart_exists.choose_spec.2.1

theorem affineChart_apply (x : Coordinates) (hx : x ∈ affineSource) :
    affineChart x = affinePoint x := affine_chart_exists.choose_spec.2.2.1 x hx

theorem affineChart_symm_apply (g : Group) (hg : g ∈ affineTarget) :
    affineChart.symm g = affineInverse g := affine_chart_exists.choose_spec.2.2.2 g hg

@[simp] theorem zero_mem_affineSource : (0 : Coordinates) ∈ affineSource := by
  simp [affineSource, delta, complex_zero]

@[simp] theorem affinePoint_zero : affinePoint 0 = 1 := by
  unfold affinePoint
  rw [dif_pos (show delta 0 ≠ 0 from zero_mem_affineSource)]
  have he : affineMatrix 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [affineMatrix, complex_zero]
  have hg : Matrix.GeneralLinearGroup.mkOfDetNeZero (affineMatrix 0)
      (by rw [affineMatrix_det]; exact zero_mem_affineSource) = 1 := Units.ext he
  rw [hg, Matrix.ProjGenLinGroup.mk_one]

@[simp] theorem affineChart_zero : affineChart 0 = 1 := by
  rw [affineChart_apply 0 zero_mem_affineSource, affinePoint_zero]

section AffineConstruction
open scoped Matrix.Norms.Elementwise

def translatedAffineChart (g : Group) : OpenPartialHomeomorph Group Coordinates :=
  (affineChart.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).symm

@[instance_reducible]
def affineChartedSpace : ChartedSpace Coordinates Group where
  atlas := Set.range translatedAffineChart
  chartAt := translatedAffineChart
  mem_chart_source g := by
    change g ∈ (affineChart.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).target
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨?_, ?_⟩
    · simp
    · change g⁻¹ * g ∈ affineChart.target
      simpa using affineChart.map_source (show (0 : Coordinates) ∈ affineChart.source by simp)
  chart_mem_atlas g := ⟨g, rfl⟩

def matrixRatios (a : Matrix (Fin 2) (Fin 2) ℂ) : Coordinates :=
  let u := a 1 1 / a 0 0 - 1
  let b := a 0 1 / a 0 0
  let c := a 1 0 / a 0 0
  ![u.re, u.im, b.re, b.im, c.re, c.im]

theorem contDiffAt_matrixRatios (a : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : a 0 0 ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) matrixRatios a := by
  have hd (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x : Matrix (Fin 2) (Fin 2) ℂ => x i j / x 0 0) a := by
    have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Matrix (Fin 2) (Fin 2) ℂ => x i j) :=
      (contDiff_apply ℝ (fun _ => ℂ) j).comp (contDiff_apply ℝ (fun _ => Fin 2 → ℂ) i)
    simpa only [div_eq_mul_inv] using!
      (he i j).contDiffAt.mul ((he 0 0).contDiffAt.inv ha)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp only [matrixRatios, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  · exact (Complex.reCLM.contDiff.comp_contDiffAt a (hd 1 1)).sub contDiffAt_const
  · exact Complex.imCLM.contDiff.comp_contDiffAt a (hd 1 1)
  · exact Complex.reCLM.contDiff.comp_contDiffAt a (hd 0 1)
  · exact Complex.imCLM.contDiff.comp_contDiffAt a (hd 0 1)
  · exact Complex.reCLM.contDiff.comp_contDiffAt a (hd 1 0)
  · exact Complex.imCLM.contDiff.comp_contDiffAt a (hd 1 0)

theorem contDiff_affineMatrix : ContDiff ℝ (⊤ : ℕ∞) affineMatrix := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [affineMatrix]
  · exact contDiff_const
  · exact (contDiff_pi.mp contDiff_complexCoordinates) 1
  · exact (contDiff_pi.mp contDiff_complexCoordinates) 2
  · exact contDiff_const.add ((contDiff_pi.mp contDiff_complexCoordinates) 0)

def affineAdjugate (x : Coordinates) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + complexCoordinates x 0, -complexCoordinates x 1;
    -complexCoordinates x 2, 1]

theorem affineAdjugate_eq (x : Coordinates) :
    affineAdjugate x = (affineMatrix x).adjugate := by
  simp only [affineAdjugate, affineMatrix, Matrix.adjugate_fin_two_of]

theorem affineAdjugate_det (x : Coordinates) : (affineAdjugate x).det = delta x := by
  simp [affineAdjugate, delta, Matrix.det_fin_two]

theorem contDiff_affineAdjugate : ContDiff ℝ (⊤ : ℕ∞) affineAdjugate := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [affineAdjugate]
  · exact contDiff_const.add ((contDiff_pi.mp contDiff_complexCoordinates) 0)
  · exact ((contDiff_pi.mp contDiff_complexCoordinates) 1).neg
  · exact ((contDiff_pi.mp contDiff_complexCoordinates) 2).neg
  · exact contDiff_const

theorem matrixRatios_mk (a : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    affineInverse (Matrix.ProjGenLinGroup.mk a) = matrixRatios a.val :=
  rawInverse_mk a

theorem affineAdjugate_class (x : Coordinates) (hx : x ∈ affineSource) :
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero (affineAdjugate x)
      (by rwa [affineAdjugate_det])) = (affinePoint x)⁻¹ := by
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero (affineMatrix x)
    (by rwa [affineMatrix_det])
  let b := Matrix.GeneralLinearGroup.mkOfDetNeZero (affineAdjugate x)
    (by rwa [affineAdjugate_det])
  have hab : a * b = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (delta x) hx) := by
    apply Units.ext
    change affineMatrix x * affineAdjugate x = Matrix.scalar (Fin 2) (delta x)
    rw [affineAdjugate_eq, Matrix.mul_adjugate, affineMatrix_det]
    ext i j
    simp [Matrix.scalar, Matrix.one_apply, Matrix.diagonal_apply]
  have hm : Matrix.ProjGenLinGroup.mk b = (Matrix.ProjGenLinGroup.mk a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul Matrix.ProjGenLinGroup.mk, hab, Matrix.ProjGenLinGroup.mk_scalar]
  have hx' : affinePoint x = Matrix.ProjGenLinGroup.mk a := by
    unfold affinePoint
    rw [dif_pos (show delta x ≠ 0 from hx)]
  rw [hx', ← hm]

def affineTranslate (a b : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Coordinates) : Coordinates := matrixRatios (a.val * affineMatrix x * b.val)

theorem contDiffAt_affineTranslate (a b : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Coordinates) (hx : (a.val * affineMatrix x * b.val) 0 0 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (affineTranslate a b) x := by
  have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Coordinates => affineMatrix x i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp contDiff_affineMatrix) i)) j
  have hm : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Coordinates => a.val * affineMatrix x * b.val) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((contDiff_const.mul (he 0 0) |>.add (contDiff_const.mul (he 1 0))).mul
      contDiff_const).add
      ((contDiff_const.mul (he 0 1) |>.add (contDiff_const.mul (he 1 1))).mul
        contDiff_const)
  exact (contDiffAt_matrixRatios _ hx).comp x hm.contDiffAt

theorem affineTranslate_eq_inverse_translate (a b : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Coordinates) (hx : x ∈ affineSource) :
    affineTranslate a b x = affineInverse
      (Matrix.ProjGenLinGroup.mk a * affinePoint x * Matrix.ProjGenLinGroup.mk b) := by
  unfold affinePoint
  rw [dif_pos (show delta x ≠ 0 from hx), ← map_mul Matrix.ProjGenLinGroup.mk,
    ← map_mul Matrix.ProjGenLinGroup.mk, matrixRatios_mk]
  rfl

theorem affineTranslate_denominator (a b : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Coordinates) (hx : x ∈ affineSource) :
    (a.val * affineMatrix x * b.val) 0 0 ≠ 0 ↔
      Matrix.ProjGenLinGroup.mk a * affinePoint x * Matrix.ProjGenLinGroup.mk b ∈
        affineTarget := by
  unfold affinePoint
  rw [dif_pos (show delta x ≠ 0 from hx), ← map_mul Matrix.ProjGenLinGroup.mk,
    ← map_mul Matrix.ProjGenLinGroup.mk, target_mk]
  rfl

end AffineConstruction

theorem one_mem_affineTarget : (1 : Group) ∈ affineTarget := by
  rw [← Matrix.ProjGenLinGroup.mk_one, target_mk]
  simp

open scoped Matrix.Norms.Elementwise

namespace AffineHaarFrame

def leftFrame (x : Coordinates) : Matrix (Fin 3) (Fin 3) ℂ :=
  let d := 1 + complexCoordinates x 0
  let b := complexCoordinates x 1
  let c := complexCoordinates x 2
  !![d, c, -d * b; b, 1, -(b ^ 2); 0, 0, delta x]

def leftFrameLinear (x : Coordinates) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  Matrix.toLin' (leftFrame x)

def leftFrameCLM (x : Coordinates) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  (leftFrameLinear x).toContinuousLinearMap

def coordinatesEquiv : Coordinates ≃ₗ[ℝ] (Fin 3 → ℂ) where
  toFun := complexCoordinates
  invFun z := ![(z 0).re, (z 0).im, (z 1).re, (z 1).im, (z 2).re, (z 2).im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by
    ext i
    fin_cases i <;> apply Complex.ext <;> simp [complexCoordinates]
  map_add' x y := by
    ext i
    fin_cases i <;> apply Complex.ext <;> simp [complexCoordinates]
  map_smul' r x := by
    ext i
    fin_cases i <;> apply Complex.ext <;> simp [complexCoordinates, Complex.real_smul]

def coordinatesCLE : Coordinates ≃L[ℝ] (Fin 3 → ℂ) :=
  coordinatesEquiv.toContinuousLinearEquiv

end AffineHaarFrame

end DedekindZetaZeroFree.PGLComplex

end

section

noncomputable section
namespace DedekindZetaZeroFree.PGLComplex
open MeasureTheory Topology
open scoped Matrix.Norms.Operator Manifold ContDiff

private theorem smooth_coordinate (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Coordinates => complexCoordinates x i) := by
  exact (contDiff_pi.mp contDiff_complexCoordinates) i
theorem contDiff_delta : ContDiff ℝ (⊤ : ℕ∞) delta :=
  (contDiff_const.add (smooth_coordinate 0)).sub
    ((smooth_coordinate 1).mul (smooth_coordinate 2))

section AffineConstruction
open scoped Matrix.Norms.Elementwise

def affineMultiply (p : Coordinates × Coordinates) : Coordinates :=
  matrixRatios (affineMatrix p.1 * affineMatrix p.2)

theorem affineMultiply_denominator (x y : Coordinates) :
    (affineMatrix x * affineMatrix y) 0 0 =
      1 + complexCoordinates x 1 * complexCoordinates y 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, affineMatrix]

theorem contDiffAt_affineMultiply (p : Coordinates × Coordinates)
    (hp : 1 + complexCoordinates p.1 1 * complexCoordinates p.2 2 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) affineMultiply p := by
  have hm : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Coordinates × Coordinates => affineMatrix p.1 * affineMatrix p.2) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Coordinates => affineMatrix x i j) :=
      (contDiff_pi.mp ((contDiff_pi.mp contDiff_affineMatrix) i)) j
    exact ((he i 0).comp contDiff_fst |>.mul ((he 0 j).comp contDiff_snd)).add
      ((he i 1).comp contDiff_fst |>.mul ((he 1 j).comp contDiff_snd))
  apply (contDiffAt_matrixRatios _ ?_).comp p hm.contDiffAt
  rwa [affineMultiply_denominator]

def affineInvert (x : Coordinates) : Coordinates := matrixRatios (affineAdjugate x)

theorem contDiffAt_affineInvert (x : Coordinates)
    (hx : 1 + complexCoordinates x 0 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) affineInvert x := by
  apply (contDiffAt_matrixRatios _ ?_).comp x contDiff_affineAdjugate.contDiffAt
  simpa [affineAdjugate] using hx

theorem affineMultiply_eq_inverse_mul (x y : Coordinates)
    (hx : x ∈ affineSource) (hy : y ∈ affineSource) :
    affineMultiply (x, y) = affineInverse (affinePoint x * affinePoint y) := by
  unfold affinePoint
  rw [dif_pos (show delta x ≠ 0 from hx), dif_pos (show delta y ≠ 0 from hy),
    ← map_mul Matrix.ProjGenLinGroup.mk, matrixRatios_mk]
  rfl

theorem affineMultiply_mem_source (x y : Coordinates)
    (hx : x ∈ affineSource) (hy : y ∈ affineSource)
    (hp : 1 + complexCoordinates x 1 * complexCoordinates y 2 ≠ 0) :
    affineMultiply (x, y) ∈ affineSource := by
  rw [affineMultiply_eq_inverse_mul x y hx hy]
  apply inverse_source
  unfold affinePoint
  rw [dif_pos (show delta x ≠ 0 from hx), dif_pos (show delta y ≠ 0 from hy),
    ← map_mul Matrix.ProjGenLinGroup.mk, target_mk]
  change (affineMatrix x * affineMatrix y) 0 0 ≠ 0
  rwa [affineMultiply_denominator]

theorem affinePoint_affineMultiply (x y : Coordinates)
    (hx : x ∈ affineSource) (hy : y ∈ affineSource)
    (hp : 1 + complexCoordinates x 1 * complexCoordinates y 2 ≠ 0) :
    affinePoint (affineMultiply (x, y)) = affinePoint x * affinePoint y := by
  rw [affineMultiply_eq_inverse_mul x y hx hy]
  apply point_inverse
  unfold affinePoint
  rw [dif_pos (show delta x ≠ 0 from hx), dif_pos (show delta y ≠ 0 from hy),
    ← map_mul Matrix.ProjGenLinGroup.mk, target_mk]
  change (affineMatrix x * affineMatrix y) 0 0 ≠ 0
  rwa [affineMultiply_denominator]

theorem affineInvert_eq_inverse_inv (x : Coordinates) (hx : x ∈ affineSource) :
    affineInvert x = affineInverse (affinePoint x)⁻¹ := by
  rw [← affineAdjugate_class x hx, matrixRatios_mk]
  rfl

theorem affineInvert_mem_source (x : Coordinates) (hx : x ∈ affineSource)
    (hi : 1 + complexCoordinates x 0 ≠ 0) : affineInvert x ∈ affineSource := by
  let b := Matrix.GeneralLinearGroup.mkOfDetNeZero (affineAdjugate x)
    (by rwa [affineAdjugate_det])
  have hb : b.val 0 0 ≠ 0 := by simpa [b, affineAdjugate] using hi
  exact raw_source b hb

theorem affinePoint_affineInvert (x : Coordinates) (hx : x ∈ affineSource)
    (hi : 1 + complexCoordinates x 0 ≠ 0) :
    affinePoint (affineInvert x) = (affinePoint x)⁻¹ := by
  have he := affineInvert_eq_inverse_inv x hx
  have hs := affineInvert_mem_source x hx hi
  have ht : (affinePoint x)⁻¹ ∈ affineTarget := by
    rw [← affineAdjugate_class x hx, target_mk]
    simpa [Matrix.GeneralLinearGroup.mkOfDetNeZero, affineAdjugate] using hi
  rw [he, point_inverse _ ht]

theorem translatedAffineChart_source (g : Group) :
    (translatedAffineChart g).source = {h | g⁻¹ * h ∈ affineTarget} := by
  ext h
  simp [translatedAffineChart, OpenPartialHomeomorph.trans_target,
    Homeomorph.mulLeft_symm]

theorem translatedAffineChart_target (g : Group) :
    (translatedAffineChart g).target = affineSource := by
  ext x
  simp [translatedAffineChart, OpenPartialHomeomorph.trans_source]

theorem translatedAffineChart_apply (g h : Group)
    (hh : g⁻¹ * h ∈ affineTarget) :
    translatedAffineChart g h = affineInverse (g⁻¹ * h) := by
  change affineChart.symm (g⁻¹ * h) = _
  exact affineChart_symm_apply _ hh

theorem translatedAffineChart_symm_apply (g : Group) (x : Coordinates)
    (hx : x ∈ affineSource) :
    (translatedAffineChart g).symm x = g * affinePoint x := by
  change g * affineChart x = _
  rw [affineChart_apply x hx]

 theorem affine_isManifold : @IsManifold ℝ _ Coordinates _ _ Coordinates _
    (𝓘(ℝ, Coordinates)) (↑(⊤ : ℕ∞) : ℕ∞ω) Group _ affineChartedSpace := by
  letI := affineChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨g, rfl⟩ := he
  obtain ⟨h, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id]
  intro x hx
  have hsource : ∀ y ∈ ((translatedAffineChart g).symm ≫ₕ translatedAffineChart h).source,
      y ∈ affineSource ∧ h⁻¹ * (g * affinePoint y) ∈ affineTarget := by
    intro y hy
    simp only [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_source,
      translatedAffineChart_target, Set.mem_inter_iff, Set.mem_preimage] at hy
    refine ⟨hy.1, ?_⟩
    rw [translatedAffineChart_symm_apply g y hy.1, translatedAffineChart_source] at hy
    exact hy.2
  obtain ⟨hxS, ht⟩ := hsource x hx
  let a : Matrix.GeneralLinearGroup (Fin 2) ℂ := (h⁻¹ * g).out
  have ha : Matrix.ProjGenLinGroup.mk a = h⁻¹ * g := Quotient.out_eq _
  have hb : Matrix.ProjGenLinGroup.mk (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) = 1 :=
    Matrix.ProjGenLinGroup.mk_one
  have hd : (a.val * affineMatrix x * (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ).val) 0 0 ≠ 0 := by
    rw [affineTranslate_denominator a 1 x hxS, ha, hb, mul_one, mul_assoc]
    exact ht
  have he : ∀ y ∈ ((translatedAffineChart g).symm ≫ₕ translatedAffineChart h).source,
      ((translatedAffineChart g).symm ≫ₕ translatedAffineChart h) y = affineTranslate a 1 y := by
    intro y hy
    obtain ⟨hyS, hy'⟩ := hsource y hy
    change translatedAffineChart h ((translatedAffineChart g).symm y) = _
    rw [translatedAffineChart_symm_apply g y hyS,
      translatedAffineChart_apply h _ hy', affineTranslate_eq_inverse_translate a 1 y hyS,
      ha, hb, mul_one, mul_assoc]
  exact ((contDiffAt_affineTranslate a 1 x hd).contDiffWithinAt).congr he (he x hx)

end AffineConstruction

set_option backward.isDefEq.respectTransparency false in
private theorem affineChart_normalized : AffineLie.NormalizedChart affineChart where
  source := affineChart_source
  target := affineChart_target
  displayed x hx := by
    change affineChart x = Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.mkOfDetNeZero (affineMatrix x) _)
    change delta x ≠ 0 at hx
    rw [affineChart_apply x hx]
    unfold affinePoint
    rw [dif_pos hx]

open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in

theorem affine_lie_structure : ∃ C : ChartedSpace Coordinates Group,
    letI := C
    ∃ L : LieGroup (𝓘(ℝ, Coordinates)) (↑(⊤ : ℕ∞) : ℕ∞ω) Group,
      ∀ g : Group, chartAt Coordinates g =
        ((affineChart.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).symm) := by
  refine ⟨affineChartedSpace, ?_⟩
  letI := affineChartedSpace
  haveI := affine_isManifold
  have hm : ContMDiff ((𝓘(ℝ, Coordinates)).prod (𝓘(ℝ, Coordinates)))
      (𝓘(ℝ, Coordinates)) (↑(⊤ : ℕ∞) : ℕ∞ω) (fun p : Group × Group => p.1 * p.2) := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨continuous_mul.continuousAt, ?_⟩
    rw [extChartAt_prod]
    simp only [PartialEquiv.prod_coe, PartialEquiv.prod_coe_symm,
      ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ, Set.univ_prod_univ]
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
    change ContDiffWithinAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun z : Coordinates × Coordinates => translatedAffineChart (p.1 * p.2)
        ((p.1 * affineChart z.1) * (p.2 * affineChart z.2))) Set.univ
      (translatedAffineChart p.1 p.1, translatedAffineChart p.2 p.2)
    have hz (g : Group) : translatedAffineChart g g = 0 := by
      change affineChart.symm (g⁻¹ * g) = 0
      rw [inv_mul_cancel, ← affineChart_zero]
      exact affineChart.left_inv (by simp)
    rw [hz, hz]
    rw [contDiffWithinAt_univ]
    let a : Matrix.GeneralLinearGroup (Fin 2) ℂ := p.2.out
    have ha : Matrix.ProjGenLinGroup.mk a = p.2 := Quotient.out_eq _
    let F (z : Coordinates × Coordinates) :=
      matrixRatios ((a⁻¹).val * affineMatrix z.1 * a.val * affineMatrix z.2)
    have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Coordinates × Coordinates =>
          ((a⁻¹).val * affineMatrix z.1 * a.val * affineMatrix z.2) i j) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have hm (i j : Fin 2) :=
        (contDiff_pi.mp ((contDiff_pi.mp contDiff_affineMatrix) i)) j
      fun_prop
    have hm : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Coordinates × Coordinates =>
          (a⁻¹).val * affineMatrix z.1 * a.val * affineMatrix z.2) :=
      contDiff_pi.mpr (fun i => contDiff_pi.mpr (he i))
    have hmat : affineMatrix 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [affineMatrix, complex_zero]
    have hd : ((a⁻¹).val * affineMatrix 0 * a.val * affineMatrix 0) 0 0 ≠ 0 := by
      rw [hmat, mul_one, mul_one, ← Units.val_mul, inv_mul_cancel]
      simp
    have hf : ContDiffAt ℝ (⊤ : ℕ∞) F (0,0) := by
      exact (contDiffAt_matrixRatios _ hd).comp (0,0) hm.contDiffAt
    apply hf.congr_of_eventuallyEq
    have hn : ∀ᶠ z : Coordinates × Coordinates in 𝓝 (0,0),
        z.1 ∈ affineSource ∧ z.2 ∈ affineSource ∧
        ((a⁻¹).val * affineMatrix z.1 * a.val * affineMatrix z.2) 0 0 ≠ 0 := by
      have h0 : IsOpen {z : Coordinates × Coordinates |
          z.1 ∈ affineSource ∧ z.2 ∈ affineSource ∧
          ((a⁻¹).val * affineMatrix z.1 * a.val * affineMatrix z.2) 0 0 ≠ 0} :=
        by
          change IsOpen (Prod.fst ⁻¹' affineSource ∩ (Prod.snd ⁻¹' affineSource ∩
            {z | ((a⁻¹).val * affineMatrix z.1 * a.val * affineMatrix z.2) 0 0 ≠ 0}))
          exact (open_source.preimage continuous_fst).inter
            ((open_source.preimage continuous_snd).inter
              (isOpen_ne_fun (he 0 0).continuous continuous_const))
      exact h0.mem_nhds ⟨by simp, by simp, hd⟩
    filter_upwards [hn] with z hz
    have hg : (p.1 * p.2)⁻¹ * (p.1 * affinePoint z.1 * (p.2 * affinePoint z.2)) ∈
        affineTarget := by
      unfold affinePoint
      rw [dif_pos (show delta z.1 ≠ 0 from hz.1),
        dif_pos (show delta z.2 ≠ 0 from hz.2.1)]
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [← ha, ← map_inv, ← map_mul Matrix.ProjGenLinGroup.mk,
        ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, target_mk]
      simpa only [Units.val_mul, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.GeneralLinearGroup.mk', Matrix.unitOfDetInvertible, unitOfInvertible,
        mul_assoc] using hz.2.2
    rw [affineChart_apply z.1 hz.1, affineChart_apply z.2 hz.2.1,
      translatedAffineChart_apply _ _ hg]
    change _ = matrixRatios _
    unfold affinePoint
    rw [dif_pos (show delta z.1 ≠ 0 from hz.1),
      dif_pos (show delta z.2 ≠ 0 from hz.2.1)]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [← ha, ← map_inv, ← map_mul Matrix.ProjGenLinGroup.mk,
      ← map_mul Matrix.ProjGenLinGroup.mk, ← map_mul Matrix.ProjGenLinGroup.mk, matrixRatios_mk]
    rfl
  have hi : ContMDiff (𝓘(ℝ, Coordinates)) (𝓘(ℝ, Coordinates))
      (↑(⊤ : ℕ∞) : ℕ∞ω) (fun g : Group => g⁻¹) := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
      ModelWithCorners.range_eq_univ]
    rw [Set.range_id]
    change ContDiffWithinAt ℝ (↑(⊤ : ℕ∞) : ℕ∞ω)
      (fun z : Coordinates => translatedAffineChart p⁻¹ (p * affineChart z)⁻¹)
      Set.univ (translatedAffineChart p p)
    have hz : translatedAffineChart p p = 0 := by
      change affineChart.symm (p⁻¹ * p) = 0
      rw [inv_mul_cancel, ← affineChart_zero]
      exact affineChart.left_inv (by simp)
    rw [hz, contDiffWithinAt_univ]
    let a : Matrix.GeneralLinearGroup (Fin 2) ℂ := p.out
    have ha : Matrix.ProjGenLinGroup.mk a = p := Quotient.out_eq _
    let F (z : Coordinates) := matrixRatios (a.val * affineAdjugate z * (a⁻¹).val)
    have he (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Coordinates => (a.val * affineAdjugate z * (a⁻¹).val) i j) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have hm (i j : Fin 2) :=
        (contDiff_pi.mp ((contDiff_pi.mp contDiff_affineAdjugate) i)) j
      fun_prop
    have hm : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Coordinates => a.val * affineAdjugate z * (a⁻¹).val) :=
      contDiff_pi.mpr (fun i => contDiff_pi.mpr (he i))
    have hmat : affineAdjugate 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [affineAdjugate, complex_zero]
    have hd : (a.val * affineAdjugate 0 * (a⁻¹).val) 0 0 ≠ 0 := by
      rw [hmat, mul_one, ← Units.val_mul, mul_inv_cancel]
      simp
    have hf : ContDiffAt ℝ (⊤ : ℕ∞) F 0 := by
      exact (contDiffAt_matrixRatios _ hd).comp 0 hm.contDiffAt
    apply hf.congr_of_eventuallyEq
    have hn : ∀ᶠ z : Coordinates in 𝓝 0, z ∈ affineSource ∧
        (a.val * affineAdjugate z * (a⁻¹).val) 0 0 ≠ 0 :=
      (open_source.inter (isOpen_ne_fun (he 0 0).continuous continuous_const)).mem_nhds
        ⟨zero_mem_affineSource, hd⟩
    filter_upwards [hn] with z hz
    let b := Matrix.GeneralLinearGroup.mkOfDetNeZero (affineAdjugate z)
      (by rw [affineAdjugate_det]; exact hz.1)
    have hb : Matrix.ProjGenLinGroup.mk b = (affinePoint z)⁻¹ :=
      affineAdjugate_class z hz.1
    have heq : p * (p * affinePoint z)⁻¹ = Matrix.ProjGenLinGroup.mk (a * b * a⁻¹) := by
      rw [map_mul, map_mul, map_inv, ha, hb, mul_inv_rev, mul_assoc]
    have ht : (p⁻¹)⁻¹ * (p * affinePoint z)⁻¹ ∈ affineTarget := by
      rw [inv_inv, heq, target_mk]
      change (a.val * affineAdjugate z * (a⁻¹).val) 0 0 ≠ 0
      exact hz.2
    rw [affineChart_apply z hz.1, translatedAffineChart_apply _ _ ht,
      inv_inv, heq, matrixRatios_mk]
    rfl
  refine ⟨?_, fun _ => rfl⟩
  exact { toIsManifold := affine_isManifold
          contMDiff_mul := hm
          contMDiff_inv := hi }

namespace AffineHaarFrame

theorem leftFrame_det (x : Coordinates) : (leftFrame x).det = delta x ^ 2 := by
  simp [leftFrame, Matrix.det_fin_three, delta]
  ring

theorem leftFrame_det_ne_zero (x : Coordinates) (hx : x ∈ affineSource) :
    (leftFrame x).det ≠ 0 := by
  rw [leftFrame_det]
  exact pow_ne_zero _ hx

theorem leftFrame_real_det (x : Coordinates) :
    ((leftFrameLinear x).restrictScalars ℝ).det = ‖delta x‖ ^ 4 := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  have h : (leftFrameLinear x).det = delta x ^ 2 := by
    rw [leftFrameLinear, LinearMap.det_toLin', leftFrame_det]
  rw [h, Complex.normSq_eq_norm_sq, norm_pow]
  ring

def complexLeft (x : Coordinates) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let d := 1 + complexCoordinates x 0
  let b := complexCoordinates x 1
  let c := complexCoordinates x 2
  ![(c * z 1 + d * (1 + z 0)) / (1 + b * z 2) - 1,
    (z 1 + b * (1 + z 0)) / (1 + b * z 2),
    (c + d * z 2) / (1 + b * z 2)]

theorem complexLeft_affineMultiply (x y : Coordinates) :
    complexCoordinates (affineMultiply (x, y)) = complexLeft x (complexCoordinates y) := by
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [affineMultiply, matrixRatios, complexCoordinates, complexLeft,
      Matrix.mul_apply, Fin.sum_univ_two, affineMatrix]

theorem complexLeft_hasFDerivAt (x : Coordinates) :
    HasFDerivAt (complexLeft x) (leftFrameCLM x) 0 := by
  let P (i : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hp (i : Fin 3) : HasFDerivAt (fun z : Fin 3 → ℂ => z i) (P i) 0 :=
    (P i).hasFDerivAt
  let d := 1 + complexCoordinates x 0
  let b := complexCoordinates x 1
  let c := complexCoordinates x 2
  have hden : HasFDerivAt (fun z : Fin 3 → ℂ => 1 + b * z 2) (b • P 2) 0 := by
    simpa using (hp 2).const_mul b |>.const_add 1
  have hi : HasFDerivAt (fun z : Fin 3 → ℂ => (1 + b * z 2)⁻¹) (-b • P 2) 0 := by
    have hi0 : HasFDerivAt (fun z : ℂ => z⁻¹)
        (-ContinuousLinearMap.mulLeftRight ℂ ℂ 1 1) (1 + b * (0 : Fin 3 → ℂ) 2) := by
      simpa using (hasFDerivAt_inv' (𝕜 := ℂ) (R := ℂ) (x := 1) (by norm_num))
    convert hi0.comp 0 hden using 1 <;>
      ext z <;> simp [P, ContinuousLinearMap.mulLeftRight_apply]
  have hu := ((hp 1).const_mul c |>.add ((hp 0).const_add 1 |>.const_mul d)).mul hi |>.sub_const 1
  have hb := ((hp 1).add ((hp 0).const_add 1 |>.const_mul b)).mul hi
  have hc := ((hp 2).const_mul d |>.const_add c).mul hi
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · convert hu using 1 <;> ext z <;>
      simp [complexLeft, div_eq_mul_inv, leftFrameCLM, leftFrameLinear,
        leftFrame, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, P, d, b, c] <;> ring
  · convert hb using 1 <;> ext z <;>
      simp [complexLeft, div_eq_mul_inv, leftFrameCLM, leftFrameLinear,
        leftFrame, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, P, d, b, c] <;> ring
  · convert hc using 1 <;> ext z <;>
      simp [complexLeft, div_eq_mul_inv, leftFrameCLM, leftFrameLinear,
        leftFrame, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, P, d, b, c, delta] <;> ring

def realFrame (x : Coordinates) : Coordinates →L[ℝ] Coordinates :=
  coordinatesCLE.symm.toContinuousLinearMap.comp
    (((leftFrameCLM x).restrictScalars ℝ).comp coordinatesCLE.toContinuousLinearMap)

theorem realFrame_det (x : Coordinates) : (realFrame x).toLinearMap.det = ‖delta x‖ ^ 4 := by
  change (coordinatesEquiv.symm.toLinearMap.comp
    (((leftFrameLinear x).restrictScalars ℝ).comp coordinatesEquiv.toLinearMap)).det = _
  simpa using (LinearMap.det_conj ((leftFrameLinear x).restrictScalars ℝ)
    coordinatesEquiv.symm).trans (leftFrame_real_det x)

theorem affineMultiply_hasFDerivAt (x : Coordinates) :
    HasFDerivAt (fun y => affineMultiply (x, y)) (realFrame x) 0 := by
  have hzero : coordinatesCLE (0 : Coordinates) = 0 := map_zero coordinatesCLE
  have hc : HasFDerivAt (complexLeft x) ((leftFrameCLM x).restrictScalars ℝ)
      (coordinatesCLE 0) := by
    rw [hzero]
    exact (complexLeft_hasFDerivAt x).restrictScalars ℝ
  have h := (coordinatesCLE.symm.toContinuousLinearMap.hasFDerivAt).comp 0
    (hc.comp 0 coordinatesCLE.toContinuousLinearMap.hasFDerivAt)
  have he : (fun y => coordinatesCLE.symm (complexLeft x (coordinatesCLE y))) =
      (fun y => affineMultiply (x, y)) := by
    funext y
    apply coordinatesEquiv.injective
    change coordinatesEquiv (coordinatesEquiv.symm _) = _
    rw [coordinatesEquiv.apply_symm_apply]
    exact (complexLeft_affineMultiply x y).symm
  change HasFDerivAt (fun y => coordinatesCLE.symm (complexLeft x (coordinatesCLE y)))
    (realFrame x) 0 at h
  rwa [he] at h

end AffineHaarFrame

set_option backward.isDefEq.respectTransparency false in

theorem affine_haar_density (μ : Measure Group) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧
      Measure.map affineChart.symm (μ.restrict affineTarget) =
        (volume.withDensity (fun x : Coordinates =>
          ENNReal.ofReal (c / ‖delta x‖ ^ 4))).restrict affineSource := by
  rcases affine_lie_structure with ⟨C, L, hc⟩
  letI := C
  letI := L
  obtain ⟨ν, hν, hd⟩ := AffineLie.normalized_frame_haar
    affineChart affineChart_normalized hc AffineHaarFrame.realFrame
    AffineHaarFrame.affineMultiply_hasFDerivAt AffineHaarFrame.realFrame_det
  letI := hν
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) := by
    change LocallyCompactSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : LocallyCompactSpace Group := by
    change LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
    infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology Group := by
    change SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
    infer_instance
  have hw : Measurable (fun x : Coordinates => 1 / ‖delta x‖ ^ 4) := by
    exact measurable_const.div (contDiff_delta.continuous.measurable.norm.pow_const 4)
  obtain ⟨c, hcpos, he⟩ := AffineLie.haar_chart_density_comparison
    affineChart (fun x => 1 / ‖delta x‖ ^ 4) hw μ ν hd
  refine ⟨c, hcpos, ?_⟩
  simpa only [affineChart_source, affineChart_target, mul_one_div] using he

end DedekindZetaZeroFree.PGLComplex

end
end

end
