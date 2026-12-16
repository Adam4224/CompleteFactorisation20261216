-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import DZ436.P0249
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Lp.MeasurePreservingEquivalences
section




/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/MeasureTheory/Function/Lp/CompMeasurePreservingEquiv.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



open scoped ENNReal

namespace MeasureTheory

namespace Lp

@[simp]
theorem compMeasurePreservingₗᵢ_apply {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E] {f : α → β}
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]
    (hf : MeasurePreserving f μ μb) (x : Lp E p μb) :
    compMeasurePreservingₗᵢ 𝕜 f hf x = compMeasurePreserving f hf x :=
  rfl

@[simp]
theorem compMeasurePreserving_toLp {α β E : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β]
    [BorelSpace β] [NormedAddCommGroup E] [SecondCountableTopologyEither α E]
    [SecondCountableTopologyEither β E] {μ : Measure α} {μb : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure μb] {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (F : C(β, E)) (φ : C(α, β)) (hφ : MeasurePreserving φ μ μb) :
    compMeasurePreserving φ hφ (ContinuousMap.toLp p μb 𝕜 F) =
      ContinuousMap.toLp p μ 𝕜 (F.comp φ) := by
  refine Lp.ext ((coeFn_compMeasurePreserving _ hφ).trans ?_)
  exact (hφ.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := p) μb F)).trans
      (ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := p) μ (F.comp φ)).symm

end Lp

end MeasureTheory

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LpClassFunctions
section






/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/MeasureTheory/Group/Conjugation.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



open MeasureTheory

open scoped ENNReal

namespace DedekindZetaZeroFree.TauCeti

variable {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure G}

section DivInvMonoid

variable [DivInvMonoid G] [MeasurableMul G]

instance instMeasurableConstSMulConjAct : MeasurableConstSMul (ConjAct G) G where
  measurable_const_smul c := by
    simp only [ConjAct.smul_def]
    exact (measurable_id.const_mul _).mul_const _

instance instSMulInvariantMeasureConjAct [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    SMulInvariantMeasure (ConjAct G) G μ where
  measure_preimage_smul c s hs := by
    simp only [ConjAct.smul_def]
    exact ((measurePreserving_mul_right μ (ConjAct.ofConjAct c)⁻¹).comp
      (measurePreserving_mul_left μ (ConjAct.ofConjAct c))).measure_preimage hs.nullMeasurableSet

end DivInvMonoid

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

section Group

variable [Group G] [MeasurableMul G] [SMulInvariantMeasure (ConjAct G) G μ]

def classFunctionLp (𝕜 E : Type*) [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (p : ℝ≥0∞) (μ : Measure G) [SMulInvariantMeasure (ConjAct G) G μ] :
    Submodule 𝕜 (Lp E p μ) where
  carrier := {f | ∀ c : (ConjAct G)ᵈᵐᵃ, c • f = f}
  add_mem' hf hg c := by rw [DomMulAct.smul_Lp_add, hf c, hg c]
  zero_mem' c := DomMulAct.smul_Lp_zero c
  smul_mem' a _ hf c := by rw [smul_comm, hf c]

variable {𝕜} in

@[simp]
theorem mem_classFunctionLp_iff {f : Lp E p μ} :
    f ∈ classFunctionLp 𝕜 E p μ ↔ ∀ c : (ConjAct G)ᵈᵐᵃ, c • f = f :=
  Iff.rfl

section Topology

variable [Fact (1 ≤ p)]

theorem isClosed_classFunctionLp : IsClosed (classFunctionLp 𝕜 E p μ : Set (Lp E p μ)) := by
  have : (classFunctionLp 𝕜 E p μ : Set (Lp E p μ)) =
      ⋂ c : (ConjAct G)ᵈᵐᵃ, {f : Lp E p μ | c • f = f} := by
    ext f
    simp
  rw [this]
  exact isClosed_iInter fun c ↦ isClosed_eq (continuous_const_smul c) continuous_id

instance instCompleteSpaceClassFunctionLp [CompleteSpace E] :
    CompleteSpace (classFunctionLp 𝕜 E p μ) :=
  (isClosed_classFunctionLp 𝕜).completeSpace_coe

end Topology

end Group

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Sphere.EuclideanAreaNormalization
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse.RawSphereProjection
open MeasureTheory Set
open scoped Pointwise ENNReal

abbrev rawAmbient := EuclideanSpace ℝ (Fin 3)
abbrev rawSphere := ↥(Metric.sphere (0 : rawAmbient) 1)

noncomputable def rawSphereArea : Measure rawSphere :=
  ((volume : Measure rawAmbient).toSphere Set.univ)⁻¹ •
    (volume : Measure rawAmbient).toSphere

theorem rawSphereArea_isProbabilityMeasure : IsProbabilityMeasure rawSphereArea := by
  constructor
  rw [rawSphereArea, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero volume)).ne'
    (measure_ne_top _ _)

lemma raw_mass :
    (volume : Measure rawAmbient).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  have hd : Module.finrank ℝ rawAmbient = 3 := by simp [rawAmbient]
  simp only [hd, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring
lemma coordinate_bound (y : rawSphere) (i : Fin 3) :
    -1 ≤ (y : rawAmbient) i ∧ (y : rawAmbient) i ≤ 1 := by
  have h : ‖(y : rawAmbient) i‖ ≤ 1 := by
    calc
      _ ≤ ‖(y : rawAmbient)‖ := PiLp.norm_apply_le _ _
      _ = 1 := mem_sphere_zero_iff_norm.mp y.property
  simpa [Real.norm_eq_abs, abs_le] using h

noncomputable def split : rawAmbient ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm |>.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))
lemma split_preserving : MeasurePreserving split := by
  exact (PiLp.volume_preserving_ofLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))))
lemma split_symm_apply (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    split.symm (z,w) = WithLp.toLp 2 (Fin.cons z w.ofLp) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [split, MeasurableEquiv.prodCongr] <;> rfl
lemma split_norm_sq (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖split.symm (z,w)‖ ^ 2 = z ^ 2 + ‖w‖ ^ 2 := by
  rw [split_symm_apply]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

lemma north_cone (t : ℝ) (i : Fin 3) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' {y : rawSphere | t ≤ (y : rawAmbient) i}) =
      {v : rawAmbient | 0 < ‖v‖ ∧ ‖v‖ < 1 ∧ t * ‖v‖ ≤ v i} := by
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hn : ‖r • (y : rawAmbient)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        mem_sphere_zero_iff_norm.mp y.property, mul_one]
    simp only [mem_setOf_eq, hn]
    refine ⟨hr.1, hr.2, ?_⟩
    change t * r ≤ r * (y : rawAmbient) i
    simpa only [mul_comm t r] using mul_le_mul_of_nonneg_left hy hr.1.le
  · rintro ⟨hp, hlt, hi⟩
    let y : rawSphere := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
    refine ⟨‖v‖, ⟨hp, hlt⟩, y, ⟨y, ?_, rfl⟩, ?_⟩
    · change t ≤ ‖v‖⁻¹ * v i
      exact (le_inv_mul_iff₀ hp).mpr (by simpa only [mul_comm] using hi)
    · simp [y, smul_smul, hp.ne']
lemma north_cone_Fubini (t : ℝ) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' {y : rawSphere | t ≤ (y : rawAmbient) 0})) =
      ∫⁻ z : ℝ, volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖split.symm (z,w)‖ ∧
        ‖split.symm (z,w)‖ < 1 ∧
        t * ‖split.symm (z,w)‖ ≤ z} := by
  rw [north_cone]
  have hm : MeasurableSet {v : rawAmbient | 0 < ‖v‖ ∧ ‖v‖ < 1 ∧ t * ‖v‖ ≤ v 0} := by
    measurability
  rw [← split_preserving.symm.measure_preimage hm.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply (split.symm.measurable hm)]
  congr 1
lemma north_slice_lower {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hz : 0 < z) (hzt : z < t) :
    {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖split.symm (z,w)‖ ∧
        ‖split.symm (z,w)‖ < 1 ∧
        t * ‖split.symm (z,w)‖ ≤ z} =
      Metric.closedBall 0 (Real.sqrt ((z / t) ^ 2 - z ^ 2)) := by
  have hpos : 0 ≤ (z / t) ^ 2 - z ^ 2 := by
    have h : z ≤ z / t := (le_div_iff₀ ht).mpr (by nlinarith)
    nlinarith [div_pos hz ht]
  ext w
  have hn := split_norm_sq z w
  have hn0 := norm_nonneg (split.symm (z,w))
  have hw0 := norm_nonneg w
  have hs := Real.sq_sqrt hpos
  have hzdiv := div_pos hz ht
  have hdiv : z / t < 1 := (div_lt_one ht).mpr hzt
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨_, _, hc⟩
    have hc' : ‖split.symm (z,w)‖ ≤ z / t :=
      (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hc)
    have : ‖w‖ ^ 2 ≤ (Real.sqrt ((z / t) ^ 2 - z ^ 2)) ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ hw0 (Real.sqrt_nonneg _)).mp this
  · intro hw
    have hwsq : ‖w‖ ^ 2 ≤ (Real.sqrt ((z / t) ^ 2 - z ^ 2)) ^ 2 :=
      (sq_le_sq₀ hw0 (Real.sqrt_nonneg _)).mpr hw
    have hnle : ‖split.symm (z,w)‖ ≤ z / t := by
      apply (sq_le_sq₀ hn0 hzdiv.le).mp
      nlinarith
    refine ⟨?_, lt_of_le_of_lt hnle hdiv, ?_⟩
    · nlinarith [sq_pos_of_pos hz]
    · have := (le_div_iff₀ ht).mp hnle
      simpa only [mul_comm] using this
lemma north_slice_upper {t z : ℝ} (ht : 0 < t) (htz : t ≤ z)
    (hz1 : z < 1) :
    {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖split.symm (z,w)‖ ∧
        ‖split.symm (z,w)‖ < 1 ∧
        t * ‖split.symm (z,w)‖ ≤ z} =
      Metric.ball 0 (Real.sqrt (1 - z ^ 2)) := by
  have hz : 0 < z := lt_of_lt_of_le ht htz
  have hpos : 0 < 1 - z ^ 2 := by nlinarith
  ext w
  have hn := split_norm_sq z w
  have hn0 := norm_nonneg (split.symm (z,w))
  have hw0 := norm_nonneg w
  have hs := Real.sq_sqrt hpos.le
  rw [Metric.mem_ball, dist_zero_right]
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨_, hnlt, _⟩
    apply (sq_lt_sq₀ hw0 (Real.sqrt_nonneg _)).mp
    nlinarith
  · intro hw
    have hwsq := (sq_lt_sq₀ hw0 (Real.sqrt_nonneg _)).mpr hw
    have hnlt : ‖split.symm (z,w)‖ < 1 := by nlinarith
    refine ⟨?_, hnlt, ?_⟩
    · nlinarith [sq_pos_of_pos hz]
    · calc
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hnlt.le ht.le
        _ ≤ z := by simpa using htz
lemma north_slice_empty {t z : ℝ} (ht : 0 < t)
    (hz : z ≤ 0 ∨ 1 ≤ z) :
    {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖split.symm (z,w)‖ ∧
        ‖split.symm (z,w)‖ < 1 ∧
        t * ‖split.symm (z,w)‖ ≤ z} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w
  rintro ⟨hnpos, hnlt, hc⟩
  have hn := split_norm_sq z w
  have hw := sq_nonneg ‖w‖
  have hn0 := norm_nonneg (split.symm (z,w))
  rcases hz with hz | hz
  · nlinarith
  · nlinarith
lemma north_slice_volume_lower {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hz : 0 < z) (hzt : z < t) :
    volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖split.symm (z,w)‖ ∧
        ‖split.symm (z,w)‖ < 1 ∧
        t * ‖split.symm (z,w)‖ ≤ z} =
      ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2)) := by
  rw [north_slice_lower ht ht1 hz hzt, EuclideanSpace.volume_closedBall_fin_two]
  have hpos : 0 ≤ (z / t) ^ 2 - z ^ 2 := by
    have h : z ≤ z / t := (le_div_iff₀ ht).mpr (by nlinarith)
    nlinarith [div_pos hz ht]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hpos,
    ← ENNReal.ofReal_mul hpos, mul_comm]
lemma north_slice_volume_upper {t z : ℝ} (ht : 0 < t) (htz : t ≤ z)
    (hz1 : z < 1) :
    volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖split.symm (z,w)‖ ∧
        ‖split.symm (z,w)‖ < 1 ∧
        t * ‖split.symm (z,w)‖ ≤ z} =
      ENNReal.ofReal (Real.pi * (1 - z ^ 2)) := by
  rw [north_slice_upper ht htz hz1, EuclideanSpace.volume_ball_fin_two]
  have hz : 0 < z := lt_of_lt_of_le ht htz
  have hpos : 0 ≤ 1 - z ^ 2 := by nlinarith
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hpos,
    ← ENNReal.ofReal_mul hpos, mul_comm]

lemma north_cone_integrals {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' {y : rawSphere | t ≤ (y : rawAmbient) 0})) =
      (∫⁻ z in Ioo 0 t, ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2))) +
      (∫⁻ z in Ico t 1, ENNReal.ofReal (Real.pi * (1 - z ^ 2))) := by
  rw [north_cone_Fubini]
  have heq : (fun z : ℝ => volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖split.symm (z,w)‖ ∧
        ‖split.symm (z,w)‖ < 1 ∧
        t * ‖split.symm (z,w)‖ ≤ z}) =
      (Ioo 0 t).indicator (fun z => ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2))) +
      (Ico t 1).indicator (fun z => ENNReal.ofReal (Real.pi * (1 - z ^ 2))) := by
    ext z
    by_cases hz : 0 < z
    · by_cases hzt : z < t
      · simp only [Pi.add_apply, indicator_of_mem (show z ∈ Ioo 0 t from ⟨hz,hzt⟩)]
        rw [north_slice_volume_lower ht ht1 hz hzt,
          indicator_of_notMem (show z ∉ Ico t 1 from fun h => (not_le.mpr hzt) h.1), add_zero]
      · by_cases hz1 : z < 1
        · rw [north_slice_volume_upper ht (le_of_not_gt hzt) hz1]
          simp [indicator_of_notMem (show z ∉ Ioo 0 t from fun h => hzt h.2),
            indicator_of_mem (show z ∈ Ico t 1 from ⟨le_of_not_gt hzt,hz1⟩)]
        · rw [north_slice_empty ht (Or.inr (le_of_not_gt hz1))]
          simp [indicator_of_notMem (show z ∉ Ioo 0 t from fun h => hzt h.2),
            indicator_of_notMem (show z ∉ Ico t 1 from fun h => hz1 h.2)]
    · rw [north_slice_empty ht (Or.inl (le_of_not_gt hz))]
      simp [indicator_of_notMem (show z ∉ Ioo 0 t from fun h => hz h.1),
        indicator_of_notMem (show z ∉ Ico t 1 from fun h => hz (lt_of_lt_of_le ht h.1))]
  rw [heq]
  change (∫⁻ z, (Ioo 0 t).indicator (fun z => ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2))) z +
    (Ico t 1).indicator (fun z => ENNReal.ofReal (Real.pi * (1 - z ^ 2))) z) = _
  rw [lintegral_add_left
    ((Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo)
    ((Ico t 1).indicator _), lintegral_indicator measurableSet_Ioo,
    lintegral_indicator measurableSet_Ico]
lemma north_cone_volume {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' {y : rawSphere | t ≤ (y : rawAmbient) 0})) =
      ENNReal.ofReal (2 * Real.pi / 3 * (1 - t)) := by
  rw [north_cone_integrals ht ht1]
  have hlint : IntegrableOn (fun z : ℝ => Real.pi * ((z / t) ^ 2 - z ^ 2)) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have huint : IntegrableOn (fun z : ℝ => Real.pi * (1 - z ^ 2)) (Ico t 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
  have hln : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun z : ℝ => Real.pi * ((z / t) ^ 2 - z ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    apply mul_nonneg Real.pi_pos.le
    have h : z ≤ z / t := (le_div_iff₀ ht).mpr (by nlinarith [hz.1,hz.2])
    exact sub_nonneg.mpr ((sq_le_sq₀ hz.1.le (div_pos hz.1 ht).le).mpr h)
  have hun : 0 ≤ᵐ[volume.restrict (Ico t 1)] (fun z : ℝ => Real.pi * (1 - z ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    apply mul_nonneg Real.pi_pos.le
    have hz0 := lt_of_lt_of_le ht hz.1
    nlinarith [hz.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hlint hln,
    ← ofReal_integral_eq_lintegral_ofReal huint hun]
  rw [← ENNReal.ofReal_add (integral_nonneg_of_ae hln) (integral_nonneg_of_ae hun)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht1]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_pow 2).div_const _) (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_div, integral_pow,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_const, integral_pow]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, zero_pow, sub_zero, one_pow, one_mul]
  field_simp
  <;> ring

noncomputable def rotation (g : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) (x : rawSphere) : rawSphere :=
  ⟨g x, by simpa only [mem_sphere_zero_iff_norm, g.norm_map] using x.property⟩
lemma rotation_continuous (g : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) :
    Continuous (rotation g) := by
  exact (g.continuous.comp continuous_subtype_val).subtype_mk _
lemma rotation_cone_preimage (g : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) (s : Set rawSphere) :
    g ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
    Ioo (0 : ℝ) 1 • (Subtype.val '' (rotation g ⁻¹' s)) := by
  ext z
  constructor
  · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, hz⟩
    refine ⟨r, hr, g.symm y, ⟨rotation g.symm y, ?_, rfl⟩, ?_⟩
    · simpa [rotation] using hy
    · have := congrArg g.symm hz
      simpa using this
  · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨rotation g y, hy, rfl⟩, by simp⟩
lemma rotation_preserving (g : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) :
    MeasurePreserving (rotation g) (volume : Measure rawAmbient).toSphere
      (volume : Measure rawAmbient).toSphere := by
  refine ⟨(rotation_continuous g).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (rotation_continuous g).measurable hs,
    Measure.toSphere_apply' _ ((rotation_continuous g).measurable hs),
    Measure.toSphere_apply' _ hs, ← rotation_cone_preimage]
  rw [g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding]

end DedekindZetaZeroFree.ComplexFractionalInverse.RawSphereProjection

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.StereographicProjection.ConeVolume
section









namespace DedekindZetaZeroFree.ComplexLocal.StereographicTransport.RawCone
open MeasureTheory Set
open scoped Pointwise ENNReal
open ComplexFractionalInverse.RawSphereProjection
open KPCplxCharacterHaar

noncomputable def denominator (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2

private theorem denominator_pos (z : ℂ) : 0 < denominator z := by
  unfold denominator
  positivity

noncomputable def sigmaVector (z : ℂ) : rawAmbient :=
  WithLp.toLp 2 ![2 * z.re / denominator z, -2 * z.im / denominator z,
    (1 - ‖z‖ ^ 2) / denominator z]

theorem sigmaVector_norm (z : ℂ) : ‖sigmaVector z‖ = 1 := by
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Complex.normSq_apply, ← sq] using (Complex.normSq_eq_norm_sq z)
  have hD := (denominator_pos z).ne'
  have hs : ‖sigmaVector z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sigmaVector, Fin.sum_univ_three, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change (2 * z.re / denominator z)^2 + (-2 * z.im / denominator z)^2 +
      ((1 - ‖z‖^2) / denominator z)^2 = 1
    dsimp [denominator] at *
    field_simp
    nlinarith
  nlinarith [norm_nonneg (sigmaVector z)]

noncomputable def sigma (z : ℂ) : rawSphere :=
  ⟨sigmaVector z, mem_sphere_zero_iff_norm.mpr (sigmaVector_norm z)⟩

noncomputable def planeProbability : Measure ℂ :=
  euclideanArea.withDensity
    (fun z => ENNReal.ofReal (denominator z ^ (-2 : ℝ) / Real.pi))

theorem sigma_continuous : Continuous sigma := by
  apply Continuous.subtype_mk
  unfold sigmaVector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  all_goals dsimp [denominator]
  all_goals fun_prop (disch := intro z; positivity)

noncomputable def invChart (y : rawSphere) : ℂ :=
  ⟨(y : rawAmbient) 0 / (1 + (y : rawAmbient) 2),
    -(y : rawAmbient) 1 / (1 + (y : rawAmbient) 2)⟩
theorem sigma_height (z : ℂ) : (1 + (sigma z : rawAmbient) 2) = 2 / denominator z := by
  change 1 + (1 - ‖z‖ ^ 2) / denominator z = _
  unfold denominator
  have : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  field_simp
  <;> ring
theorem invChart_left (z : ℂ) : Complex.mk
    ((sigma z : rawAmbient) 0 / (1 + (sigma z : rawAmbient) 2))
    (-(sigma z : rawAmbient) 1 / (1 + (sigma z : rawAmbient) 2)) = z := by
  rw [sigma_height]
  apply Complex.ext
  · change (2 * z.re / denominator z) / (2 / denominator z) = z.re
    have : denominator z ≠ 0 := by unfold denominator; positivity
    field_simp
  · change -(-2 * z.im / denominator z) / (2 / denominator z) = z.im
    have : denominator z ≠ 0 := by unfold denominator; positivity
    field_simp

theorem invChart_norm (y : rawSphere) (hy : (y : rawAmbient) 2 ≠ -1) :
    ‖invChart y‖ ^ 2 = (1 - (y : rawAmbient) 2) / (1 + (y : rawAmbient) 2) := by
  have hN : (y : rawAmbient) 0 ^ 2 + (y : rawAmbient) 1 ^ 2 +
      (y : rawAmbient) 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp y.property
    have h2 := EuclideanSpace.real_norm_sq_eq (y : rawAmbient)
    rw [h] at h2
    simpa [Fin.sum_univ_three] using h2.symm
  have hn := Complex.normSq_eq_norm_sq (invChart y)
  simp only [Complex.normSq_apply] at hn
  have hD : 1 + (y : rawAmbient) 2 ≠ 0 := by intro h; apply hy; linarith
  rw [← hn]
  dsimp [invChart]
  field_simp
  nlinarith
theorem invChart_denominator (y : rawSphere) (hy : (y : rawAmbient) 2 ≠ -1) :
    denominator (invChart y) = 2 / (1 + (y : rawAmbient) 2) := by
  unfold denominator
  rw [invChart_norm y hy]
  have hD : 1 + (y : rawAmbient) 2 ≠ 0 := by intro h; apply hy; linarith
  field_simp
  ring
theorem invChart_right (y : rawSphere) (hy : (y : rawAmbient) 2 ≠ -1) : sigma (invChart y) = y := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  all_goals change sigmaVector (invChart y) _ = _
  all_goals simp only [sigmaVector, PiLp.toLp_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · rw [invChart_denominator y hy]
    change 2 * ((y : rawAmbient) 0 / (1 + (y : rawAmbient) 2)) /
      (2 / (1 + (y : rawAmbient) 2)) = _
    have hD : 1 + (y : rawAmbient) 2 ≠ 0 := by intro h; apply hy; linarith
    field_simp
    rfl
  · rw [invChart_denominator y hy]
    change -2 * (-(y : rawAmbient) 1 / (1 + (y : rawAmbient) 2)) /
      (2 / (1 + (y : rawAmbient) 2)) = _
    have hD : 1 + (y : rawAmbient) 2 ≠ 0 := by intro h; apply hy; linarith
    field_simp
    rfl
  · change (1 - ‖invChart y‖ ^ 2) / denominator (invChart y) = (y : rawAmbient) 2
    rw [invChart_denominator y hy, invChart_norm y hy]
    have hD : 1 + (y : rawAmbient) 2 ≠ 0 := by intro h; apply hy; linarith
    field_simp
    ring

theorem sigma_injective : Function.Injective sigma := by
  intro z w h
  have he := congrArg invChart h
  simpa only [invChart, invChart_left] using he

noncomputable def cone (q : ℝ × ℂ) : rawAmbient := q.1 • sigmaVector q.2

theorem cone_injective : Set.InjOn cone (Ioo 0 1 ×ˢ (univ : Set ℂ)) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩ ⟨r,w⟩ ⟨hr,hw⟩ he
  change t • sigmaVector z = r • sigmaVector w at he
  have heNorm := congrArg norm he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos hr.1,
    sigmaVector_norm, mul_one] at heNorm
  have he' : sigmaVector z = sigmaVector w := by
    rw [heNorm] at he
    have hh := congrArg (fun v : rawAmbient => r⁻¹ • v) he
    simpa only [smul_smul, inv_mul_cancel₀ (show r ≠ 0 from hr.1.ne'), one_smul] using hh
  exact Prod.ext heNorm (sigma_injective (Subtype.ext he'))

theorem south_ray_null : (volume : Measure rawAmbient)
    {v : rawAmbient | v 0 = 0 ∧ v 1 = 0 ∧ v 2 ≤ 0} = 0 := by
  let l : rawAmbient →ₗ[ℝ] ℝ :=
    (LinearMap.proj (0 : Fin 3)).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have hker : l.ker ≠ ⊤ := by
    intro h
    have hv : WithLp.toLp 2 ![(1 : ℝ), 0, 0] ∈ l.ker := by rw [h]; trivial
    change (1 : ℝ) = 0 at hv
    norm_num at hv
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume l.ker hker)
  intro x hx
  exact hx.1

namespace CV

noncomputable def D (v : rawAmbient) : ℝ := 1 + v 1 ^ 2 + v 2 ^ 2
noncomputable def coneR (v : rawAmbient) : rawAmbient :=
  WithLp.toLp 2 ![2 * v 0 * v 1 / D v, -2 * v 0 * v 2 / D v,
    v 0 * (1-v 1 ^ 2-v 2 ^ 2) / D v]
lemma D_pos (v : rawAmbient) : 0 < D v := by dsimp [D]; positivity

noncomputable def jac (v : rawAmbient) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2*v 1 / D v, 2*v 0 / D v - 4*v 0*v 1^2/(D v)^2, -4*v 0*v 1*v 2/(D v)^2;
    -2*v 2 / D v, 4*v 0*v 1*v 2/(D v)^2, -2*v 0 / D v + 4*v 0*v 2^2/(D v)^2;
    (1-v 1^2-v 2^2)/D v, -4*v 0*v 1/(D v)^2, -4*v 0*v 2/(D v)^2]

lemma jac_det (v : rawAmbient) : (jac v).det = -4*v 0^2/(D v)^2 := by
  rw [Matrix.det_fin_three]
  simp [jac, D, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
  have hd := (D_pos v).ne'
  dsimp [D] at hd
  field_simp
  ring

lemma cone_deriv (v : rawAmbient) :
    HasFDerivAt coneR ((jac v).toEuclideanLin.toContinuousLinearMap) v := by
  rw [← hasFDerivWithinAt_univ]
  apply (hasFDerivWithinAt_piLp 2).mpr
  intro i
  have h0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (0 : Fin 3)
  have h1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (1 : Fin 3)
  have h2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (2 : Fin 3)
  have hD := ((hasFDerivAt_const (1 : ℝ) v).add (h1.pow 2)).add (h2.pow 2)
  have hI := (hasFDerivAt_inv (D_pos v).ne').comp v hD
  fin_cases i
  · have h := (((h0.const_mul 2).mul h1).mul hI)
    rw [hasFDerivWithinAt_univ]
    simp only [coneR, PiLp.toLp_apply, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
    simp_rw [div_eq_mul_inv]
    apply h.congr_fderiv
    ext w
    simp [jac, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.proj_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail, D]
    ring
  · have h := (((h0.const_mul (-2)).mul h2).mul hI)
    rw [hasFDerivWithinAt_univ]
    simp only [coneR, PiLp.toLp_apply, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
    simp_rw [div_eq_mul_inv]
    apply h.congr_fderiv
    ext w
    simp [jac, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.proj_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail, D]
    ring
  · have h := ((h0.mul (((hasFDerivAt_const (1 : ℝ) v).sub (h1.pow 2)).sub (h2.pow 2))).mul hI)
    rw [hasFDerivWithinAt_univ]
    simp only [coneR, PiLp.toLp_apply, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
    simp_rw [div_eq_mul_inv]
    apply h.congr_fderiv
    ext w
    simp [jac, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.proj_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail, D]
    field_simp
    ring
lemma abs_det (v : rawAmbient) : |((jac v).toEuclideanLin.toContinuousLinearMap).det| =
    4 * v 0 ^ 2 / D v ^ 2 := by
  change |LinearMap.det ((jac v).toEuclideanLin)| = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, jac_det]
  rw [show -4 * v 0 ^ 2 / D v ^ 2 = -(4 * v 0 ^ 2 / D v ^ 2) by ring,
    abs_neg, abs_of_nonneg (by positivity)]

noncomputable def coords : rawAmbient ≃ᵐ ℝ × ℂ :=
  split.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans Complex.measurableEquivPi.symm))
lemma coords_mp : MeasurePreserving coords volume (volume.prod euclideanArea) := by
  exact split_preserving.trans ((MeasurePreserving.id volume).prod
    ((PiLp.volume_preserving_ofLp (Fin 2)).trans Complex.volume_preserving_equiv_pi.symm))
lemma coords_symm (q : ℝ × ℂ) : coords.symm q = WithLp.toLp 2 ![q.1, q.2.re, q.2.im] := by
  rw [coords, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply, split_symm_apply]
  ext i
  fin_cases i <;> rfl
lemma coords_D (q : ℝ × ℂ) : D (coords.symm q) = denominator q.2 := by
  rw [coords_symm]
  dsimp [D, denominator]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring
lemma coords_cone (q : ℝ × ℂ) : coneR (coords.symm q) = cone q := by
  rw [coords_symm]
  ext i
  have hn := Complex.normSq_eq_norm_sq q.2
  simp only [Complex.normSq_apply] at hn
  fin_cases i <;> dsimp [coneR, cone, sigmaVector, D, denominator]
  all_goals rw [← hn]; field_simp; ring
lemma cone_image_ae (s : Set rawSphere) :
    cone '' (Ioo (0 : ℝ) 1 ×ˢ (sigma ⁻¹' s)) =ᵐ[volume]
      Ioo (0 : ℝ) 1 • (Subtype.val '' s) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp south_ray_null] with v hv
  constructor
  · rintro ⟨⟨t,z⟩, ⟨ht,hz⟩, rfl⟩
    exact ⟨t, ht, sigmaVector z, ⟨sigma z, hz, rfl⟩, rfl⟩
  · rintro ⟨t, ht, w, ⟨y, hy, rfl⟩, rfl⟩
    have hys : (y : rawAmbient) 2 ≠ -1 := by
      intro he
      apply hv
      have hn := EuclideanSpace.real_norm_sq_eq (y : rawAmbient)
      have hn1 := mem_sphere_zero_iff_norm.mp y.property
      rw [hn1] at hn
      simp [Fin.sum_univ_three, he] at hn
      have h0 : (y : rawAmbient) 0 = 0 := by nlinarith [sq_nonneg ((y : rawAmbient) 1)]
      have h1 : (y : rawAmbient) 1 = 0 := by nlinarith [sq_nonneg ((y : rawAmbient) 0)]
      change t * (y : rawAmbient) 0 = 0 ∧ t * (y : rawAmbient) 1 = 0 ∧
        t * (y : rawAmbient) 2 ≤ 0
      simp [h0, h1, he, ht.1.le]
    refine ⟨(t, invChart y), ⟨ht, ?_⟩, ?_⟩
    · simpa only [mem_preimage, invChart_right y hys] using hy
    · change t • (sigma (invChart y) : rawAmbient) = _
      rw [invChart_right y hys]

lemma coneR_image_ae (s : Set rawSphere) :
    coneR '' (coords ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (sigma ⁻¹' s))) =ᵐ[volume]
      Ioo (0 : ℝ) 1 • (Subtype.val '' s) := by
  have he : coneR '' (coords ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (sigma ⁻¹' s))) =
      cone '' (Ioo (0 : ℝ) 1 ×ˢ (sigma ⁻¹' s)) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨coords x, hx, ?_⟩
      rw [← coords_cone, coords.symm_apply_apply]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨coords.symm q, by simpa, coords_cone q⟩
  rw [he]
  exact cone_image_ae s

lemma radial_integral : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ 2)) =
    ENNReal.ofReal (1 / 3 : ℝ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Continuous.integrableOn_Icc (f := fun t : ℝ => t ^ 2) (by fun_prop)).mono_set Ioo_subset_Icc_self)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  · exact Filter.Eventually.of_forall (fun t => sq_nonneg t)

lemma jac_integral (s : Set rawSphere) (hs : MeasurableSet s) :
    (∫⁻ v in coords ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (sigma ⁻¹' s)),
      ENNReal.ofReal (4 * v 0 ^ 2 / D v ^ 2)) =
    ENNReal.ofReal (4 / 3 : ℝ) *
      ∫⁻ z in sigma ⁻¹' s, ENNReal.ofReal (denominator z ^ (-2 : ℝ)) ∂euclideanArea := by
  letI : SFinite euclideanArea := by change SFinite (volume : Measure ℂ); infer_instance
  have hsm := sigma_continuous.measurable hs
  have hm : Measurable (fun q : ℝ × ℂ => ENNReal.ofReal (4 * q.1 ^ 2 / denominator q.2 ^ 2)) := by
    dsimp [denominator]; fun_prop
  have hp := coords_mp.setLIntegral_comp_preimage (s := Ioo (0 : ℝ) 1 ×ˢ (sigma ⁻¹' s))
    (measurableSet_Ioo.prod hsm) hm
  have he : (fun v : rawAmbient => ENNReal.ofReal (4 * v 0 ^ 2 / D v ^ 2)) =
      (fun v => ENNReal.ofReal (4 * (coords v).1 ^ 2 / denominator (coords v).2 ^ 2)) := by
    ext v
    have hd := coords_D (coords v)
    have ht := coords_symm (coords v)
    simp only [coords.symm_apply_apply] at hd ht
    have ht0 := congrArg (fun w : rawAmbient => w 0) ht
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero] at ht0
    rw [hd, ht0]
  rw [he, hp, setLIntegral_prod _ hm.aemeasurable.restrict]
  have hg : ∀ z : ℂ, denominator z ^ (-2 : ℝ) = (denominator z ^ 2)⁻¹ := by
    intro z
    rw [Real.rpow_neg (by dsimp [denominator]; positivity), Real.rpow_two]
  simp_rw [hg, div_eq_mul_inv,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hf : Measurable (fun z : ℂ => ENNReal.ofReal (denominator z ^ 2)⁻¹) := by
    dsimp [denominator]; fun_prop
  simp_rw [lintegral_const_mul _ hf]
  rw [lintegral_mul_const _ (by fun_prop)]
  rw [lintegral_const_mul _ (by fun_prop), radial_integral]
  congr 1 <;> norm_num

end CV

theorem cone_volume_stereographic (s : Set rawSphere) (hs : MeasurableSet s) :
    (volume : Measure rawAmbient) (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      ENNReal.ofReal (4 / 3 : ℝ) *
      ∫⁻ z in sigma ⁻¹' s, ENNReal.ofReal (denominator z ^ (-2 : ℝ)) ∂euclideanArea := by
  let S := CV.coords ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (sigma ⁻¹' s))
  have hm : MeasurableSet S := CV.coords.measurable
    (measurableSet_Ioo.prod (sigma_continuous.measurable hs))
  have hi : InjOn CV.coneR S := by
    intro x hx y hy he
    apply CV.coords.injective
    apply cone_injective
      (show CV.coords x ∈ Ioo 0 1 ×ˢ (univ : Set ℂ) from ⟨hx.1, mem_univ _⟩)
      (show CV.coords y ∈ Ioo 0 1 ×ˢ (univ : Set ℂ) from ⟨hy.1, mem_univ _⟩)
    simpa only [← CV.coords_cone, CV.coords.symm_apply_apply] using he
  rw [← measure_congr (CV.coneR_image_ae s), ← lintegral_abs_det_fderiv_eq_addHaar_image
    volume hm (fun x hx => (CV.cone_deriv x).hasFDerivWithinAt) hi]
  simp_rw [CV.abs_det]
  exact CV.jac_integral s hs

end DedekindZetaZeroFree.ComplexLocal.StereographicTransport.RawCone

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Sphere.HeightDistribution
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.RawSphereProjection
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem open_north_cap_of_closed
    (μ : Measure rawSphere)
    (hcap : ∀ t : ℝ, 0 < t → t ≤ 1 →
      μ {y : rawSphere | t ≤ (y : rawAmbient) 0} = ENNReal.ofReal (2 * Real.pi * (1 - t)))
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    μ {y : rawSphere | t < (y : rawAmbient) 0} = ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  let r : ℕ → ℝ := fun n => t + (1 - t) / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by
    have : 0 < (1 - t) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
    dsimp [r]
    linarith
  have hrle (n : ℕ) : r n ≤ 1 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have : (1 - t) / ((n : ℝ) + 1) ≤ 1 - t := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      nlinarith
    dsimp [r]
    linarith
  have hrmono : Antitone r := by
    intro n m hnm
    dsimp [r]
    apply add_le_add_right
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hrt : Tendsto r atTop (𝓝 t) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - t)
    simpa [r, div_eq_mul_inv] using tendsto_const_nhds.add h
  have hsets : (⋃ n, {y : rawSphere | r n ≤ (y : rawAmbient) 0}) =
      {y : rawSphere | t < (y : rawAmbient) 0} := by
    ext y
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hrt' : t < r n := by
        dsimp [r]
        exact lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
      exact hrt'.trans_le hn
    · intro hy
      have he := hrt.eventually (gt_mem_nhds hy)
      obtain ⟨n, hn⟩ := he.exists
      exact ⟨n, hn.le⟩
  have hmono : Monotone (fun n => {y : rawSphere | r n ≤ (y : rawAmbient) 0}) := by
    intro n m hnm y hy
    exact (hrmono hnm).trans hy
  have hmeasure := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hsets] at hmeasure
  have hvalue : Tendsto (fun n => μ {y : rawSphere | r n ≤ (y : rawAmbient) 0}) atTop
      (𝓝 (ENNReal.ofReal (2 * Real.pi * (1 - t)))) := by
    simp_rw [hcap _ (hrpos _) (hrle _)]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hrt))
  exact tendsto_nhds_unique hmeasure hvalue

theorem raw_lower_caps_of_positive_north
    (μ : Measure rawSphere) [IsFiniteMeasure μ]
    (hmass : μ univ = ENNReal.ofReal (4 * Real.pi))
    (hsym : ∀ t : ℝ, μ {y : rawSphere | (y : rawAmbient) 0 ≤ t} =
      μ {y : rawSphere | -t ≤ (y : rawAmbient) 0})
    (hcap : ∀ t : ℝ, 0 < t → t ≤ 1 →
      μ {y : rawSphere | t ≤ (y : rawAmbient) 0} = ENNReal.ofReal (2 * Real.pi * (1 - t))) :
    ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      μ {y : rawSphere | (y : rawAmbient) 0 ≤ t} = ENNReal.ofReal (2 * Real.pi * (t + 1)) := by
  intro t ht ht1
  by_cases ht0 : t < 0
  · rw [hsym t, hcap (-t) (by linarith) (by linarith)]
    congr 1
    ring
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    by_cases htend : t = 1
    · subst t
      have hset : {y : rawSphere | (y : rawAmbient) 0 ≤ (1 : ℝ)} = univ := by
        ext y
        simp only [mem_setOf_eq, mem_univ, iff_true]
        have h : ‖(y : rawAmbient) 0‖ ≤ 1 := by
          calc
            _ ≤ ‖(y : rawAmbient)‖ := PiLp.norm_apply_le _ _
            _ = 1 := mem_sphere_zero_iff_norm.mp y.property
        exact (abs_le.mp (by simpa [Real.norm_eq_abs] using h)).2
      rw [hset, hmass]
      congr 1
      ring
    · have htlt : t < 1 := lt_of_le_of_ne ht1 htend
      have hc : {y : rawSphere | (y : rawAmbient) 0 ≤ t} =
          {y : rawSphere | t < (y : rawAmbient) 0}ᶜ := by
        ext y
        simp only [mem_setOf_eq, mem_compl_iff, not_lt]
      rw [hc, measure_compl (by measurability) (measure_ne_top _ _), hmass,
        open_north_cap_of_closed μ hcap t ht0' htlt,
        ← ENNReal.ofReal_sub (4 * Real.pi) (by positivity : 0 ≤ 2 * Real.pi * (1 - t))]
      congr 1
      ring

theorem raw_cap_distribution (t : ℝ) (ht : -1 ≤ t) (ht1 : t ≤ 1) :
    (volume : Measure rawAmbient).toSphere {y : rawSphere | (y : rawAmbient) 0 ≤ t} =
      ENNReal.ofReal (2 * Real.pi * (t + 1)) := by
  apply raw_lower_caps_of_positive_north
    (volume : Measure rawAmbient).toSphere raw_mass ?_ ?_ t ht ht1
  · intro s
    let g : rawAmbient ≃ₗᵢ[ℝ] rawAmbient := LinearIsometryEquiv.neg ℝ
    have hm : MeasurableSet {y : rawSphere | (y : rawAmbient) 0 ≤ s} := by measurability
    have h := (rotation_preserving g).measure_preimage hm.nullMeasurableSet
    have hpre : rotation g ⁻¹' {y : rawSphere | (y : rawAmbient) 0 ≤ s} =
        {y : rawSphere | -s ≤ (y : rawAmbient) 0} := by
      ext y
      simp only [mem_preimage, mem_setOf_eq]
      change -(y : rawAmbient) 0 ≤ s ↔ -s ≤ (y : rawAmbient) 0
      constructor <;> intro hy <;> linarith
    rw [hpre] at h
    exact h.symm
  · intro s hs hs1
    rw [Measure.toSphere_apply' _ (by measurability), north_cone_volume hs hs1]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num
    ring

theorem projection_of_raw_caps
    (hmass : (volume : Measure rawAmbient).toSphere univ = ENNReal.ofReal (4 * Real.pi))
    (hcap : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      (volume : Measure rawAmbient).toSphere {y : rawSphere | (y : rawAmbient) 0 ≤ t} =
        ENNReal.ofReal (2 * Real.pi * (t + 1))) :
    Measure.map (fun y : rawSphere => (1 - (y : rawAmbient) 0) / 2) rawSphereArea =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  letI := rawSphereArea_isProbabilityMeasure
  have hp : Measurable (fun y : rawSphere => (1 - (y : rawAmbient) 0) / 2) := by fun_prop
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply hp measurableSet_Ici,
    Measure.restrict_apply measurableSet_Ici]
  by_cases ha : a ≤ 0
  · have hpre : (fun y : rawSphere => (1 - (y : rawAmbient) 0) / 2) ⁻¹' Ici a = univ := by
      ext y
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      have := (coordinate_bound y 0).2
      linarith
    have hinter : Ici a ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext z
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨ha.trans h.1, h⟩
    rw [hpre, hinter]
    simp
  · by_cases ha1 : 1 < a
    · have hpre : (fun y : rawSphere => (1 - (y : rawAmbient) 0) / 2) ⁻¹' Ici a = ∅ := by
        ext y
        simp only [mem_preimage, mem_Ici, mem_empty_iff_false, iff_false]
        have := (coordinate_bound y 0).1
        linarith
      have hinter : Ici a ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨hz, -, hz1⟩
        linarith
      simp [hpre, hinter]
    · have ha0 : 0 ≤ a := le_of_lt (lt_of_not_ge ha)
      have ha1' : a ≤ 1 := le_of_not_gt ha1
      have hpre : (fun y : rawSphere => (1 - (y : rawAmbient) 0) / 2) ⁻¹' Ici a =
          {y : rawSphere | (y : rawAmbient) 0 ≤ 1 - 2 * a} := by
        ext y
        simp only [mem_preimage, mem_Ici, mem_setOf_eq]
        constructor <;> intro h <;> linarith
      have hinter : Ici a ∩ Icc (0 : ℝ) 1 = Icc a 1 := by
        ext z
        simp only [mem_inter_iff, mem_Ici, mem_Icc]
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, ha0.trans h.1, h.2⟩
      rw [hpre, hinter, rawSphereArea, Measure.smul_apply, smul_eq_mul, hmass,
        hcap (1 - 2 * a) (by linarith) (by linarith), Real.volume_Icc]
      rw [show 2 * Real.pi * (1 - 2 * a + 1) = (4 * Real.pi) * (1 - a) by ring]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

theorem normalized_coordinate_projection :
    Measure.map (fun y : rawSphere => (1 - (y : rawAmbient) 0) / 2) rawSphereArea =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) :=
  projection_of_raw_caps raw_mass raw_cap_distribution

end DedekindZetaZeroFree.ComplexFractionalInverse.RawSphereProjection

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.SphereCoordinateProjection
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.KernelMass
open MeasureTheory Set
open scoped ENNReal Pointwise

theorem normalized_area_coordinate_projection :
    Measure.map
      (fun y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
        (1 - (y : EuclideanSpace ℝ (Fin 3)) 0) / 2)
      (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      (volume : Measure ℝ).restrict (Icc 0 1) := by
  exact RawSphereProjection.normalized_coordinate_projection

end DedekindZetaZeroFree.ComplexFractionalInverse.KernelMass

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Quotients.PartialFundamentalDomainPushforward
section






noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open MeasureTheory

namespace DedekindZetaZeroFree.KPActualComponentHaarSources.ProductDisintegration

private theorem partial_domain_pushforward_compare
    {Γ Y Z : Type*} [Group Γ] [MulAction Γ Y]
    [MeasurableSpace Y] [MeasurableSpace Z] [Countable Γ]
    [MeasurableConstSMul Γ Y] (μ : Measure Y) [SMulInvariantMeasure Γ Y μ]
    (S D E : Set Y) (hS : MeasurableSet S)
    (hSinv : ∀ γ : Γ, (fun y => γ • y) ⁻¹' S = S)
    (hD : IsFundamentalDomain Γ D (μ.restrict S))
    (hE : IsFundamentalDomain Γ E (μ.restrict S))
    (q : Y → Z) (hq : Measurable q)
    (hqi : ∀ (γ : Γ) y, q (γ • y) = q y) :
    Measure.map q ((μ.restrict S).restrict D) =
      Measure.map q ((μ.restrict S).restrict E) := by
  letI : SMulInvariantMeasure Γ Y (μ.restrict S) := ⟨by
    intro γ T hT
    rw [Measure.restrict_apply (hT.preimage (measurable_const_smul γ)),
      Measure.restrict_apply hT]
    have ht : ((fun y => γ • y) ⁻¹' T) ∩ S =
        (fun y => γ • y) ⁻¹' (T ∩ S) := by
      rw [Set.preimage_inter, hSinv]
    rw [ht, SMulInvariantMeasure.measure_preimage_smul γ (hT.inter hS)]⟩
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply hq hT, Measure.map_apply hq hT,
    Measure.restrict_apply (hT.preimage hq), Measure.restrict_apply (hT.preimage hq)]
  exact hD.measure_set_eq hE (hT.preimage hq) (fun γ => by
    ext y
    simp only [Set.mem_preimage, hqi])

theorem quotient_restrict_of_partial_domain
    {Γ Y Z : Type*} [Group Γ] [MulAction Γ Y]
    [MeasurableSpace Y] [MeasurableSpace Z] [Countable Γ]
    [MeasurableConstSMul Γ Y]
    (μ : Measure Y) [SMulInvariantMeasure Γ Y μ]
    (E : Set Y) (hEm : MeasurableSet E) (hE : IsFundamentalDomain Γ E μ)
    (q : Y → Z) (hq : Measurable q) (hqi : ∀ (γ : Γ) y, q (γ • y) = q y)
    (T : Set Z) (hT : MeasurableSet T)
    (D : Set Y) (hDm : MeasurableSet D) (hDsub : D ⊆ q ⁻¹' T)
    (hD : IsFundamentalDomain Γ D (μ.restrict (q ⁻¹' T))) :
    (Measure.map q (μ.restrict E)).restrict T = Measure.map q (μ.restrict D) := by
  have hS : MeasurableSet (q ⁻¹' T) := hT.preimage hq
  have hSinv : ∀ γ : Γ, (fun y => γ • y) ⁻¹' (q ⁻¹' T) = q ⁻¹' T := by
    intro γ
    ext y
    simp only [Set.mem_preimage]
    rw [hqi γ y]
  have hE' : IsFundamentalDomain Γ E (μ.restrict (q ⁻¹' T)) :=
    hE.mono Measure.absolutelyContinuous_restrict
  have hcmp := partial_domain_pushforward_compare μ (q ⁻¹' T) D E hS hSinv hD hE' q hq hqi
  rw [Measure.restrict_restrict_of_subset hDsub] at hcmp
  rw [Measure.restrict_restrict hEm] at hcmp
  have hmap : (Measure.map q (μ.restrict E)).restrict T =
      Measure.map q (μ.restrict (E ∩ q ⁻¹' T)) := by
    apply Measure.ext
    intro A hA
    rw [Measure.restrict_apply hA, Measure.map_apply hq (hA.inter hT),
      Measure.restrict_apply ((hA.inter hT).preimage hq), Set.preimage_inter,
      Measure.map_apply hq hA, Measure.restrict_apply (hA.preimage hq)]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [hmap]
  exact hcmp.symm

end DedekindZetaZeroFree.KPActualComponentHaarSources.ProductDisintegration

end

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.IntegratedNormMassTransfer
section






namespace DedekindZetaZeroFree.ProbeJointNormMassTransfer
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

theorem norm_mass_transfer {T I O : Type*} [MeasurableSpace T]
    (μ : Measure T) (D : Set T) (f : I → T → ℂ) (g : O → T → ℂ)
    (hf : ∀ i, IntegrableOn (f i) D μ)
    (hg : ∀ o, Integrable (g o) μ)
    (hs : Summable (fun o => ∫ t, ‖g o t‖ ∂μ))
    (he : (∑' i, ∫⁻ t in D, ENNReal.ofReal ‖f i t‖ ∂μ) =
      ∑' o, ∫⁻ t, ENNReal.ofReal ‖g o t‖ ∂μ) :
    Summable (fun i => ∫ t in D, ‖f i t‖ ∂μ) ∧
      (∑' i, ∫ t in D, ‖f i t‖ ∂μ) = ∑' o, ∫ t, ‖g o t‖ ∂μ := by

  have hg_int : ∀ o, ∫⁻ t, ENNReal.ofReal ‖g o t‖ ∂μ
      = ENNReal.ofReal (∫ t, ‖g o t‖ ∂μ) := by
    intro o
    simpa only [ofReal_norm] using (ofReal_integral_norm_eq_lintegral_enorm (hg o)).symm
  have hb_nonneg : ∀ o, 0 ≤ ∫ t, ‖g o t‖ ∂μ :=
    fun o => integral_nonneg fun t => norm_nonneg _
  have hgsum : (∑' o, ∫⁻ t, ENNReal.ofReal ‖g o t‖ ∂μ)
      = ENNReal.ofReal (∑' o, ∫ t, ‖g o t‖ ∂μ) := by
    simp_rw [hg_int]
    exact (ENNReal.ofReal_tsum_of_nonneg hb_nonneg hs).symm
  have hf_int : ∀ i, ∫⁻ t in D, ENNReal.ofReal ‖f i t‖ ∂μ
      = ENNReal.ofReal (∫ t in D, ‖f i t‖ ∂μ) := by
    intro i
    simpa only [ofReal_norm] using (ofReal_integral_norm_eq_lintegral_enorm (hf i)).symm
  have ha_nonneg : ∀ i, 0 ≤ ∫ t in D, ‖f i t‖ ∂μ :=
    fun i => integral_nonneg fun t => norm_nonneg _

  have hA : (∑' i, ENNReal.ofReal (∫ t in D, ‖f i t‖ ∂μ))
      = ENNReal.ofReal (∑' o, ∫ t, ‖g o t‖ ∂μ) := by
    have h1 : (∑' i, ∫⁻ t in D, ENNReal.ofReal ‖f i t‖ ∂μ)
        = ∑' i, ENNReal.ofReal (∫ t in D, ‖f i t‖ ∂μ) := by
      simp_rw [hf_int]
    rw [← h1, he, hgsum]

  have hA_ne : (∑' i, ENNReal.ofReal (∫ t in D, ‖f i t‖ ∂μ)) ≠ ∞ := by
    rw [hA]; exact ENNReal.ofReal_ne_top

  let v : I → ℝ≥0 := fun i => (∫ t in D, ‖f i t‖ ∂μ).toNNReal
  have hv : Summable v := by
    refine ENNReal.tsum_coe_ne_top_iff_summable.1 ?_
    rw [show (∑' i, (v i : ℝ≥0∞)) = ∑' i, ENNReal.ofReal (∫ t in D, ‖f i t‖ ∂μ) from rfl]
    exact hA_ne
  have ha : Summable (fun i => ∫ t in D, ‖f i t‖ ∂μ) :=
    (NNReal.summable_coe.2 hv).congr (fun i => Real.coe_toNNReal _ (ha_nonneg i))

  have hfin : ENNReal.ofReal (∑' i, ∫ t in D, ‖f i t‖ ∂μ)
      = ENNReal.ofReal (∑' o, ∫ t, ‖g o t‖ ∂μ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha, hA]
  exact ⟨ha, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha_nonneg)
    (tsum_nonneg hb_nonneg)).1 hfin⟩

end
end DedekindZetaZeroFree.ProbeJointNormMassTransfer

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.MeasurableParameterDerivatives
section








namespace DedekindZetaZeroFree.SourceSheet.Differentiation.ParameterDerivatives
noncomputable section
open MeasureTheory Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X]

lemma measurable_derivative (f : X → ℝ → ℂ)
    (hf : Measurable f.uncurry) (hd : ∀ x t, DifferentiableAt ℝ (f x) t) :
    Measurable (fun p : X × ℝ => deriv (f p.1) p.2) := by
  let q : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hq : Tendsto q atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ?_⟩
    intro n
    simp [q, Nat.cast_add, Nat.cast_one]
    positivity
  apply measurable_of_tendsto_metrizable
    (f := fun n (p : X × ℝ) => (q n)⁻¹ • (f p.1 (p.2 + q n) - f p.1 p.2))
  · intro n
    exact ((hf.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf).const_smul ((q n)⁻¹ : ℝ)
  · apply tendsto_pi_nhds.mpr
    intro p
    exact ((hd p.1 p.2).hasDerivAt.tendsto_slope_zero).comp hq

lemma iterated_two_measurable_of_measurable
    (f : X → ℝ → ℂ) (hm : Measurable f.uncurry)
    (hs : ∀ x, ContDiff ℝ 2 (f x)) (j : ℕ) (hj : j ≤ 2) :
    Measurable (fun p : X × ℝ => iteratedDeriv j (f p.1) p.2) := by
  have h1 : Measurable (fun p : X × ℝ => deriv (f p.1) p.2) :=
    measurable_derivative f hm (fun x t => (hs x).differentiable (by norm_num) t)
  have h2 : Measurable (fun p : X × ℝ => deriv (deriv (f p.1)) p.2) := by
    apply measurable_derivative (fun x t => deriv (f x) t) h1
    intro x t
    simpa only [iteratedDeriv_one] using
      (hs x).differentiable_iteratedDeriv 1 (by norm_num) t
  interval_cases j
  · exact hm
  · simpa only [iteratedDeriv_one] using h1
  · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h2

end
end DedekindZetaZeroFree.SourceSheet.Differentiation.ParameterDerivatives

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Quotients.FiberInvariantSections
section






namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

open Topology Set MeasureTheory

theorem continuousOn_section_of_fiber_invariance
    {E X Z : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Z] {q : E → X} {S : Set E} {f : E → Z} {s : X → E}
    (hq : Continuous q) (hqo : IsOpenMap q) (hS : IsOpen S)
    (hs : ∀ x ∈ q '' S, s x ∈ S ∧ q (s x) = x)
    (hf : ContinuousOn f S)
    (hfi : ∀ a ∈ S, ∀ b ∈ S, q a = q b → f a = f b) :
    ContinuousOn (f ∘ s) (q '' S) := by
  let qr : S → q '' S := fun a => ⟨q a, mem_image_of_mem q a.property⟩
  have hqc : Continuous qr := (hq.comp continuous_subtype_val).subtype_mk _
  have hqro : IsOpenMap qr := (hqo.restrict hS).codRestrict _
  have hqrs : Function.Surjective qr := by
    rintro ⟨x, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  rw [continuousOn_iff_continuous_restrict]
  apply (hqro.isQuotientMap hqc hqrs).continuous_iff.mpr
  have he : ((q '' S).domRestrict (f ∘ s)) ∘ qr = S.domRestrict f := by
    funext a
    exact hfi _ (hs (q a) (mem_image_of_mem q a.property)).1 _ a.property
      (hs (q a) (mem_image_of_mem q a.property)).2
  rw [he]
  exact continuousOn_iff_continuous_restrict.mp hf

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

end
