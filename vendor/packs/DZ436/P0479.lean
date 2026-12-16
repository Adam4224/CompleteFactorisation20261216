-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0465
public import DZ436.P0456

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Embedding.FiniteOrderRepresentatives
section






noncomputable section

namespace DedekindZetaZeroFree.KPLocalCubeSobolevJets

open MeasureTheory KPContLocalNorm

namespace Regularization

open MeasureTheory KPContLocalNorm Filter Topology
open scoped Convolution

private theorem compact_lp_integrable {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n)))
    {K : Set (Space n)} (hK : IsCompact K) (hf : ∀ᵐ x ∂volume, x ∉ K → f x = 0) :
    Integrable (fun x => f x) volume := by
  have he : K.indicator (fun x => f x) =ᵐ[volume] (fun x => f x) := by
    filter_upwards [hf] with x hx
    by_cases h : x ∈ K <;> simp [h, hx]
  apply Integrable.congr _ he
  apply (integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mp
  exact ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK |>.indicator hK.measurableSet

private theorem convolution_eq_real {n : ℕ} (φ : Space n → ℝ) (h : Space n → ℂ) :
    ((fun y => (φ y : ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h) =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := by
  ext x
  simp only [convolution_def, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply, Complex.real_smul]

private theorem weak_derivative_convolution {n k : ℕ} (g : Interior.GlobalWeakSobolev n k)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (α : MultiIndex n k) :
    coordinateDerivative α
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) y)) =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => g.derivatives α y)) := by
  ext x
  have heq := Interior.global_weak_coordinateDerivative_convolution g (fun y => (φ y : ℂ))
    (Complex.ofRealCLM.contDiff.comp hφ)
    (hc.comp_left (g := Complex.ofReal) rfl) α x
  simpa only [convolution_eq_real] using heq

def regularizedJet {n k : ℕ} (g : Interior.GlobalWeakSobolev n k)
    (α : MultiIndex n k) (t : ℕ) : Lp ℂ 2 (volume : Measure (Space n)) :=
  ∫ y, (Interior.radiusBump n (1 / (t + 1 : ℕ)) (by positivity)).normed volume y •
    KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2 (g.derivatives α) y

theorem regularizedJet_tendsto {n k : ℕ} (g : Interior.GlobalWeakSobolev n k)
    (α : MultiIndex n k) :
    Tendsto (regularizedJet g α) atTop (𝓝 (g.derivatives α)) := by
  apply KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.averaged_translateL2_tendsto
  change Tendsto (fun t : ℕ => (1 : ℝ) / (t + 1 : ℕ)) atTop (𝓝 0)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem regularizedJet_ae {n k : ℕ} (g : Interior.GlobalWeakSobolev n k)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n k, ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0)
    (α : MultiIndex n k) (t : ℕ) :
    (fun x => regularizedJet g α t x) =ᵐ[volume]
      coordinateDerivative α (Interior.mollify (Interior.unitBump n |>.normed volume) 1
        (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) t) := by
  have hto : (Lp.memLp (g.derivatives α)).toLp (fun x => g.derivatives α x) =
      g.derivatives α := Lp.toLp_coeFn _ _
  have he := KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.averaged_translateL2_ae
    (fun x => g.derivatives α x) (Lp.memLp _) (compact_lp_integrable _ hK (hg α))
    (Interior.radiusBump n (1 / (t + 1 : ℕ)) (by positivity))
  rw [hto] at he
  have hm : Interior.mollify (Interior.unitBump n |>.normed volume) 1
      (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) t =
      (Interior.radiusBump n (1 / (t + 1 : ℕ)) (by positivity)).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) := by
    ext x
    exact Interior.mollify_eq_radiusBump_convolution _ (by positivity) _ x
  rw [hm, weak_derivative_convolution g _ (ContDiffBump.contDiff_normed _) (ContDiffBump.hasCompactSupport_normed _)]
  exact he

open MeasureTheory KPContLocalNorm Filter Topology
open scoped Convolution

private theorem smooth_list {n : ℕ} (l : List (Fin n)) {f : Space n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem derivativeList_sub {n : ℕ} (l : List (Fin n)) {f h : Space n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    coordinateDerivativeList l (f - h) = coordinateDerivativeList l f - coordinateDerivativeList l h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    ext x
    simp only [coordinateDerivativeList, ih]
    rw [fderiv_sub ((smooth_list l hf).differentiable (by simp) x)
      ((smooth_list l hh).differentiable (by simp) x)]
    rfl

def mollifiedValue {n k : ℕ} (g : Interior.GlobalWeakSobolev n k) (t : ℕ) : Space n → ℂ :=
  Interior.mollify ((Interior.unitBump n).normed volume) 1
    (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) t

theorem mollifiedValue_smooth {n k : ℕ} (g : Interior.GlobalWeakSobolev n k) (t : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedValue g t) := by
  have he : mollifiedValue g t =
      (Interior.radiusBump n (1 / (t + 1 : ℕ)) (by positivity)).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) := by
    ext x
    exact Interior.mollify_eq_radiusBump_convolution _ (by positivity) _ x
  rw [he]
  exact ContDiffBump.hasCompactSupport_normed _ |>.contDiff_convolution_left _
    (ContDiffBump.contDiff_normed _) ((Lp.memLp _).locallyIntegrable (by norm_num))

theorem mollifiedValue_support {n k : ℕ} (g : Interior.GlobalWeakSobolev n k)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n k, ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0) (t : ℕ) :
    tsupport (mollifiedValue g t) ⊆ Metric.cthickening 1 K := by
  let a := Interior.radiusBump n (1 / (t + 1 : ℕ)) (by positivity)
  let f := g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k)
  have he : K.indicator (fun x => f x) =ᵐ[volume] (fun x => f x) := by
    filter_upwards [hg (⟨fun _ => 0, by simp⟩ : MultiIndex n k)] with x hx
    by_cases h : x ∈ K <;> simp [h, hx, f]
  have hm : mollifiedValue g t = (a.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x => f x)) := by
    ext x
    exact Interior.mollify_eq_radiusBump_convolution _ (by positivity) _ x
  rw [hm, ← convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
    (Filter.Eventually.of_forall fun y => (rfl : a.normed volume y = a.normed volume y)) he]
  exact (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.convolution_tsupport_subset_thickening a hK
    (closure_minimal Set.support_indicator_subset hK.isClosed) le_rfl).trans
      (Metric.cthickening_mono (by dsimp [a, Interior.radiusBump]; exact div_le_self (by norm_num) (by norm_cast; omega)) K)

theorem mollifiedValue_jet_difference {n k : ℕ} (g : Interior.GlobalWeakSobolev n k)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n k, ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0)
    (α : MultiIndex n k) (t s : ℕ) :
    (∫ x, ‖coordinateDerivative α (mollifiedValue g t - mollifiedValue g s) x‖ ^ 2) =
      ‖regularizedJet g α t - regularizedJet g α s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, coordinateDerivative,
    derivativeList_sub _ (mollifiedValue_smooth g t) (mollifiedValue_smooth g s)]
  apply integral_congr_ae
  filter_upwards [regularizedJet_ae g hK hg α t, regularizedJet_ae g hK hg α s,
    Lp.coeFn_sub (regularizedJet g α t) (regularizedJet g α s)] with x ht hs hts
  rw [hts]
  simp only [Pi.sub_apply]
  rw [ht, hs]
  rfl

theorem mollifiedValue_jets_uniformCauchy {n : ℕ} (m : ℕ)
    (g : Interior.GlobalWeakSobolev n (m + n)) (hn : 0 < n)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n (m + n), ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0)
    (α : MultiIndex n m) :
    UniformCauchySeqOn (fun t => coordinateDerivative α (mollifiedValue g t)) atTop Set.univ := by
  obtain ⟨lower, upper, hbox, hcontain⟩ := Interior.exists_box_for_compact_thickening K hK
  obtain ⟨C, hC, hbound⟩ := full_mixed_integral_le_sobolev hn lower upper hbox m
  have hlim : Tendsto (fun p : ℕ × ℕ =>
      ∑ β : MultiIndex n (m + n), ‖regularizedJet g β p.1 - regularizedJet g β p.2‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hβ (β : MultiIndex n (m + n)) : Tendsto (fun p : ℕ × ℕ =>
        ‖regularizedJet g β p.1 - regularizedJet g β p.2‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
      have h' := ((regularizedJet_tendsto g β).comp tendsto_fst).sub
        ((regularizedJet_tendsto g β).comp tendsto_snd)
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using h'.norm.pow 2
    simpa using tendsto_finsetSum Finset.univ (fun β _ => hβ β)
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have he : (0 : ℝ) < (ε / C) ^ 2 := sq_pos_of_pos (div_pos hε hC)
  have ht := hlim.eventually (eventually_lt_nhds he)
  rw [prod_atTop_atTop_eq, Filter.eventually_atTop_prod_self'] at ht
  obtain ⟨N, hN⟩ := ht
  refine ⟨N, ?_⟩
  intro t ht s hs x _
  have hts := hN t ht s hs
  have hsm : HasCompactSupport (mollifiedValue g t - mollifiedValue g s) := by
    apply HasCompactSupport.sub
    · exact (hK.cthickening (r := (1 : ℝ))).of_isClosed_subset isClosed_closure (mollifiedValue_support g hK hg t)
    · exact (hK.cthickening (r := (1 : ℝ))).of_isClosed_subset isClosed_closure (mollifiedValue_support g hK hg s)
  have hsub : tsupport (mollifiedValue g t - mollifiedValue g s) ⊆
      {x | ∀ i, lower i < x i ∧ x i < upper i} :=
    (tsupport_sub ..).trans (Set.union_subset
      ((mollifiedValue_support g hK hg t).trans hcontain)
      ((mollifiedValue_support g hK hg s).trans hcontain))
  have hb := hbound (mollifiedValue g t - mollifiedValue g s)
    ((mollifiedValue_smooth g t).sub (mollifiedValue_smooth g s)) hsm hsub α
  have hpoint := norm_le_integral_full_mixed_derivative hn (coordinateDerivative α
    (mollifiedValue g t - mollifiedValue g s))
    (smooth_list α.directions ((mollifiedValue_smooth g t).sub (mollifiedValue_smooth g s)))
    (by
      have h : HasCompactSupport (coordinateDerivativeList α.directions
          (mollifiedValue g t - mollifiedValue g s)) := by
        induction α.directions with
        | nil => exact hsm
        | cons i l ih => exact ih.fderiv_apply ℝ _
      exact h) x
  simp_rw [mollifiedValue_jet_difference g hK hg] at hb
  have hsqrt : Real.sqrt (∑ β : MultiIndex n (m + n),
      ‖regularizedJet g β t - regularizedJet g β s‖ ^ 2) < ε / C := by
    exact (Real.sqrt_lt' (div_pos hε hC)).mpr hts
  have hmul : C * Real.sqrt (∑ β : MultiIndex n (m + n),
      ‖regularizedJet g β t - regularizedJet g β s‖ ^ 2) < ε := by
    calc
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hsqrt hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have htotal := hpoint.trans hb |>.trans_lt hmul
  simpa only [dist_eq_norm, coordinateDerivative,
    derivativeList_sub _ (mollifiedValue_smooth g t) (mollifiedValue_smooth g s), Pi.sub_apply] using htotal

theorem mollifiedValue_jets_uniformLimit {n : ℕ} (m : ℕ)
    (g : Interior.GlobalWeakSobolev n (m + n)) (hn : 0 < n)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n (m + n), ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0) :
    ∃ J : MultiIndex n m → Space n → ℂ,
      ∀ α, TendstoUniformly (fun t => coordinateDerivative α (mollifiedValue g t)) (J α) atTop ∧
        Continuous (J α) := by
  have hc (α : MultiIndex n m) (x : Space n) :
      CauchySeq (fun t => coordinateDerivative α (mollifiedValue g t) x) :=
    (mollifiedValue_jets_uniformCauchy m g hn hK hg α).cauchySeq (Set.mem_univ x)
  choose J hJ using fun α x => cauchySeq_tendsto_of_complete (hc α x)
  refine ⟨J, ?_⟩
  intro α
  have hu : TendstoUniformly (fun t => coordinateDerivative α (mollifiedValue g t)) (J α) atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact (mollifiedValue_jets_uniformCauchy m g hn hK hg α).tendstoUniformlyOn_of_tendsto
      (fun x _ => hJ α x)
  refine ⟨hu, hu.continuous ?_⟩
  exact (Filter.Eventually.of_forall fun t => (smooth_list α.directions (mollifiedValue_smooth g t)).continuous).frequently

theorem mollifiedValue_uniformLimit_ae {n k : ℕ} (g : Interior.GlobalWeakSobolev n k)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n k, ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0)
    (α : MultiIndex n k) (J : Space n → ℂ)
    (hJ : TendstoUniformly (fun t => coordinateDerivative α (mollifiedValue g t)) J atTop) :
    J =ᵐ[volume] (fun x => g.derivatives α x) := by
  have hm := tendstoInMeasure_of_tendsto_Lp (regularizedJet_tendsto g α)
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  have he : ∀ᵐ x ∂volume, ∀ t : ℕ,
      regularizedJet g α t x = coordinateDerivative α (mollifiedValue g t) x := by
    exact ae_all_iff.mpr fun t => regularizedJet_ae g hK hg α t
  filter_upwards [hae, he] with x hx he
  have hj := (hJ.tendsto_at x).comp hns.tendsto_atTop
  apply tendsto_nhds_unique hj
  exact hx.congr (fun t => he (ns t))

open MeasureTheory KPContLocalNorm Filter Topology

theorem global_weak_sobolev_continuous_representative {n : ℕ} (m : ℕ)
    (g : Interior.GlobalWeakSobolev n (m + n)) (hn : 0 < n)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n (m + n), ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0) :
    ∃ f : Space n → ℂ, Continuous f ∧
      f =ᵐ[volume] (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) ∧
      TendstoUniformly (mollifiedValue g) f atTop := by
  obtain ⟨J, hJ⟩ := mollifiedValue_jets_uniformLimit m g hn hK hg
  let α : MultiIndex n m := ⟨fun _ => 0, by simp⟩
  have hz (k : ℕ) (f : Space n → ℂ) :
      coordinateDerivative (⟨fun _ => 0, by simp⟩ : MultiIndex n k) f = f := by
    have he : MultiIndex.directions (⟨fun _ => 0, by simp⟩ : MultiIndex n k) = [] := by
      simp only [MultiIndex.directions, Fin.val_zero, List.replicate_zero]
      induction List.finRange n with
      | nil => rfl
      | cons i l ih => simpa using ih
    rw [coordinateDerivative, he]
    rfl
  have hj : TendstoUniformly (mollifiedValue g) (J α) atTop := by
    simpa only [α, hz] using (hJ α).1
  refine ⟨J α, (hJ α).2, ?_, hj⟩
  apply mollifiedValue_uniformLimit_ae g hK hg (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) (J α)
  simpa only [hz] using hj

open KPContLocalNorm MeasureTheory Filter Topology

 def assemble {n : ℕ} (v : Fin n → ℂ) : Space n →L[ℝ] ℂ :=
  ∑ i, (EuclideanSpace.proj i).smulRight (v i)

private theorem fderiv_assemble {n : ℕ} {f : Space n → ℂ} (hf : Differentiable ℝ f) (x : Space n) :
    fderiv ℝ f x = assemble (fun i => coordinateDerivativeList [i] f x) := by
  apply ContinuousLinearMap.ext
  intro y
  have he := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr y
  rw [← he]
  simp [assemble, coordinateDerivativeList, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, map_sum]

private theorem uniform_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Fin n → ℕ → Space n → E) (G : Fin n → Space n → E)
    (h : ∀ i, TendstoUniformly (F i) (G i) atTop) :
    TendstoUniformly (fun t x => ∑ i, F i t x) (fun x => ∑ i, G i x) atTop := by
  have hs (s : Finset (Fin n)) : TendstoUniformly (fun t x => ∑ i ∈ s, F i t x)
      (fun x => ∑ i ∈ s, G i x) atTop := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds (x := (0 : E))).tendstoUniformly_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact hs Finset.univ

private theorem assemble_uniform {n : ℕ} (F : Fin n → ℕ → Space n → ℂ)
    (G : Fin n → Space n → ℂ) (h : ∀ i, TendstoUniformly (F i) (G i) atTop) :
    TendstoUniformly (fun t x => assemble (fun i => F i t x))
      (fun x => assemble (fun i => G i x)) atTop := by
  apply uniform_sum
  intro i
  exact ((ContinuousLinearMap.smulRightL ℝ (Space n) ℂ (EuclideanSpace.proj i)).uniformContinuous).comp_tendstoUniformly (h i)

private theorem list_append {n : ℕ} (l l' : List (Fin n)) (f : Space n → ℂ) :
    coordinateDerivativeList (l ++ l') f = coordinateDerivativeList l (coordinateDerivativeList l' f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, coordinateDerivativeList, ih]

private theorem list_smooth {n : ℕ} (l : List (Fin n)) {f : Space n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_of_uniform_coordinate_jets {n : ℕ} (m : ℕ)
    (F : ℕ → Space n → ℂ) (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (hjet : ∀ l : List (Fin n), l.length ≤ m →
      ∃ J : Space n → ℂ, Continuous J ∧ TendstoUniformly (fun t => coordinateDerivativeList l (F t)) J atTop)
    (f : Space n → ℂ) (hf : TendstoUniformly F f atTop) : ContDiff ℝ m f := by
  induction m generalizing F f with
  | zero =>
    exact contDiff_zero.mpr (hf.continuous (Filter.Eventually.of_forall fun t => (hF t).continuous).frequently)
  | succ m ih =>
    have hfirst (i : Fin n) := hjet [i] (by simp)
    choose J hJ hj using hfirst
    have hji (i : Fin n) : ContDiff ℝ m (J i) := by
      apply ih (fun t => coordinateDerivativeList [i] (F t)) (fun t => list_smooth [i] (hF t))
        (fun l hl => ?_) (J i) (hj i)
      obtain ⟨g, hg, htg⟩ := hjet (l ++ [i]) (by simp; omega)
      exact ⟨g, hg, by simpa only [list_append] using htg⟩
    have hd : ContDiff ℝ m (fun x => assemble (fun i => J i x)) := by
      unfold assemble
      apply ContDiff.sum
      intro i _
      exact (ContinuousLinearMap.smulRightL ℝ (Space n) ℂ (EuclideanSpace.proj i)).contDiff.comp (hji i)
    have hu := assemble_uniform (fun i t x => coordinateDerivativeList [i] (F t) x) J hj
    have hdf : TendstoUniformly (fun t => fderiv ℝ (F t))
        (fun x => assemble (fun i => J i x)) atTop := by
      simpa only [← fderiv_assemble ((hF _).differentiable (by simp))] using hu
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by simp]
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨_, hd, fun x => ?_⟩
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
      (hdf.tendstoUniformlyOn.tendstoLocallyUniformlyOn)
      (fun t x _ => ((hF t).differentiable (by simp) x).hasFDerivAt)
      (fun x _ => hf.tendsto_at x) (Set.mem_univ x)

private theorem list_perm {n : ℕ} {l k : List (Fin n)} (hp : l.Perm k)
    {f : Space n → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordinateDerivativeList l f = coordinateDerivativeList k f := by
  induction hp with
  | nil => rfl
  | cons i hp ih => simp only [coordinateDerivativeList, ih]
  | swap i j l =>
    have hs := list_smooth l hf
    funext x
    simp only [coordinateDerivativeList]
    have hd : Differentiable ℝ (fderiv ℝ (coordinateDerivativeList l f)) :=
      (hs.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by norm_num)
    simpa [fderiv_clm_apply (hd x) (differentiableAt_const _)] using
      (hs.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)).eq
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  | trans hp hq ih ij => exact ih.trans ij

private theorem list_as_index {n m : ℕ} (l : List (Fin n)) (hl : l.length ≤ m) :
    ∃ α : MultiIndex n m, l.Perm α.directions := by
  classical
  have hsum : ∑ i : Fin n, l.count i = l.length := by
    rw [← List.sum_toFinset_count_eq_length l]
    symm
    apply Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    simpa using List.count_eq_zero.mpr (by simpa using hi)
  let α : MultiIndex n m := ⟨fun i => ⟨l.count i, by have := List.count_le_length (a := i) (l := l); omega⟩,
    by simpa only [hsum] using hl⟩
  refine ⟨α, List.perm_iff_count.mpr (fun i => ?_)⟩
  rw [MultiIndex.directions, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp [α, Function.comp_def, List.count_replicate]

theorem global_weak_sobolev_finite_order_representative {n : ℕ} (m : ℕ)
    (g : Interior.GlobalWeakSobolev n (m + n)) (hn : 0 < n)
    {K : Set (Space n)} (hK : IsCompact K)
    (hg : ∀ α : MultiIndex n (m + n), ∀ᵐ x ∂volume, x ∉ K → g.derivatives α x = 0) :
    ∃ f : Space n → ℂ, ContDiff ℝ m f ∧
      f =ᵐ[volume] (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) := by
  obtain ⟨f, hfc, hfae, hft⟩ := global_weak_sobolev_continuous_representative m g hn hK hg
  obtain ⟨J, hJ⟩ := mollifiedValue_jets_uniformLimit m g hn hK hg
  refine ⟨f, contDiff_of_uniform_coordinate_jets m (mollifiedValue g)
    (mollifiedValue_smooth g) ?_ f hft, hfae⟩
  intro l hl
  obtain ⟨α, hα⟩ := list_as_index l hl
  refine ⟨J α, (hJ α).2, ?_⟩
  have he (t : ℕ) := list_perm hα (mollifiedValue_smooth g t)
  simp_rw [he]
  exact (hJ α).1

private theorem inner_representative {n : ℕ} (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) (m : ℕ)
    (u : IntegerSobolev B (m + n)) :
    ∃ f : Space n → ℂ, ContDiff ℝ m f ∧
      f =ᵐ[volume.restrict A.carrier]
        (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) := by
  obtain ⟨χ, hχ, hχc, hχs, hχr, hχone⟩ := exists_smooth_interior_cutoff A B hAB
  obtain ⟨L, hL, hloc⟩ := Interior.cutoff_global_weak_sobolev B (m + n) χ hχ hχc hχs
  obtain ⟨g, hgae, hgs, hgn⟩ := hloc u
  obtain ⟨f, hf, hfae⟩ := global_weak_sobolev_finite_order_representative m g B.dimension_pos
    hχc (hgs)
  refine ⟨f, hf, ?_⟩
  have he := ae_restrict_of_ae (s := A.carrier) (hfae.trans hgae)
  filter_upwards [he, ae_restrict_mem (show MeasurableSet A.carrier from Metric.isOpen_ball.measurableSet)] with x hx hAx
  rw [hx, Set.indicator_of_mem (hAB (Metric.ball_subset_closedBall hAx)),
    (hχone x (Metric.ball_subset_closedBall hAx)).eq_of_nhds, one_smul]

 def innerBall {n : ℕ} (B : LocalBall n) (j : ℕ) : LocalBall n where
  dimension_pos := B.dimension_pos
  center := B.center
  radius := B.radius * (1 - 1 / (j + 2 : ℕ))
  radius_pos := by
    apply mul_pos B.radius_pos
    have h : (1 : ℝ) / (j + 2 : ℕ) < 1 := by
      apply (div_lt_one (by positivity)).mpr
      norm_cast; omega
    linarith

private theorem innerBall_nested {n : ℕ} (B : LocalBall n) (j : ℕ) :
    Metric.closedBall (innerBall B j).center (innerBall B j).radius ⊆ B.carrier := by
  intro x hx
  change dist x B.center < B.radius
  apply lt_of_le_of_lt hx
  change B.radius * (1 - 1 / (j + 2 : ℕ)) < B.radius
  have h : (0 : ℝ) < 1 / (j + 2 : ℕ) := by positivity
  nlinarith [B.radius_pos]

private theorem innerBall_cover {n : ℕ} (B : LocalBall n) :
    (⋃ j : ℕ, (innerBall B j).carrier) = B.carrier := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro j
    exact Metric.ball_subset_closedBall.trans (innerBall_nested B j)
  · intro x hx
    have ht : Tendsto (fun j : ℕ => B.radius * (1 - 1 / (j + 2 : ℕ))) atTop (𝓝 B.radius) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h' : Tendsto (fun j : ℕ => 1 / (j + 2 : ℕ) : ℕ → ℝ) atTop (𝓝 0) := by
        convert h.comp (tendsto_add_atTop_nat 1) using 1
        ext j
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        congr 1 <;> ring
      simpa using (tendsto_const_nhds (x := B.radius)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h')
    obtain ⟨j, hj⟩ := (ht.eventually (eventually_gt_nhds hx)).exists
    exact Set.mem_iUnion.mpr ⟨j, hj⟩

theorem local_weak_sobolev_finite_order_representative {n : ℕ}
    (B : LocalBall n) (m : ℕ) (u : IntegerSobolev B (m + n)) :
    ∃ f : Space n → ℂ, ContDiffOn ℝ m f B.carrier ∧
      f =ᵐ[volume.restrict B.carrier]
        (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) := by
  classical
  have hrep (j : ℕ) := inner_representative (innerBall B j) B (innerBall_nested B j) m u
  choose fs hs hae using hrep
  let U : ℕ → Set (Space n) := fun j => (innerBall B j).carrier
  have hU (j : ℕ) : IsOpen (U j) := Metric.isOpen_ball
  have hcover : (⋃ j, U j) = B.carrier := innerBall_cover B
  have hcompat (j k : ℕ) : Set.EqOn (fs j) (fs k) (U j ∩ U k) := by
    have hj : fs j =ᵐ[volume.restrict (U j ∩ U k)]
        (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hae j)
    have hk : fs k =ᵐ[volume.restrict (U j ∩ U k)]
        (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hae k)
    exact Measure.eqOn_open_of_ae_eq (hj.trans hk.symm) ((hU j).inter (hU k))
      (hs j).continuous.continuousOn (hs k).continuous.continuousOn
  have hindex (x : Space n) (hx : x ∈ B.carrier) : ∃ j, x ∈ U j := by
    rw [← hcover] at hx
    exact Set.mem_iUnion.mp hx
  let f : Space n → ℂ := fun x => if hx : x ∈ B.carrier then fs (hindex x hx).choose x else 0
  have heq (j : ℕ) : Set.EqOn f (fs j) (U j) := by
    intro x hx
    have hB : x ∈ B.carrier := hcover ▸ Set.mem_iUnion.mpr ⟨j, hx⟩
    dsimp only [f]
    rw [dif_pos hB]
    exact hcompat _ j ⟨(hindex x hB).choose_spec, hx⟩
  refine ⟨f, ?_, ?_⟩
  · rw [← hcover]
    exact ContDiffOn.iUnion_of_isOpen (fun j => (hs j).contDiffOn.congr (heq j)) hU
  · let v : Space n → ℂ := fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x
    change f =ᵐ[volume.restrict B.carrier] v
    rw [← hcover, ae_eq_restrict_iUnion_iff]
    intro j
    have he : f =ᵐ[volume.restrict (U j)] fs j := by
      filter_upwards [ae_restrict_mem (hU j).measurableSet] with x hx
      exact heq j hx
    exact he.trans (hae j)

end Regularization

theorem weak_sobolev_has_finite_order_representative {n : ℕ}
    (B : LocalBall n) (m : ℕ) (u : IntegerSobolev B (m + n)) :
    ∃ f : Space n → ℂ, ContDiffOn ℝ m f B.carrier ∧
      f =ᵐ[volume.restrict B.carrier]
        (fun x => u.derivatives
          (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) := by
  exact Regularization.local_weak_sobolev_finite_order_representative B m u

end DedekindZetaZeroFree.KPLocalCubeSobolevJets

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.LocalEmbeddingAndSmoothRepresentatives
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalCubeEmbedding

open MeasureTheory
open scoped ContDiff
open KPContLocalNorm

structure RectangularBox (n : ℕ) where
  dimension_pos : 0 < n
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  lower_lt_upper : ∀ i, lower i < upper i

def RectangularBox.carrier {n : ℕ} (Q : RectangularBox n) : Set (Space n) :=
  {x | ∀ i, Q.lower i < x i ∧ x i < Q.upper i}

def euclideanSobolevNorm {n : ℕ} (k : ℕ) (w : Space n → ℂ) : ℝ :=
  Real.sqrt (∑ α : MultiIndex n k, ∫ x, ‖coordinateDerivative α w x‖ ^ 2)

theorem fderiv_eq_deriv_slice {n : ℕ} (f : Space n → ℂ) (x v : Space n)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := h1.const_add x
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf.hasFDerivAt h2 (by simp)
  rw [show (f ∘ fun t : ℝ => x + t • v) = (fun t : ℝ => f (x + t • v)) from
    funext fun t => rfl] at h3
  exact h3.deriv

theorem norm_le_integral_norm_deriv (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : HasCompactSupport g) (x : ℝ) :
    ‖g x‖ ≤ ∫ t, ‖deriv g t‖ := by
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max r |x| + 1 with hMdef
  have hMr : r < M := by rw [hMdef]; linarith [le_max_left r |x|]
  have hMx : |x| < M := by rw [hMdef]; linarith [le_max_right r |x|]
  have hMpos : 0 < M := by rw [hMdef]; linarith [le_max_right r |x|, abs_nonneg x]
  have hzero : ∀ t : ℝ, M < |t| → g t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport g := fun hmem => by
      have h1 := hr hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      linarith
    by_contra hne
    exact hnot (subset_closure (Function.mem_support.mpr hne))
  have hb0 : g (M + 1) = 0 := by
    apply hzero
    rw [abs_of_pos (by linarith)]
    linarith
  have ha0 : g (-(M + 1)) = 0 := by
    apply hzero
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  have hax : -(M + 1) ≤ x := by linarith [neg_abs_le x]
  have hcont : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hderiv : ∀ y ∈ Set.uIcc (-(M + 1)) x, HasDerivAt g (deriv g y) y :=
    fun y _ => (hg.differentiable (by simp)).differentiableAt.hasDerivAt
  have hFTC : ∫ y in (-(M + 1))..x, deriv g y = g x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
      ha0, sub_zero]
  have hIntNorm : ∫ y in (-(M + 1))..x, ‖deriv g y‖ ≤ ∫ y, ‖deriv g y‖ := by
    rw [intervalIntegral.integral_of_le hax]
    exact setIntegral_le_integral
      ((hcont.integrable_of_hasCompactSupport hsupp.deriv).norm)
      (Filter.Eventually.of_forall fun y => norm_nonneg _)
  calc ‖g x‖ = ‖∫ y in (-(M + 1))..x, deriv g y‖ := by rw [hFTC]
    _ ≤ ∫ y in (-(M + 1))..x, ‖deriv g y‖ :=
        intervalIntegral.norm_integral_le_integral_norm hax
    _ ≤ ∫ y, ‖deriv g y‖ := hIntNorm

theorem tsupport_coordinateDerivativeList_subset {n : ℕ} (l : List (Fin n))
    (f : Space n → ℂ) : tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => simp [coordinateDerivativeList]
  | cons i is ih =>
    have h := tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := coordinateDerivativeList is f)
      (EuclideanSpace.single i 1)
    exact h.trans ih

theorem tsupport_coordinateDerivative_subset {n k : ℕ} (α : MultiIndex n k)
    (f : Space n → ℂ) : tsupport (coordinateDerivative α f) ⊆ tsupport f :=
  tsupport_coordinateDerivativeList_subset α.directions f

theorem sqrt_integral_sq_le_euclideanSobolevNorm {n : ℕ} (k : ℕ)
    (w : Space n → ℂ) (α : MultiIndex n k) :
    Real.sqrt (∫ x, ‖coordinateDerivative α w x‖ ^ 2) ≤ euclideanSobolevNorm k w := by
  rw [euclideanSobolevNorm]
  refine Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun β : MultiIndex n k => ∫ x, ‖coordinateDerivative β w x‖ ^ 2)
    (fun β _ => by positivity) (Finset.mem_univ α))

private theorem smooth_coordinateDerivativeList {n : ℕ} (l : List (Fin n))
    (w : Space n → ℂ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l w) := by
  induction l with
  | nil => simpa [coordinateDerivativeList] using hw
  | cons i is ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem compact_support_derivative_bound {n : ℕ} (Q : RectangularBox n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space n → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w → tsupport w ⊆ Q.carrier →
      ∀ α : MultiIndex n m, ∀ x : Space n,
        ‖coordinateDerivative α w x‖ ≤ C * euclideanSobolevNorm (m + n) w := by
  obtain ⟨C, hC, hbound⟩ :=
    KPLocalCubeSobolevJets.full_mixed_integral_le_sobolev
      Q.dimension_pos Q.lower Q.upper Q.lower_lt_upper m
  refine ⟨C, hC, ?_⟩
  intro w hw hsupp hQ α x
  have hderivSmooth : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative α w) :=
    smooth_coordinateDerivativeList α.directions w hw
  have hderivSupp : HasCompactSupport (coordinateDerivative α w) :=
    hsupp.mono' ((subset_tsupport _).trans (tsupport_coordinateDerivative_subset α w))
  exact (KPLocalCubeSobolevJets.norm_le_integral_full_mixed_derivative
    Q.dimension_pos (coordinateDerivative α w) hderivSmooth hderivSupp x).trans
      (hbound w hw hsupp hQ α)

def closedCarrier {n : ℕ} (B : LocalBall n) : Set (Space n) :=
  Metric.closedBall B.center B.radius

theorem ball_sobolev_embedding {n : ℕ} (A B : LocalBall n)
    (hAB : closedCarrier A ⊆ B.carrier) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : IntegerSobolev B (m + n),
      ∃ (f : Space n → ℂ) (j : CompactJets (closedCarrier A) m),
        ContDiffOn ℝ m f B.carrier ∧
        (f =ᵐ[volume.restrict B.carrier]
          (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x)) ∧
        (∀ α : MultiIndex n m, ∀ x : closedCarrier A,
          j α x = coordinateDerivative α f x) ∧
        jetMaxNorm (isCompact_closedBall A.center A.radius) j ≤ C * u.sobolevNorm ∧
        (∀ g : Space n → ℂ, ContDiffOn ℝ m g B.carrier →
          (g =ᵐ[volume.restrict B.carrier]
            (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x)) →
          Set.EqOn g f B.carrier) := by
  obtain ⟨C, hC, hbound⟩ :=
    KPLocalCubeSobolevJets.finite_order_representative_interior_jet_bound A B hAB m
  refine ⟨C, hC, ?_⟩
  intro u
  obtain ⟨f, hf, hfu⟩ :=
    KPLocalCubeSobolevJets.weak_sobolev_has_finite_order_representative B m u
  obtain ⟨j, hj, hjbound⟩ := hbound u f hf hfu
  refine ⟨f, j, hf, hfu, hj, hjbound, ?_⟩
  intro g hg hgu
  exact Measure.eqOn_open_of_ae_eq (hgu.trans hfu.symm) Metric.isOpen_ball
    hg.continuousOn hf.continuousOn

def LocallyAllIntegerSobolev {n : ℕ} (U : Set (Space n)) (u : Space n → ℂ) : Prop :=
  ∀ B : LocalBall n, closedCarrier B ⊆ U → ∀ k : ℕ,
    ∃ v : IntegerSobolev B k,
      u =ᵐ[volume.restrict B.carrier]
        (fun x => v.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)

private theorem smooth_on_local_ball {n : ℕ} (B : LocalBall n)
    (u : Space n → ℂ)
    (hu : ∀ k : ℕ, ∃ v : IntegerSobolev B k,
      u =ᵐ[volume.restrict B.carrier]
        (fun x => v.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)) :
    ∃ f : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier ∧
      f =ᵐ[volume.restrict B.carrier] u := by
  classical
  let A : LocalBall n := ⟨B.dimension_pos, B.center, B.radius / 2, by linarith [B.radius_pos]⟩
  have hAB : closedCarrier A ⊆ B.carrier :=
    Metric.closedBall_subset_ball (by dsimp [A]; linarith [B.radius_pos])
  have hreps : ∀ m : ℕ, ∃ f : Space n → ℂ,
      ContDiffOn ℝ m f B.carrier ∧ f =ᵐ[volume.restrict B.carrier] u := by
    intro m
    obtain ⟨v, hv⟩ := hu (m + n)
    obtain ⟨C, hC, h⟩ := ball_sobolev_embedding A B hAB m
    obtain ⟨f, j, hf, hfv, hj, hbound, hunique⟩ := h v
    exact ⟨f, hf, hfv.trans hv.symm⟩
  choose f hf hfu using hreps
  refine ⟨f 0, contDiffOn_infty.mpr ?_, hfu 0⟩
  intro m
  apply (hf m).congr
  exact Measure.eqOn_open_of_ae_eq ((hfu 0).trans (hfu m).symm)
    Metric.isOpen_ball (hf 0).continuousOn (hf m).continuousOn

theorem locally_all_orders_smooth_representative {n : ℕ} (hn : 0 < n)
    (U : Set (Space n)) (hU : IsOpen U) (u : Space n → ℂ)
    (hu : LocallyAllIntegerSobolev U u) :
    ∃ f : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      (f =ᵐ[volume.restrict U] u) ∧
      (∀ g : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g U →
        (g =ᵐ[volume.restrict U] u) → Set.EqOn g f U) := by
  classical
  have hballs : ∀ p : U, ∃ B : LocalBall n,
      B.center = p.val ∧ closedCarrier B ⊆ U := by
    intro p
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds p.property)
    exact ⟨⟨hn, p.val, r, hr⟩, rfl, hrU⟩
  choose B hBcenter hBU using hballs
  have hBopen : ∀ p : U, IsOpen (B p).carrier := fun p => Metric.isOpen_ball
  have hBsub : ∀ p : U, (B p).carrier ⊆ U := fun p =>
    (Metric.ball_subset_closedBall).trans (hBU p)
  have hBmem : ∀ p : U, p.val ∈ (B p).carrier := by
    intro p
    rw [LocalBall.carrier, hBcenter p]
    exact Metric.mem_ball_self (B p).radius_pos
  have hreps : ∀ p : U, ∃ f : Space n → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (B p).carrier ∧
      f =ᵐ[volume.restrict (B p).carrier] u := by
    intro p
    exact smooth_on_local_ball (B p) u (hu (B p) (hBU p))
  choose v hv hvu using hreps
  have hcompat : ∀ p q : U, Set.EqOn (v p) (v q) ((B p).carrier ∩ (B q).carrier) := by
    intro p q
    have hp : v p =ᵐ[volume.restrict ((B p).carrier ∩ (B q).carrier)] u :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hvu p)
    have hq : v q =ᵐ[volume.restrict ((B p).carrier ∩ (B q).carrier)] u :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hvu q)
    exact Measure.eqOn_open_of_ae_eq (hp.trans hq.symm)
      ((hBopen p).inter (hBopen q))
      ((hv p).continuousOn.mono Set.inter_subset_left)
      ((hv q).continuousOn.mono Set.inter_subset_right)
  let f : Space n → ℂ := fun x => if hx : x ∈ U then v ⟨x, hx⟩ x else 0
  have hfB : ∀ p : U, Set.EqOn f (v p) (B p).carrier := by
    intro p x hx
    have hxU : x ∈ U := hBsub p hx
    dsimp [f]
    rw [dif_pos hxU]
    exact hcompat ⟨x, hxU⟩ p ⟨hBmem ⟨x, hxU⟩, hx⟩
  have hfsmooth : ContDiffOn ℝ (⊤ : ℕ∞) f U := by
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    let p : U := ⟨x, hx⟩
    refine ⟨(B p).carrier, hBopen p, hBmem p, ?_⟩
    exact ((hv p).congr (hfB p)).mono Set.inter_subset_right
  have hfaeB : ∀ p : U, f =ᵐ[volume.restrict (B p).carrier] u := by
    intro p
    have hfv : f =ᵐ[volume.restrict (B p).carrier] v p :=
      ae_restrict_of_forall_mem (hBopen p).measurableSet (hfB p)
    exact hfv.trans (hvu p)
  have hcover : U ⊆ ⋃ p : U, (B p).carrier := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hBmem ⟨x, hx⟩⟩
  obtain ⟨t, htcount, htcover⟩ := (IsLindelof.of_coe (s := U)).elim_countable_subcover
    (fun p : U => (B p).carrier) hBopen hcover
  have hfae : f =ᵐ[volume.restrict U] u := by
    apply ae_restrict_of_ae_restrict_of_subset htcover
    exact (ae_restrict_biUnion_iff (fun p : U => (B p).carrier) htcount
      (fun x => f x = u x)).mpr (fun p _ => hfaeB p)
  refine ⟨f, hfsmooth, hfae, ?_⟩
  intro g hg hgu
  exact Measure.eqOn_open_of_ae_eq (hgu.trans hfae.symm) hU hg.continuousOn
    hfsmooth.continuousOn

end DedekindZetaZeroFree.KPContLocalCubeEmbedding

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.WeakH2.LocalizedTranslation
section







noncomputable section

namespace DedekindZetaZeroFree.WeakH2

open MeasureTheory KPContLocalNorm
open KPContLocalEnergy.SobolevEnergyEstimates.Raw

def zeroExtension {n : ℕ} {B : LocalBall n} (f : BallL2 B) : Space n → ℂ :=
  B.carrier.indicator (fun x => f x)

def differenceQuotient {n : ℕ} (k : Fin n) (t : ℝ) (f : Space n → ℂ) :
    Space n → ℂ :=
  fun x => (t : ℂ)⁻¹ * (f (x + t • EuclideanSpace.single k 1) - f x)

theorem zeroExtension_memLp {n : ℕ} {B : LocalBall n} (f : BallL2 B) :
    MemLp (zeroExtension f) 2 volume := by
  exact (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 (Lp.memLp f)

theorem zeroExtension_norm {n : ℕ} {B : LocalBall n} (f : BallL2 B) :
    ‖(zeroExtension_memLp f).toLp (zeroExtension f)‖ = ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, zeroExtension,
    eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet B.carrier from
      Metric.isOpen_ball.measurableSet).nullMeasurableSet]

theorem differenceQuotient_memLp {n : ℕ} {B : LocalBall n}
    (f : BallL2 B) (k : Fin n) (t : ℝ) :
    MemLp (differenceQuotient k t (zeroExtension f)) 2 volume := by
  have hshift := (zeroExtension_memLp f).comp_measurePreserving
    (measurePreserving_add_right volume (t • EuclideanSpace.single k 1))
  exact (hshift.sub (zeroExtension_memLp f)).const_mul (t : ℂ)⁻¹

def differenceClass {n : ℕ} (inner : LocalBall n) {outer : LocalBall n}
    (f : BallL2 outer) (k : Fin n) (t : ℝ) : BallL2 inner :=
  ((differenceQuotient_memLp f k t).mono_measure Measure.restrict_le_self).toLp
    (differenceQuotient k t (zeroExtension f))

theorem differenceClass_ae {n : ℕ} (inner : LocalBall n) {outer : LocalBall n}
    (f : BallL2 outer) (k : Fin n) (t : ℝ) :
    ∀ᵐ x ∂volume.restrict inner.carrier,
      differenceClass inner f k t x = differenceQuotient k t (zeroExtension f) x :=
  MemLp.coeFn_toLp _

theorem safe_segment_mem {n : ℕ} (inner outer : LocalBall n)
    (hcenter : inner.center = outer.center) (k : Fin n) (t : ℝ)
    (hsafe : |t| < outer.radius - inner.radius) {x : Space n}
    (hx : x ∈ inner.carrier) {s : ℝ} (hs : |s| ≤ |t|) :
    x + s • EuclideanSpace.single k 1 ∈ outer.carrier := by
  have hnorm : ‖s • EuclideanSpace.single k (1 : ℝ)‖ = |s| := by
    simp [norm_smul, PiLp.norm_single, Real.norm_eq_abs]
  have hdist : dist x outer.center < inner.radius := by
    simpa only [LocalBall.carrier, Metric.mem_ball, hcenter] using hx
  change dist (x + s • EuclideanSpace.single k 1) outer.center < outer.radius
  calc
    dist (x + s • EuclideanSpace.single k 1) outer.center ≤
        dist (x + s • EuclideanSpace.single k 1) x + dist x outer.center := dist_triangle _ _ _
    _ = |s| + dist x outer.center := by rw [dist_eq_norm, add_sub_cancel_left, hnorm]
    _ < outer.radius := by linarith

private theorem derivative_support {n : ℕ} (l : List (Fin n)) (f : Space n → ℂ) :
    tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih => exact (tsupport_fderiv_apply_subset ℝ
      (EuclideanSpace.single i 1)).trans ih

private theorem derivative_smooth {n : ℕ} (l : List (Fin n))
    (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem derivative_translate {n : ℕ} (l : List (Fin n))
    (f : Space n → ℂ) (a x : Space n) :
    coordinateDerivativeList l (fun y => f (y - a)) x =
      coordinateDerivativeList l f (x - a) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change fderiv ℝ (coordinateDerivativeList l (fun y => f (y - a))) x _ = _
    have he : coordinateDerivativeList l (fun y => f (y - a)) =
        fun y => coordinateDerivativeList l f (y + -a) := by
      funext y
      simpa only [sub_eq_add_neg] using ih y
    rw [he, fderiv_comp_add_right]
    rfl

 def translatedTest {n : ℕ} {inner outer : LocalBall n}
    (a : Space n) (h : ∀ x ∈ inner.carrier, x + a ∈ outer.carrier)
    (φ : TestFunction inner.toOpens ℂ ⊤) : TestFunction outer.toOpens ℂ ⊤ := by
  refine ⟨fun x => φ (x - a), φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight a), ?_⟩
  rw [show (fun x => φ (x - a)) = (fun x => φ x) ∘ Homeomorph.subRight a from rfl,
    tsupport_comp_eq_preimage]
  intro x hx
  have hm : x - a ∈ inner.carrier := φ.tsupport_subset hx
  change x ∈ outer.carrier
  simpa only [sub_add_cancel] using h (x - a) hm

private theorem shifted_integral {n : ℕ} {inner outer : LocalBall n}
    (f : BallL2 outer) (a : Space n)
    (h : ∀ x ∈ inner.carrier, x + a ∈ outer.carrier)
    (φ : TestFunction inner.toOpens ℂ ⊤) (l : List (Fin n)) :
    (∫ x in inner.carrier, zeroExtension f (x + a) *
        coordinateDerivativeList l (fun y => φ y) x) =
      ∫ x in outer.carrier, f x *
        coordinateDerivativeList l (fun y => translatedTest a h φ y) x := by
  have hrestrict : (∫ x in inner.carrier, zeroExtension f (x + a) *
        coordinateDerivativeList l (fun y => φ y) x) =
      ∫ x, zeroExtension f (x + a) * coordinateDerivativeList l (fun y => φ y) x := by
    rw [← integral_indicator (show MeasurableSet inner.carrier from Metric.isOpen_ball.measurableSet)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      by_cases hx : x ∈ inner.carrier
      · simp only [Set.indicator_of_mem hx]
      · have hz : coordinateDerivativeList l (fun y => φ y) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset (derivative_support l _ hm)))
        simp [Set.indicator_of_notMem hx, hz])
  rw [hrestrict]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun x => zeroExtension f (x + a) * coordinateDerivativeList l (fun y => φ y) x) a
  simp only [sub_add_cancel] at hshift
  rw [← hshift]
  simp_rw [← derivative_translate l (fun y => φ y) a]
  change (∫ x, zeroExtension f x *
    coordinateDerivativeList l (fun y => φ (y - a)) x) = _
  simp_rw [zeroExtension, ← Set.indicator_mul_left]
  rw [integral_indicator (show MeasurableSet outer.carrier from Metric.isOpen_ball.measurableSet)]
  rfl

private theorem shift_pair_integrable {n : ℕ} (inner : LocalBall n)
    {outer : LocalBall n} (f : BallL2 outer) (a : Space n)
    (φ : TestFunction inner.toOpens ℂ ⊤) (l : List (Fin n)) :
    Integrable (fun x => zeroExtension f (x + a) *
      coordinateDerivativeList l (fun y => φ y) x) (volume.restrict inner.carrier) := by
  have hf := ((zeroExtension_memLp f).comp_measurePreserving
    (measurePreserving_add_right volume a)).mono_measure
      (Measure.restrict_le_self (s := inner.carrier))
  have hd := (derivative_smooth l (fun y => φ y) φ.contDiff).continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := volume.restrict inner.carrier) (φ.hasCompactSupport.of_isClosed_subset isClosed_closure (derivative_support l _))
  exact hf.integrable_mul hd

theorem differenceClass_weakDerivative {n m : ℕ} (inner outer : LocalBall n)
    (hsub : inner.carrier ⊆ outer.carrier) (k : Fin n) (t : ℝ)
    (hshift : ∀ x ∈ inner.carrier, x + t • EuclideanSpace.single k 1 ∈ outer.carrier)
    (α : MultiIndex n m) (f g : BallL2 outer) (hfg : IsWeakDerivative outer α f g) :
    IsWeakDerivative inner α (differenceClass inner f k t)
      (differenceClass inner g k t) := by
  intro φ
  let a : Space n := t • EuclideanSpace.single k 1
  have hzero : ∀ x ∈ inner.carrier, x + (0 : Space n) ∈ outer.carrier := by
    intro x hx
    simpa only [add_zero] using hsub hx
  have ht := hfg (translatedTest a hshift φ)
  have h0 := hfg (translatedTest 0 hzero φ)
  change (∫ x in outer.carrier, f x * coordinateDerivative α
    (fun y => translatedTest a hshift φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in outer.carrier, g x * translatedTest a hshift φ x) at ht
  change (∫ x in outer.carrier, f x * coordinateDerivative α
    (fun y => translatedTest 0 hzero φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in outer.carrier, g x * translatedTest 0 hzero φ x) at h0
  rw [coordinateDerivative, ← shifted_integral f a hshift φ α.directions] at ht
  rw [coordinateDerivative, ← shifted_integral f 0 hzero φ α.directions] at h0
  have hgt := shifted_integral g a hshift φ []
  have hg0 := shifted_integral g 0 hzero φ []
  simp only [coordinateDerivativeList] at hgt hg0
  rw [← hgt] at ht
  rw [← hg0] at h0
  have hleft : (∫ x in inner.carrier, differenceClass inner f k t x *
        coordinateDerivative α (fun y => φ y) x) =
      (t : ℂ)⁻¹ * ((∫ x in inner.carrier, zeroExtension f (x + a) *
          coordinateDerivative α (fun y => φ y) x) -
        ∫ x in inner.carrier, zeroExtension f (x + 0) *
          coordinateDerivative α (fun y => φ y) x) := by
    simp only [coordinateDerivative]
    rw [← integral_sub (shift_pair_integrable inner f a φ α.directions)
      (shift_pair_integrable inner f 0 φ α.directions), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [differenceClass_ae inner f k t] with x hx
    rw [hx]
    simp only [differenceQuotient, add_zero]
    dsimp [a]
    ring
  have hright : (∫ x in inner.carrier, differenceClass inner g k t x * φ x) =
      (t : ℂ)⁻¹ * ((∫ x in inner.carrier, zeroExtension g (x + a) * φ x) -
        ∫ x in inner.carrier, zeroExtension g (x + 0) * φ x) := by
    have hga := shift_pair_integrable inner g a φ []
    have hgzero := shift_pair_integrable inner g 0 φ []
    simp only [coordinateDerivativeList] at hga hgzero
    rw [← integral_sub hga hgzero, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [differenceClass_ae inner g k t] with x hx
    rw [hx]
    simp only [differenceQuotient, add_zero]
    dsimp [a]
    ring
  change (∫ x in inner.carrier, differenceClass inner f k t x *
    coordinateDerivative α (fun y => φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in inner.carrier, differenceClass inner g k t x * φ x)
  rw [hleft, hright, coordinateDerivative, ht, h0]
  ring

def translatedDifferenceSobolev {n m : ℕ} (inner outer : LocalBall n)
    (hsub : inner.carrier ⊆ outer.carrier) (k : Fin n) (t : ℝ)
    (hshift : ∀ x ∈ inner.carrier, x + t • EuclideanSpace.single k 1 ∈ outer.carrier)
    (u : IntegerSobolev outer m) : IntegerSobolev inner m where
  derivatives α := differenceClass inner (u.derivatives α) k t
  weak_derivatives α := differenceClass_weakDerivative inner outer hsub k t hshift
    α _ _ (u.weak_derivatives α)

theorem localized_difference_quotient_data {n : ℕ} (inner outer : LocalBall n)
    (hcenter : inner.center = outer.center) (hgap : inner.radius < outer.radius)
    (u : IntegerSobolev outer 1) (k : Fin n) (t : ℝ)
    (hsafe : |t| < outer.radius - inner.radius) :
    ∃ q : IntegerSobolev inner 1,
      (∀ᵐ x ∂volume.restrict inner.carrier,
        value q x = differenceQuotient k t (zeroExtension (value u)) x) ∧
      (∀ j : Fin n, ∀ᵐ x ∂volume.restrict inner.carrier,
        gradient q j x = differenceQuotient k t (zeroExtension (gradient u j)) x) := by
  have hsub : inner.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hcenter]
    exact Metric.ball_subset_ball hgap.le
  have hshift : ∀ x ∈ inner.carrier,
      x + t • EuclideanSpace.single k 1 ∈ outer.carrier :=
    fun x hx => safe_segment_mem inner outer hcenter k t hsafe hx (le_refl |t|)
  refine ⟨translatedDifferenceSobolev inner outer hsub k t hshift u, ?_, ?_⟩
  · exact differenceClass_ae inner (value u) k t
  · intro j
    exact differenceClass_ae inner (gradient u j) k t

def globalRestriction {n : ℕ} (inner : LocalBall n) :
    Lp ℂ 2 (volume : Measure (Space n)) →L[ℝ] BallL2 inner :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num)
    (by simpa only [one_smul] using (Measure.restrict_le_self (s := inner.carrier)))

theorem globalRestriction_norm_le {n : ℕ} (inner : LocalBall n)
    (f : Lp ℂ 2 (volume : Measure (Space n))) : ‖globalRestriction inner f‖ ≤ ‖f‖ := by
  have h : ‖globalRestriction inner‖ ≤ 1 := by
    simpa [globalRestriction] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2)
        (c := 1) (by norm_num)
        (by simpa only [one_smul] using (Measure.restrict_le_self (μ := volume) (s := inner.carrier))))
  exact (globalRestriction inner).le_opNorm f |>.trans (by nlinarith [norm_nonneg f])

def translatedGlobalClass {n : ℕ} (inner : LocalBall n)
    (f : Lp ℂ 2 (volume : Measure (Space n))) (a : Space n) : BallL2 inner :=
  globalRestriction inner
    (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2 f (-a))

theorem translatedGlobalClass_continuous {n : ℕ} (inner : LocalBall n)
    (f : Lp ℂ 2 (volume : Measure (Space n))) : Continuous (translatedGlobalClass inner f) := by
  exact (globalRestriction inner).continuous.comp
    ((KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2_continuous f).comp continuous_neg)

theorem translatedGlobalClass_norm_le {n : ℕ} (inner : LocalBall n)
    (f : Lp ℂ 2 (volume : Measure (Space n))) (a : Space n) :
    ‖translatedGlobalClass inner f a‖ ≤ ‖f‖ := by
  exact (globalRestriction_norm_le inner _).trans_eq
    (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2_norm f (-a))

theorem translatedGlobalClass_ae {n : ℕ} (inner : LocalBall n)
    (f : Lp ℂ 2 (volume : Measure (Space n))) (a : Space n) :
    ∀ᵐ x ∂volume.restrict inner.carrier, translatedGlobalClass inner f a x = f (x + a) := by
  have hr := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) (c := 1)
    (by norm_num) (by simpa only [one_smul] using
      (Measure.restrict_le_self (μ := volume) (s := inner.carrier)))
    (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2 f (-a))
  have ht := (Lp.coeFn_compMeasurePreserving f
    (measurePreserving_sub_right volume (-a))).filter_mono (ae_restrict_le (s := inner.carrier))
  filter_upwards [hr, ht] with x hx hy
  apply hx.trans
  change ((Lp.compMeasurePreserving (fun x => x - -a) _ f) x) = f (x + a)
  simpa only [sub_neg_eq_add, Function.comp_apply] using hy

def segmentAverage {n : ℕ} (inner : LocalBall n) {outer : LocalBall n}
    (f : BallL2 outer) (k : Fin n) (t : ℝ) : BallL2 inner :=
  t⁻¹ • ∫ s in (0 : ℝ)..t, translatedGlobalClass inner
    ((zeroExtension_memLp f).toLp (zeroExtension f)) (s • EuclideanSpace.single k 1)

theorem segmentAverage_norm_le {n : ℕ} (inner : LocalBall n) {outer : LocalBall n}
    (f : BallL2 outer) (k : Fin n) (t : ℝ) (ht : t ≠ 0) :
    ‖segmentAverage inner f k t‖ ≤ ‖f‖ := by
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖translatedGlobalClass inner ((zeroExtension_memLp f).toLp (zeroExtension f))
        (s • EuclideanSpace.single k 1)‖ ≤ ‖f‖ := by
    intro s hs
    exact (translatedGlobalClass_norm_le inner _ _).trans_eq (zeroExtension_norm f)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  change ‖t⁻¹ • _‖ ≤ ‖f‖
  rw [norm_smul]
  calc
    ‖t⁻¹‖ * ‖∫ s in (0 : ℝ)..t, translatedGlobalClass inner
        ((zeroExtension_memLp f).toLp (zeroExtension f)) (s • EuclideanSpace.single k 1)‖
        ≤ ‖t⁻¹‖ * (‖f‖ * |t - 0|) := mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = ‖f‖ := by
      simp only [Real.norm_eq_abs, abs_inv, sub_zero]
      rw [mul_comm ‖f‖ |t|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

def testPairing {n : ℕ} {inner : LocalBall n}
    (φ : TestFunction inner.toOpens ℂ ⊤) : BallL2 inner →L[ℝ] ℂ :=
  let hφ : MemLp (fun x => φ x) 2 (volume.restrict inner.carrier) :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let L := (ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume.restrict inner.carrier) 2 2
  (L.flip (hφ.toLp (fun x => φ x))).restrictScalars ℝ

theorem testPairing_eq_integral {n : ℕ} {inner : LocalBall n}
    (φ : TestFunction inner.toOpens ℂ ⊤) (f : BallL2 inner) :
    testPairing φ f = ∫ x in inner.carrier, f x * φ x := by
  change ((ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume.restrict inner.carrier) 2 2)
    f ((φ.continuous.memLp_of_hasCompactSupport (p := 2)
      (μ := volume.restrict inner.carrier) φ.hasCompactSupport).toLp (fun x => φ x)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict inner.carrier)
      φ.hasCompactSupport)] with x hx
  simp only [ContinuousLinearMap.mul_apply']
  rw [hx]

theorem segmentAverage_testPairing {n : ℕ} (inner : LocalBall n) {outer : LocalBall n}
    (f : BallL2 outer) (k : Fin n) (t : ℝ)
    (φ : TestFunction inner.toOpens ℂ ⊤) :
    testPairing φ (segmentAverage inner f k t) =
      t⁻¹ • ∫ s in (0 : ℝ)..t,
        ∫ x in inner.carrier, zeroExtension f (x + s • EuclideanSpace.single k 1) * φ x := by
  let F := (zeroExtension_memLp f).toLp (zeroExtension f)
  have hc : Continuous (fun s : ℝ => translatedGlobalClass inner F
      (s • EuclideanSpace.single k 1)) :=
    (translatedGlobalClass_continuous inner F).comp (by fun_prop)
  have hp : ∀ s : ℝ, testPairing φ (translatedGlobalClass inner F
      (s • EuclideanSpace.single k 1)) =
      ∫ x in inner.carrier, zeroExtension f (x + s • EuclideanSpace.single k 1) * φ x := by
    intro s
    rw [testPairing_eq_integral]
    have hg := ((measurePreserving_add_right volume
      (s • EuclideanSpace.single k 1)).quasiMeasurePreserving.ae
        (zeroExtension_memLp f).coeFn_toLp).filter_mono (ae_restrict_le (s := inner.carrier))
    apply integral_congr_ae
    filter_upwards [translatedGlobalClass_ae inner F (s • EuclideanSpace.single k 1), hg]
      with x hx hy
    rw [hx, hy]
  change testPairing φ (t⁻¹ • ∫ s in (0 : ℝ)..t, translatedGlobalClass inner F
    (s • EuclideanSpace.single k 1)) = _
  rw [map_smul, ← (testPairing φ).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
  simp_rw [hp]

private theorem zeroExtension_integrable {n : ℕ} {B : LocalBall n} (f : BallL2 B) :
    Integrable (zeroExtension f) volume := by
  apply (integrable_indicator_iff (show MeasurableSet B.carrier from
    Metric.isOpen_ball.measurableSet)).2
  letI : IsFiniteMeasure (volume.restrict B.carrier) :=
    ⟨by simpa only [Measure.restrict_apply_univ, LocalBall.carrier] using
      (Metric.isBounded_ball (x := B.center) (r := B.radius)).measure_lt_top⟩
  exact (Lp.memLp f).integrable (by norm_num)

private theorem translated_test_hasDerivAt {n : ℕ} {inner outer : LocalBall n}
    (f : BallL2 outer) (φ : TestFunction inner.toOpens ℂ ⊤) (k : Fin n) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, zeroExtension f x * φ (x - s • EuclideanSpace.single k 1))
      (∫ x, -(zeroExtension f x * coordinateDerivativeList [k] (fun y => φ y)
        (x - s • EuclideanSpace.single k 1))) s := by
  let d : Space n → ℂ := coordinateDerivativeList [k] (fun y => φ y)
  have hd : Continuous d := (derivative_smooth [k] (fun y => φ y) φ.contDiff).continuous
  have hdc : HasCompactSupport d := φ.hasCompactSupport.of_isClosed_subset isClosed_closure
    (derivative_support [k] _)
  obtain ⟨C, hC⟩ := (hdc.isCompact_range hd).isBounded.exists_norm_le
  have hb : ∀ x, ‖d x‖ ≤ C := fun x => hC _ (Set.mem_range_self x)
  have hc : 0 ≤ C := (norm_nonneg (d 0)).trans (hb 0)
  obtain ⟨D, hD⟩ := (φ.hasCompactSupport.isCompact_range φ.continuous).isBounded.exists_norm_le
  have hDb : ∀ x, ‖φ x‖ ≤ D := fun x => hD _ (Set.mem_range_self x)
  have hi := zeroExtension_integrable f
  have hf : ∀ s : ℝ, Integrable
      (fun x => zeroExtension f x * φ (x - s • EuclideanSpace.single k 1)) volume := by
    intro s
    exact hi.mul_bdd (φ.continuous.comp (show Continuous
      (fun x : Space n => x - s • EuclideanSpace.single k 1) by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hDb _)
  have hm : ∀ s : ℝ, AEStronglyMeasurable
      (fun x => -(zeroExtension f x * d (x - s • EuclideanSpace.single k 1))) volume :=
    fun s => (hi.aestronglyMeasurable.mul (hd.comp (by fun_prop)).aestronglyMeasurable).neg
  have hderiv : ∀ x s, HasDerivAt
      (fun s : ℝ => zeroExtension f x * φ (x - s • EuclideanSpace.single k 1))
      (-(zeroExtension f x * d (x - s • EuclideanSpace.single k 1))) s := by
    intro x s
    have hs := ((hasDerivAt_id s).smul_const (EuclideanSpace.single k (1 : ℝ))).const_sub x
    have hφ := (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hs
    have hφ' : HasDerivAt (fun s : ℝ => φ (x - s • EuclideanSpace.single k 1))
        (-d (x - s • EuclideanSpace.single k 1)) s := by
      simpa only [one_smul, Function.comp_def, id_eq, ContinuousLinearMap.map_neg,
        d, coordinateDerivativeList] using hφ
    simpa only [mul_neg] using hφ'.const_mul (zeroExtension f x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Set.univ) (bound := fun x => ‖zeroExtension f x‖ * C) (by simp)
    (Filter.Eventually.of_forall fun s => (hf s).aestronglyMeasurable) (hf s) (hm s)
    (Filter.Eventually.of_forall fun x s _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    (hi.norm.mul_const C)
    (Filter.Eventually.of_forall fun x s _ => hderiv x s)).2

private theorem first_dirs {n : ℕ} (i : Fin n) : (firstIndex i).directions = [i] := by
  classical
  simp only [MultiIndex.directions, firstIndex, apply_ite Fin.val, Fin.val_one,
    Fin.val_zero, List.replicate_one, List.replicate_zero]
  have h : ∀ l : List (Fin n), l.flatMap (fun j => if j = i then [j] else []) = l.filter (· = i) := by
    intro l; induction l with
    | nil => rfl
    | cons j l ih => by_cases hj : j = i <;> simp [hj, ih]
  have hrep : ∀ j : Fin n, List.replicate (if j = i then 1 else 0) j =
      if j = i then [j] else [] := by intro j; split_ifs <;> simp
  simp_rw [hrep]
  rw [h, List.filter_eq]
  simp

private theorem first_degree {n : ℕ} (i : Fin n) : (firstIndex i).degree = 1 := by
  simp only [firstIndex, MultiIndex.degree, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
  simp

private theorem global_shift_pair {n : ℕ} {inner outer : LocalBall n}
    (f : BallL2 outer) (a : Space n)
    (h : ∀ x ∈ inner.carrier, x + a ∈ outer.carrier)
    (φ : TestFunction inner.toOpens ℂ ⊤) (l : List (Fin n)) :
    (∫ x, zeroExtension f x *
      coordinateDerivativeList l (fun y => φ (y - a)) x) =
      ∫ x in inner.carrier, zeroExtension f (x + a) *
        coordinateDerivativeList l (fun y => φ y) x := by
  rw [shifted_integral f a h φ l]
  simp_rw [zeroExtension, ← Set.indicator_mul_left]
  rw [integral_indicator (show MeasurableSet outer.carrier from Metric.isOpen_ball.measurableSet)]
  rfl

set_option maxHeartbeats 800000 in

theorem differenceClass_eq_segmentAverage {n : ℕ} (inner outer : LocalBall n)
    (hcenter : inner.center = outer.center) (u : IntegerSobolev outer 1)
    (k : Fin n) (t : ℝ) (hsafe : |t| < outer.radius - inner.radius) :
    differenceClass inner (value u) k t = segmentAverage inner (gradient u k) k t := by
  have hsub : inner.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hcenter]
    exact Metric.ball_subset_ball (by linarith [abs_nonneg t])
  have hshift (s : ℝ) (hs : |s| ≤ |t|) :
      ∀ x ∈ inner.carrier, x + s • EuclideanSpace.single k 1 ∈ outer.carrier :=
    fun x hx => safe_segment_mem inner outer hcenter k t hsafe hx hs
  have hpair : ∀ φ : TestFunction inner.toOpens ℂ ⊤,
      testPairing φ (differenceClass inner (value u) k t) =
      testPairing φ (segmentAverage inner (gradient u k) k t) := by
    intro φ
    let P : ℝ → ℂ := fun s => ∫ x, zeroExtension (value u) x *
      φ (x - s • EuclideanSpace.single k 1)
    let G : ℝ → ℂ := fun s => testPairing φ (translatedGlobalClass inner
      ((zeroExtension_memLp (gradient u k)).toLp (zeroExtension (gradient u k)))
      (s • EuclideanSpace.single k 1))
    have hG : Continuous G := (testPairing φ).continuous.comp
      ((translatedGlobalClass_continuous inner _).comp (by fun_prop))
    have hGeq (s : ℝ) : G s = ∫ x in inner.carrier,
        zeroExtension (gradient u k) (x + s • EuclideanSpace.single k 1) * φ x := by
      rw [show G s = testPairing φ (translatedGlobalClass inner
        ((zeroExtension_memLp (gradient u k)).toLp (zeroExtension (gradient u k)))
        (s • EuclideanSpace.single k 1)) from rfl, testPairing_eq_integral]
      apply integral_congr_ae
      have hg := ((measurePreserving_add_right volume (s • EuclideanSpace.single k 1)).quasiMeasurePreserving.ae
        (zeroExtension_memLp (gradient u k)).coeFn_toLp).filter_mono (ae_restrict_le (s := inner.carrier))
      filter_upwards [translatedGlobalClass_ae inner _ (s • EuclideanSpace.single k 1), hg] with x hx hy
      rw [hx, hy]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt P (G s) s := by
      intro s hs
      have habs : |s| ≤ |t| := by
        rcases (Set.mem_uIcc.mp hs) with hs | hs
        · rw [abs_of_nonneg hs.1, abs_of_nonneg (hs.1.trans hs.2)]
          exact hs.2
        · rw [abs_of_nonpos hs.2, abs_of_nonpos (hs.1.trans hs.2)]
          linarith
      have hw := u.weak_derivatives (firstIndex k)
        (translatedTest (s • EuclideanSpace.single k 1) (hshift s habs) φ)
      change (∫ x in outer.carrier, value u x * coordinateDerivative (firstIndex k)
        (fun y => translatedTest (s • EuclideanSpace.single k 1) (hshift s habs) φ y) x) =
        (-1 : ℂ) ^ (firstIndex k).degree *
          (∫ x in outer.carrier, gradient u k x * translatedTest (s • EuclideanSpace.single k 1) (hshift s habs) φ x) at hw
      simp only [coordinateDerivative, first_dirs, first_degree, pow_one] at hw
      have hleft : (∫ x, zeroExtension (value u) x *
          coordinateDerivativeList [k] (fun y => φ (y - s • EuclideanSpace.single k 1)) x) =
          -G s := by
        rw [global_shift_pair (value u) _ (hshift s habs) φ [k],
          shifted_integral (value u) _ (hshift s habs) φ [k], hw]
        have hg := shifted_integral (gradient u k) _ (hshift s habs) φ []
        simp only [coordinateDerivativeList] at hg
        rw [← hg, neg_one_mul, ← hGeq]
      have hd0 := translated_test_hasDerivAt (value u) φ k s
      have he : (∫ x, -(zeroExtension (value u) x *
          coordinateDerivativeList [k] (fun y => φ y) (x - s • EuclideanSpace.single k 1))) = G s := by
        rw [integral_neg]
        simp_rw [← derivative_translate [k] (fun y => φ y) (s • EuclideanSpace.single k 1)]
        rw [hleft, neg_neg]
      exact he ▸ hd0
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hG.intervalIntegrable 0 t)
    have he (s : ℝ) (hs : |s| ≤ |t|) : P s =
        ∫ x in inner.carrier, zeroExtension (value u) (x + s • EuclideanSpace.single k 1) * φ x := by
      exact global_shift_pair (value u) _ (hshift s hs) φ []
    rw [he t le_rfl, he 0 (by simpa using abs_nonneg t)] at hFTC
    rw [testPairing_eq_integral, segmentAverage_testPairing]
    have hleft : (∫ x in inner.carrier, differenceClass inner (value u) k t x * φ x) =
        (t : ℂ)⁻¹ * ((∫ x in inner.carrier,
          zeroExtension (value u) (x + t • EuclideanSpace.single k 1) * φ x) -
          ∫ x in inner.carrier, zeroExtension (value u) (x + 0 • EuclideanSpace.single k 1) * φ x) := by
      have hi := shift_pair_integrable inner (value u) (t • EuclideanSpace.single k 1) φ []
      have h0 := shift_pair_integrable inner (value u) 0 φ []
      simp only [coordinateDerivativeList] at hi h0
      simp only [zero_smul]
      rw [← integral_sub hi h0, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [differenceClass_ae inner (value u) k t] with x hx
      rw [hx]
      simp only [differenceQuotient, add_zero]
      ring
    rw [hleft]
    simp only [zero_smul, add_zero] at hFTC ⊢
    calc
      _ = (t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, G s :=
        congrArg (fun z : ℂ => (t : ℂ)⁻¹ * z) hFTC.symm
      _ = _ := by simp only [hGeq, Complex.real_smul, Complex.ofReal_inv]
  let v := differenceClass inner (value u) k t
  let w := segmentAverage inner (gradient u k) k t
  have hzero := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume.restrict inner.carrier) (f := fun x => v x - w x)
    ((((Lp.memLp v).sub (Lp.memLp w)).locallyIntegrable (by norm_num)).locallyIntegrableOn inner.carrier)
  have htests : ∀ g : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ inner.carrier →
      (∫ x in inner.carrier, g x • (v x - w x)) = 0 := by
    intro g hg hgc hgs
    let φ : TestFunction inner.toOpens ℂ ⊤ :=
      ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp hg,
        by simpa only [Function.comp_def] using hgc.comp_left (g := Complex.ofReal) rfl, by
          change tsupport (fun x => (g x : ℂ)) ⊆ inner.carrier
          have hsupp : tsupport (fun x => (g x : ℂ)) = tsupport g := by
            unfold tsupport
            congr 1
            ext x
            simp
          rw [hsupp]
          exact hgs⟩
    have hp := hpair φ
    rw [testPairing_eq_integral, testPairing_eq_integral] at hp
    have hv := (Lp.memLp v).integrable_mul
      (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)
    have hw := (Lp.memLp w).integrable_mul
      (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)
    change Integrable (fun x => v x * φ x) (volume.restrict inner.carrier) at hv
    change Integrable (fun x => w x * φ x) (volume.restrict inner.carrier) at hw
    have he : (∫ x in inner.carrier, g x • (v x - w x)) =
        (∫ x in inner.carrier, v x * φ x) - ∫ x in inner.carrier, w x * φ x := by
      rw [← integral_sub hv hw]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [Complex.real_smul]
        change (g x : ℂ) * (v x - w x) = v x * (g x : ℂ) - w x * (g x : ℂ)
        ring
    rw [he]
    exact sub_eq_zero.mpr hp
  have hz := hzero htests
  apply Lp.ext
  filter_upwards [hz, ae_restrict_mem (show MeasurableSet inner.carrier from Metric.isOpen_ball.measurableSet)] with x hx hm
  exact sub_eq_zero.mp (hx hm)

theorem localized_difference_quotient {n : ℕ} (inner outer : LocalBall n)
    (hcenter : inner.center = outer.center) (hgap : inner.radius < outer.radius)
    (u : IntegerSobolev outer 1) (k : Fin n) (t : ℝ)
    (ht : t ≠ 0) (hsafe : |t| < outer.radius - inner.radius) :
    ∃ q : IntegerSobolev inner 1,
      (∀ᵐ x ∂volume.restrict inner.carrier,
        value q x = differenceQuotient k t (zeroExtension (value u)) x) ∧
      (∀ j : Fin n, ∀ᵐ x ∂volume.restrict inner.carrier,
        gradient q j x = differenceQuotient k t (zeroExtension (gradient u j)) x) ∧
      ‖value q‖ ≤ ‖gradient u k‖ := by
  have hsub : inner.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hcenter]
    exact Metric.ball_subset_ball hgap.le
  have hshift : ∀ x ∈ inner.carrier,
      x + t • EuclideanSpace.single k 1 ∈ outer.carrier :=
    fun x hx => safe_segment_mem inner outer hcenter k t hsafe hx (le_refl |t|)
  refine ⟨translatedDifferenceSobolev inner outer hsub k t hshift u,
    differenceClass_ae inner (value u) k t,
    fun j => differenceClass_ae inner (gradient u j) k t, ?_⟩
  change ‖differenceClass inner (value u) k t‖ ≤ ‖gradient u k‖
  rw [differenceClass_eq_segmentAverage inner outer hcenter u k t hsafe]
  exact segmentAverage_norm_le inner (gradient u k) k t ht

end DedekindZetaZeroFree.WeakH2

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.HolomorphicFunctions.SmoothFamilies.CompactJetTopology
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.Raw

open MeasureTheory KPContLocalNorm KPContLocalCubeEmbedding

def SmoothPowerSeriesOn {n : ℕ} (B : LocalBall n) (z₀ : ℂ) (ρ : ℝ)
    (coeff : ℕ → Space n → ℂ) (f : ℂ → Space n → ℂ) : Prop :=
  (∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (coeff q) B.carrier) ∧
  (∀ z ∈ Metric.ball z₀ ρ, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier) ∧
  ∀ (K : Set (Space n)), IsCompact K → K ⊆ B.carrier →
    ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → r < ρ → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ r,
        ∀ α : MultiIndex n m, ∀ x : K,
          ‖coordinateDerivative α
              (fun y => (∑ q ∈ Finset.range M, (z - z₀) ^ q * coeff q y) - f z y) x‖ < ε

def SmoothCompactOpenHolomorphicOn {n : ℕ} (B : LocalBall n)
    (f : ℂ → Space n → ℂ) (O : Set ℂ) : Prop :=
  ∀ z₀ ∈ O, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball z₀ ρ ⊆ O ∧
    ∃ coeff : ℕ → Space n → ℂ, SmoothPowerSeriesOn B z₀ ρ coeff f

def JetContinuousOn {n : ℕ} (B : LocalBall n)
    (f : ℂ → Space n → ℂ) (O : Set ℂ) : Prop :=
  ∀ z₀ ∈ O, ∀ K : Set (Space n), IsCompact K → K ⊆ B.carrier →
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ O, dist z z₀ < δ → ∀ α : MultiIndex n m, ∀ x : K,
        ‖coordinateDerivative α (fun y => f z y - f z₀ y) x‖ < ε

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.Raw

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.InteriorPointEvaluation
section






noncomputable section
open MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue

open KPContLocalNorm KPContLocalCubeEmbedding

theorem exists_outer_ball_sobolev_point_bound {n : ℕ} (A T : LocalBall n)
    (hAT : closedCarrier A ⊆ T.carrier) :
    ∃ B : LocalBall n, closedCarrier B ⊆ T.carrier ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ f : Space n → ℂ, ContinuousOn f B.carrier →
          ∀ u : IntegerSobolev B n,
            f =ᵐ[volume.restrict B.carrier]
              (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n n) x) →
            ∀ x ∈ closedCarrier A, ‖f x‖ ≤ C * u.sobolevNorm := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall A.center A.radius).exists_cthickening_subset_open
    Metric.isOpen_ball hAT
  rw [cthickening_closedBall hδ.le A.radius_pos.le] at hsub
  let B : LocalBall n := ⟨A.dimension_pos, A.center, δ + A.radius,
    add_pos hδ A.radius_pos⟩
  have hBT : closedCarrier B ⊆ T.carrier := hsub
  have hAB : closedCarrier A ⊆ B.carrier := by
    apply Metric.closedBall_subset_ball
    dsimp [B]
    linarith
  let embeddingAt (k : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ u : IntegerSobolev B k,
      ∃ (f : Space n → ℂ) (j : CompactJets (closedCarrier A) 0),
        ContDiffOn ℝ (0 : ℕ) f B.carrier ∧
        (f =ᵐ[volume.restrict B.carrier]
          (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)) ∧
        (∀ α : MultiIndex n 0, ∀ x : closedCarrier A,
          j α x = coordinateDerivative α f x) ∧
        jetMaxNorm (isCompact_closedBall A.center A.radius) j ≤ C * u.sobolevNorm ∧
        (∀ g : Space n → ℂ, ContDiffOn ℝ (0 : ℕ) g B.carrier →
          (g =ᵐ[volume.restrict B.carrier]
            (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)) →
          Set.EqOn g f B.carrier)
  have hembedding : embeddingAt (0 + n) := ball_sobolev_embedding A B hAB 0
  have hembedding' : embeddingAt n := (Nat.zero_add n) ▸ hembedding
  obtain ⟨C, hC, hbound⟩ := hembedding'
  refine ⟨B, hBT, C, hC, ?_⟩
  intro f hf u hfu x hx
  obtain ⟨g, j, hg, hgu, hj, hjbound, _⟩ := hbound u
  have hfg : Set.EqOn f g B.carrier :=
    Measure.eqOn_open_of_ae_eq (hfu.trans hgu.symm) Metric.isOpen_ball hf hg.continuousOn
  let : CompactSpace (closedCarrier A) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall A.center A.radius)
  let α : MultiIndex n 0 := ⟨fun _ => 0, by simp⟩
  have hzero : coordinateDerivative α g x = g x := by
    have hnil : (List.finRange n).flatMap (fun _ => ([] : List (Fin n))) = [] :=
      List.flatMap_eq_nil_iff.mpr (by simp)
    simp [coordinateDerivative, MultiIndex.directions, α, hnil, coordinateDerivativeList]
  have heval : j α ⟨x, hx⟩ = f x := by
    rw [hj α ⟨x, hx⟩, hzero, hfg (hAB hx)]
  rw [← heval]
  exact ((ContinuousMap.norm_coe_le_norm (j α) ⟨x, hx⟩).trans
    (norm_le_pi_norm j α)).trans hjbound

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.SmoothFunctions.UniformConcentricCutoffs
section






noncomputable section

namespace DedekindZetaZeroFree.WeakH2.CoerciveDifference

open MeasureTheory KPContLocalNorm

set_option maxHeartbeats 800000 in

theorem uniform_concentric_cutoff (n : ℕ) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R) :
    ∃ G : ℝ, 0 < G ∧ ∀ (inner mid outer : LocalBall n),
      inner.center = outer.center → mid.center = outer.center →
      inner.radius = r → mid.radius = (r + R) / 2 → outer.radius = R →
      ∃ η : TestFunction mid.toOpens ℝ ⊤,
        (∀ x ∈ inner.carrier, η x = 1) ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ (j : Fin n) (x : Space n),
          ‖coordinateDerivativeList [j] (fun y => (η y : ℂ)) x‖ ≤ G) ∧
        Metric.cthickening ((R - r) / 8) (tsupport (fun x => η x)) ⊆ mid.carrier := by
  let s : ℝ := r + (R - r) / 4
  have hrs : r < s := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans hrs
  let b : ContDiffBump (0 : Space n) := ⟨r, s, hr, hrs⟩
  let f : Space n → ℂ := fun x => (b x : ℂ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hfc : HasCompactSupport f :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  obtain ⟨C, hC⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro inner mid outer hic hmc hir hmr hor
  let g : Space n → ℝ := fun x => b (x - outer.center)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hgc : HasCompactSupport g :=
    b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight outer.center)
  have hgs : tsupport g = Metric.closedBall outer.center s := by
    change tsupport ((fun x => b x) ∘ Homeomorph.subRight outer.center) = _
    rw [tsupport_comp_eq_preimage, b.tsupport_eq]
    ext x
    simp [Metric.mem_closedBall, dist_eq_norm, b]
  have hsm : s < mid.radius := by rw [hmr]; dsimp [s]; linarith
  let η : TestFunction mid.toOpens ℝ ⊤ :=
    ⟨g, hg, hgc, by
      change tsupport g ⊆ mid.carrier
      rw [hgs]
      intro x hx
      change dist x mid.center < mid.radius
      rw [hmc]
      exact (Metric.mem_closedBall.mp hx).trans_lt hsm⟩
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    have hx' : dist x outer.center < r := by
      simpa only [LocalBall.carrier, Metric.mem_ball, hic, hir] using hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx'.le
  · intro x
    exact ⟨b.nonneg, b.le_one⟩
  · intro j x
    change ‖fderiv ℝ (fun y => f (y - outer.center)) x
      (EuclideanSpace.single j 1)‖ ≤ max C 1
    simp only [sub_eq_add_neg, fderiv_comp_add_right]
    calc
      ‖fderiv ℝ f (x + -outer.center) (EuclideanSpace.single j 1)‖ ≤
          ‖fderiv ℝ f (x + -outer.center)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f (x + -outer.center)‖ := by
        simp [PiLp.norm_single]
      _ ≤ C := hC _
      _ ≤ max C 1 := le_max_left _ _
  · change Metric.cthickening ((R - r) / 8) (tsupport g) ⊆ mid.carrier
    rw [hgs, cthickening_closedBall (by linarith : 0 ≤ (R - r) / 8) hs.le]
    intro x hx
    change dist x mid.center < mid.radius
    rw [hmc, hmr]
    have hx' := Metric.mem_closedBall.mp hx
    dsimp [s] at hx'
    linarith

end DedekindZetaZeroFree.WeakH2.CoerciveDifference

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.HolomorphicFunctions.SmoothFamilies.ScalarMultiplication
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

open KPContLocalNorm
open scoped NNReal

theorem finite_coordinate_derivative_smooth {n : ℕ} (B : LocalBall n)
    {f : Space n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier)
    (l : List (Fin n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) B.carrier := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const

theorem finite_coordinate_derivative_const_mul {n : ℕ} (l : List (Fin n))
    (c : ℂ) (f : Space n → ℂ) :
    coordinateDerivativeList l (fun y => c * f y) =
      fun y => c * coordinateDerivativeList l f y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [coordinateDerivativeList, ih]
    funext x
    simpa only [Pi.smul_def, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.smul_apply] using
      congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := coordinateDerivativeList l f) c) x)

theorem finite_coordinate_derivative_sum {n : ℕ} (B : LocalBall n)
    {ι : Type*} (s : Finset ι) (f : ι → Space n → ℂ)
    (hf : ∀ j ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f j) B.carrier)
    (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l (fun y => ∑ j ∈ s, f j y))
      (fun y => ∑ j ∈ s, coordinateDerivativeList l (f j) y) B.carrier := by
  induction l with
  | nil => intro x hx; rfl
  | cons i l ih =>
    intro x hx
    have he : coordinateDerivativeList l (fun y => ∑ j ∈ s, f j y) =ᶠ[nhds x]
        (fun y => ∑ j ∈ s, coordinateDerivativeList l (f j) y) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨B.carrier,
        Metric.isOpen_ball.mem_nhds hx, ih⟩
    simp only [coordinateDerivativeList]
    rw [he.fderiv_eq]
    rw [fderiv_fun_sum]
    · simp only [ContinuousLinearMap.sum_apply]
    · intro j hj
      exact ((finite_coordinate_derivative_smooth B (hf j hj) l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

theorem finite_coordinate_derivative_sub {n : ℕ} (B : LocalBall n)
    {f g : Space n → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g B.carrier) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l (fun y => f y - g y))
      (fun y => coordinateDerivativeList l f y - coordinateDerivativeList l g y)
      B.carrier := by
  induction l with
  | nil => intro x hx; rfl
  | cons i l ih =>
    intro x hx
    have he : coordinateDerivativeList l (fun y => f y - g y) =ᶠ[nhds x]
        (fun y => coordinateDerivativeList l f y - coordinateDerivativeList l g y) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨B.carrier,
        Metric.isOpen_ball.mem_nhds hx, ih⟩
    simp only [coordinateDerivativeList]
    rw [he.fderiv_eq, fderiv_fun_sub]
    · simp only [ContinuousLinearMap.sub_apply]
    · exact ((finite_coordinate_derivative_smooth B hf l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    · exact ((finite_coordinate_derivative_smooth B hg l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

theorem cauchy_product_coefficients_smooth {n : ℕ} (B : LocalBall n)
    (a : ℕ → ℂ) (b : ℕ → Space n → ℂ)
    (hb : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (b j) B.carrier) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * b p.2 y) B.carrier := by
  exact ContDiffOn.sum fun p _ => contDiffOn_const.mul (hb p.2)

theorem coordinate_derivative_cauchy_product {n m : ℕ} (B : LocalBall n)
    (a : ℕ → ℂ) (b : ℕ → Space n → ℂ)
    (hb : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (b j) B.carrier)
    (k : ℕ) (α : MultiIndex n m) :
    Set.EqOn
      (coordinateDerivative α
        (fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * b p.2 y))
      (fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        a p.1 * coordinateDerivative α (b p.2) y) B.carrier := by
  intro x hx
  change coordinateDerivativeList α.directions
      (fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * b p.2 y) x = _
  rw [finite_coordinate_derivative_sum B (Finset.HasAntidiagonal.antidiagonal k)
    (fun p y => a p.1 * b p.2 y)
    (fun p _ => contDiffOn_const.mul (hb p.2)) α.directions hx]
  simp only [finite_coordinate_derivative_const_mul, coordinateDerivative]

theorem coordinate_derivative_taylor_remainder {n m : ℕ} (B : LocalBall n)
    (b : ℕ → Space n → ℂ) (hb : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (b j) B.carrier)
    (f : Space n → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier)
    (w : ℂ) (M : ℕ) (α : MultiIndex n m) :
    Set.EqOn
      (coordinateDerivative α (fun y => (∑ j ∈ Finset.range M, w ^ j * b j y) - f y))
      (fun y => (∑ j ∈ Finset.range M, w ^ j * coordinateDerivative α (b j) y) -
        coordinateDerivative α f y) B.carrier := by
  intro x hx
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ j ∈ Finset.range M, w ^ j * b j y) B.carrier :=
    ContDiffOn.sum fun j _ => contDiffOn_const.mul (hb j)
  change coordinateDerivativeList α.directions _ x = _
  rw [finite_coordinate_derivative_sub B hsum hf α.directions hx]
  dsimp only
  rw [finite_coordinate_derivative_sum B (Finset.range M) (fun j y => w ^ j * b j y)
      (fun j _ => contDiffOn_const.mul (hb j)) α.directions hx]
  simp only [finite_coordinate_derivative_const_mul, coordinateDerivative]

theorem smooth_power_series_tail_coefficient_bound {n : ℕ} (B : LocalBall n)
    (z₀ : ℂ) (ρ : ℝ) (b : ℕ → Space n → ℂ) (f : ℂ → Space n → ℂ)
    (hb : Raw.SmoothPowerSeriesOn B z₀ ρ b f)
    (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (htρ : t < ρ) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ α : MultiIndex n m, ∀ x : K,
      t ^ j * ‖coordinateDerivative α (b j) x‖ < 2 := by
  obtain ⟨N, hN⟩ := hb.2.2 K hK hKB m t ht htρ 1 (by norm_num)
  refine ⟨N, ?_⟩
  intro j hj α x
  let z : ℂ := z₀ + (t : ℂ)
  have hzt : z - z₀ = (t : ℂ) := by dsimp [z]; ring
  have hz : z ∈ Metric.closedBall z₀ t := by
    rw [Metric.mem_closedBall, dist_eq_norm, hzt, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht]
  have hzball : z ∈ Metric.ball z₀ ρ := Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt htρ)
  have hbound (M : ℕ) (hM : N ≤ M) :
      ‖(∑ k ∈ Finset.range M, (z - z₀) ^ k * coordinateDerivative α (b k) x) -
          coordinateDerivative α (f z) x‖ < 1 := by
    have he := coordinate_derivative_taylor_remainder B b hb.1 (f z)
      (hb.2.1 z hzball) (z - z₀) M α (hKB x.property)
    have hbound := hN M hM z hz α x
    rw [he] at hbound
    exact hbound
  have hsucc := hbound (j + 1) (hj.trans (Nat.le_succ j))
  have hprev := hbound j hj
  have he : (z - z₀) ^ j * coordinateDerivative α (b j) x =
      ((∑ k ∈ Finset.range (j + 1), (z - z₀) ^ k * coordinateDerivative α (b k) x) -
        coordinateDerivative α (f z) x) -
      ((∑ k ∈ Finset.range j, (z - z₀) ^ k * coordinateDerivative α (b k) x) -
        coordinateDerivative α (f z) x) := by
    rw [Finset.sum_range_succ]
    ring
  have hnorm : ‖(z - z₀) ^ j * coordinateDerivative α (b j) x‖ < 2 := by
    rw [he]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  simpa only [norm_mul, norm_pow, hzt, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht] using hnorm

theorem smooth_power_series_coefficient_bound {n : ℕ} (B : LocalBall n)
    (z₀ : ℂ) (ρ : ℝ) (b : ℕ → Space n → ℂ) (f : ℂ → Space n → ℂ)
    (hb : Raw.SmoothPowerSeriesOn B z₀ ρ b f)
    (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (htρ : t < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ α : MultiIndex n m, ∀ x : K,
      t ^ j * ‖coordinateDerivative α (b j) x‖ ≤ C := by
  obtain ⟨N, hN⟩ := smooth_power_series_tail_coefficient_bound B z₀ ρ b f hb
    K hK hKB m t ht htρ
  let F : Space n → ℝ := fun x => ∑ j ∈ Finset.range N,
    ∑ α : MultiIndex n m, t ^ j * ‖coordinateDerivative α (b j) x‖
  have hF : ContinuousOn F K := by
    apply continuousOn_finsetSum
    intro j hj
    apply continuousOn_finsetSum
    intro α hα
    exact continuousOn_const.mul
      (((finite_coordinate_derivative_smooth B (hb.1 j) α.directions).continuousOn.mono hKB).norm)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨|D| + 3, by positivity, ?_⟩
  intro j α x
  by_cases hj : N ≤ j
  · exact (hN j hj α x).le.trans (by have := abs_nonneg D; linarith)
  · have hterm : t ^ j * ‖coordinateDerivative α (b j) x‖ ≤ F x := by
      calc
        t ^ j * ‖coordinateDerivative α (b j) x‖ ≤
            ∑ β : MultiIndex n m, t ^ j * ‖coordinateDerivative β (b j) x‖ :=
          Finset.single_le_sum
            (fun β _ => mul_nonneg (pow_nonneg ht j)
              (norm_nonneg (coordinateDerivative β (b j) x))) (Finset.mem_univ α)
        _ ≤ F x := by
          dsimp only [F]
          exact Finset.single_le_sum
            (fun k _ => Finset.sum_nonneg fun β _ =>
              mul_nonneg (pow_nonneg ht k) (norm_nonneg (coordinateDerivative β (b k) x)))
            (Finset.mem_range.mpr (Nat.lt_of_not_ge hj))
    exact hterm.trans ((le_abs_self (F x)).trans
      ((hD x x.property).trans ((le_abs_self D).trans (by linarith))))

theorem uniform_cauchy_product_of_majorants {X : Type*}
    (a b : ℕ → X → ℂ) (u v : ℕ → ℝ)
    (hu : Summable u) (hv : Summable v)
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (ha : ∀ j x, ‖a j x‖ ≤ u j) (hb : ∀ j x, ‖b j x‖ ≤ v j) :
    TendstoUniformly
      (fun N x => ∑ j ∈ Finset.range N,
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, a p.1 x * b p.2 x)
      (fun x => (∑' j, a j x) * ∑' j, b j x) Filter.atTop := by
  have hmajor : Summable (fun j =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, u p.1 * v p.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul
      (hu.mul_of_nonneg hv hu0 hv0)
  have hbound : ∀ j x,
      ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, a p.1 x * b p.2 x‖ ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, u p.1 * v p.2 := by
    intro j x
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [norm_mul]
    exact mul_le_mul (ha p.1 x) (hb p.2 x) (norm_nonneg _) (hu0 p.1)
  have hconv := tendstoUniformly_tsum_nat hmajor hbound
  have heq : (fun x => ∑' j,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, a p.1 x * b p.2 x) =
      (fun x => (∑' j, a j x) * ∑' j, b j x) := by
    funext x
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hu.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ha j x))
      (hv.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hb j x))).symm
  rw [heq] at hconv
  exact hconv

theorem smooth_series_jet_majorant {n : ℕ} (B : LocalBall n)
    (z₀ : ℂ) (ρ : ℝ) (b : ℕ → Space n → ℂ) (f : ℂ → Space n → ℂ)
    (hb : Raw.SmoothPowerSeriesOn B z₀ ρ b f)
    (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (m : ℕ) (r : ℝ) (hr : 0 ≤ r) (hrρ : r < ρ) :
    ∃ v : ℕ → ℝ, Summable v ∧ (∀ j, 0 ≤ v j) ∧
      ∀ j z, z ∈ Metric.closedBall z₀ r → ∀ α : MultiIndex n m, ∀ x : K,
        ‖(z - z₀) ^ j * coordinateDerivative α (b j) x‖ ≤ v j := by
  obtain ⟨t, hrt, htρ⟩ := exists_between hrρ
  have ht : 0 < t := hr.trans_lt hrt
  obtain ⟨C, hC, hbound⟩ := smooth_power_series_coefficient_bound B z₀ ρ b f hb
    K hK hKB m t ht.le htρ
  refine ⟨fun j => C * (r / t) ^ j,
    (summable_geometric_of_lt_one (div_nonneg hr ht.le)
      ((div_lt_one ht).mpr hrt)).mul_left C,
    fun j => mul_nonneg hC.le (pow_nonneg (div_nonneg hr ht.le) j), ?_⟩
  intro j z hz α x
  have hz' : ‖z - z₀‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
  rw [norm_mul, norm_pow]
  calc
    ‖z - z₀‖ ^ j * ‖coordinateDerivative α (b j) x‖ ≤
        r ^ j * ‖coordinateDerivative α (b j) x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz' j) (norm_nonneg _)
    _ = (r / t) ^ j * (t ^ j * ‖coordinateDerivative α (b j) x‖) := by
      rw [div_pow]; field_simp
    _ ≤ (r / t) ^ j * C := mul_le_mul_of_nonneg_left (hbound j α x)
      (pow_nonneg (div_nonneg hr ht.le) j)
    _ = C * (r / t) ^ j := mul_comm _ _

theorem smooth_series_jet_tsum {n m : ℕ} (B : LocalBall n)
    (z₀ : ℂ) (ρ : ℝ) (b : ℕ → Space n → ℂ) (f : ℂ → Space n → ℂ)
    (hb : Raw.SmoothPowerSeriesOn B z₀ ρ b f)
    (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (r : ℝ) (hr : 0 ≤ r) (hrρ : r < ρ) (z : ℂ) (hz : z ∈ Metric.closedBall z₀ r)
    (α : MultiIndex n m) (x : K)
    (hs : Summable (fun j => (z - z₀) ^ j * coordinateDerivative α (b j) x)) :
    (∑' j, (z - z₀) ^ j * coordinateDerivative α (b j) x) =
      coordinateDerivative α (f z) x := by
  have hzball := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrρ)
  have hc : Filter.Tendsto
      (fun M => ∑ j ∈ Finset.range M, (z - z₀) ^ j * coordinateDerivative α (b j) x)
      Filter.atTop (nhds (coordinateDerivative α (f z) x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hb.2.2 K hK hKB m r hr hrρ ε hε
    apply Filter.eventually_atTop.mpr
    refine ⟨N, fun M hM => ?_⟩
    rw [dist_eq_norm]
    have he := coordinate_derivative_taylor_remainder B b hb.1 (f z)
      (hb.2.1 z hzball) (z - z₀) M α (hKB x.property)
    have hh := hN M hM z hz α x
    rw [he] at hh
    exact hh
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hc

set_option maxHeartbeats 800000 in

theorem scalar_series_majorant (q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ≥0)
    (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesOnBall q p z₀ R)
    (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ j, 0 ≤ u j) ∧
      ∀ j z, z ∈ Metric.closedBall z₀ r → ‖(z - z₀) ^ j * p.coeff j‖ ≤ u j := by
  let r' : ℝ≥0 := ⟨r, hr⟩
  have hradius : (r' : ENNReal) < p.radius :=
    (ENNReal.coe_lt_coe.mpr (show r' < R from hrR)).trans_le hp.r_le
  refine ⟨fun j => ‖p j‖ * r ^ j, p.summable_norm_mul_pow hradius,
    fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hr j), ?_⟩
  intro j z hz
  have hcoeff : ‖p.coeff j‖ ≤ ‖p j‖ := by
    simpa only [FormalMultilinearSeries.coeff, Pi.one_def, norm_one, Finset.prod_const_one,
      mul_one] using (p j).le_opNorm (fun _ => (1 : ℂ))
  have hz' : ‖z - z₀‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' j) hcoeff (norm_nonneg _)
    (pow_nonneg hr j)).trans_eq (mul_comm _ _)

theorem scalar_series_tsum (q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ≥0)
    (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesOnBall q p z₀ R) (z : ℂ) (hz : z ∈ Metric.ball z₀ R) :
    (∑' j, (z - z₀) ^ j * p.coeff j) = q z := by
  have hz' : z - z₀ ∈ Metric.eball 0 (R : ENNReal) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hz
  have hh := (hp.hasSum hz').tsum_eq
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
    add_sub_cancel] using hh

set_option maxHeartbeats 800000 in

theorem smooth_series_scalar_product {n : ℕ} (B : LocalBall n)
    (z₀ : ℂ) (ρ : ℝ) (R : ℝ≥0) (hρR : ρ ≤ R)
    (q : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesOnBall q p z₀ R)
    (b : ℕ → Space n → ℂ) (f : ℂ → Space n → ℂ)
    (hb : Raw.SmoothPowerSeriesOn B z₀ ρ b f) :
    Raw.SmoothPowerSeriesOn B z₀ ρ
      (fun j y => ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j, p.coeff a.1 * b a.2 y)
      (fun z y => q z * f z y) := by
  let c : ℕ → Space n → ℂ := fun j y =>
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j, p.coeff a.1 * b a.2 y
  have hc : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (c j) B.carrier :=
    cauchy_product_coefficients_smooth B p.coeff b hb.1
  refine ⟨hc, fun z hz => contDiffOn_const.mul (hb.2.1 z hz), ?_⟩
  intro K hK hKB m r hr hrρ ε hε
  obtain ⟨u, hu, hu0, ha⟩ := scalar_series_majorant q z₀ R p hp r hr (hrρ.trans_le hρR)
  obtain ⟨v, hv, hv0, hbnd⟩ := smooth_series_jet_majorant B z₀ ρ b f hb K hK hKB m r hr hrρ
  let X := Metric.closedBall z₀ r × MultiIndex n m × K
  let A : ℕ → X → ℂ := fun j x => (x.1.val - z₀) ^ j * p.coeff j
  let D : ℕ → X → ℂ := fun j x => (x.1.val - z₀) ^ j * coordinateDerivative x.2.1 (b j) x.2.2
  have hA : ∀ j x, ‖A j x‖ ≤ u j := fun j x => ha j x.1 x.1.property
  have hD : ∀ j x, ‖D j x‖ ≤ v j := fun j x => hbnd j x.1 x.1.property x.2.1 x.2.2
  have hconv := uniform_cauchy_product_of_majorants A D u v hu hv hu0 hv0 hA hD
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hconv ε hε)
  refine ⟨N, ?_⟩
  intro M hM z hz α x
  let t : X := (⟨z, hz⟩, α, x)
  have hest := hN M hM t
  have hzball : z ∈ Metric.ball z₀ ρ := Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt hrρ)
  have hsA : (∑' j, A j t) = q z := scalar_series_tsum q z₀ R p hp z
    (Metric.ball_subset_ball hρR hzball)
  have hsD : (∑' j, D j t) = coordinateDerivative α (f z) x :=
    smooth_series_jet_tsum B z₀ ρ b f hb K hK hKB r hr hrρ z hz α x
      (hv.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hD j t)).of_norm
  have hprod (j : ℕ) :
      (∑ a ∈ Finset.HasAntidiagonal.antidiagonal j, A a.1 t * D a.2 t) =
        (z - z₀) ^ j * coordinateDerivative α (c j) x := by
    rw [coordinate_derivative_cauchy_product B p.coeff b hb.1 j α (hKB x.property)]
    dsimp only [A, D, t]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    rw [← he, pow_add]
    ring
  rw [hsA, hsD] at hest
  have he := coordinate_derivative_taylor_remainder B c hc (fun y => q z * f z y)
    (contDiffOn_const.mul (hb.2.1 z hzball)) (z - z₀) M α (hKB x.property)
  rw [he, coordinateDerivative, finite_coordinate_derivative_const_mul]
  have hsum : (∑ j ∈ Finset.range M, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j,
      A a.1 t * D a.2 t) = ∑ j ∈ Finset.range M,
        (z - z₀) ^ j * coordinateDerivative α (c j) x :=
    Finset.sum_congr rfl (fun j _ => hprod j)
  rw [hsum, dist_eq_norm, norm_sub_rev] at hest
  exact hest

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

end

end
