-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0429
public import DZ436.P0617
public import DZ436.P0560
public import DZ436.P0548
public import DZ436.P0575
public import DZ436.P0479
public import DZ436.P0597
public import DZ436.P0583
public import DZ436.P0613
public import DZ436.P0621
public import DZ436.P0535
public import DZ436.P0599
public import DZ436.P0638
public import DZ436.P0354
public import DZ436.P0472
public import DZ436.P0327
public import DZ436.P0567
public import DZ436.P0595
public import DZ436.P0254

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.LieGroups.RightWordSobolevBounds
section







section

noncomputable section
open MeasureTheory
open scoped Classical
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue.CoordinateSobolevBound
open KPContLocalNorm

private theorem zero_derivative {n k : ℕ} (f : Space n → ℂ) :
    coordinateDerivative (⟨fun _ => 0, by simp⟩ : MultiIndex n k) f = f := by
  have he : ∀ l : List (Fin n), l.flatMap (fun _ => ([] : List (Fin n))) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simpa using ih
  simp [coordinateDerivative, MultiIndex.directions, coordinateDerivativeList, he]

theorem exists_sobolev_bound_of_coordinate_lpNorm {n k : ℕ} (A : LocalBall n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) f A.carrier →
      ∀ hLp : ∀ α : MultiIndex n k,
        MemLp (coordinateDerivative α f) 2 (volume.restrict A.carrier),
      ∀ B : ℝ, 0 ≤ B →
      (∀ α : MultiIndex n k, ‖(hLp α).toLp (coordinateDerivative α f)‖ ≤ B) →
      ∃ u : IntegerSobolev A k,
        f =ᵐ[volume.restrict A.carrier]
          (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) ∧
        u.sobolevNorm ≤ C * B := by
  let C : ℝ := 1 + Real.sqrt (Fintype.card (MultiIndex n k))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro f hf hLp B hB hb
  obtain ⟨u, hu⟩ := smooth_has_integerSobolev_data A f hf hLp
  refine ⟨u, ?_, ?_⟩
  · have hz := (hLp (⟨fun _ => 0, by simp⟩ : MultiIndex n k)).coeFn_toLp
    rw [hu]
    simpa only [zero_derivative] using hz.symm
  · have hn : u.normSq ≤ (Fintype.card (MultiIndex n k) : ℝ) * B ^ 2 := by
      unfold IntegerSobolev.normSq
      calc
        ∑ α : MultiIndex n k, ‖u.derivatives α‖ ^ 2 ≤ ∑ _α : MultiIndex n k, B ^ 2 := by
          apply Finset.sum_le_sum
          intro α _
          rw [hu α]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb α) _
        _ = (Fintype.card (MultiIndex n k) : ℝ) * B ^ 2 := by simp
    have hnorm : u.sobolevNorm ≤ Real.sqrt (Fintype.card (MultiIndex n k)) * B := by
      unfold IntegerSobolev.sobolevNorm
      calc
        Real.sqrt u.normSq ≤ Real.sqrt ((Fintype.card (MultiIndex n k) : ℝ) * B ^ 2) :=
          Real.sqrt_le_sqrt hn
        _ = Real.sqrt (Fintype.card (MultiIndex n k)) * B := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]
    exact hnorm.trans (by dsimp [C]; nlinarith)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue.CoordinateSobolevBound

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical BigOperators
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue.RightWordSobolev
open KPContLocalNorm RightFrame.PullbackWords

private theorem coordinate_as_word {n : ℕ} (l : List (Fin n)) (f : Space n → ℂ) :
    constantDirectionWord (l.map (fun i => EuclideanSpace.single i 1)) f =
      coordinateDerivativeList l f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (fun x => fderiv ℝ
      (constantDirectionWord (l.map (fun i => EuclideanSpace.single i 1)) f) x
        (EuclideanSpace.single i 1)) = _
    rw [ih]
    rfl

private theorem finite_lp_combination {E I : Type*} [MeasurableSpace E] [Fintype I]
    (μ : Measure E) (c : I → E → ℝ) (v : I → E → ℂ)
    (hc : ∀ i, AEStronglyMeasurable (c i) μ)
    (hv : ∀ i, MemLp (v i) 2 μ)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖c i x‖ ≤ b i) :
    ∃ h : MemLp (fun x => ∑ i, c i x • v i x) 2 μ,
      ‖h.toLp (fun x => ∑ i, c i x • v i x)‖ ≤
        ∑ i, b i * ‖(hv i).toLp (v i)‖ := by
  let t := fun i x => c i x • v i x
  have ht (i : I) : MemLp (t i) 2 μ := by
    apply (hv i).of_le_mul (c := b i) ((hc i).smul (hv i).aestronglyMeasurable)
    filter_upwards [hbound i] with x hx
    change ‖c i x • v i x‖ ≤ b i * ‖v i x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg (v i x))
  have hn (i : I) : ‖(ht i).toLp (t i)‖ ≤ b i * ‖(hv i).toLp (v i)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(ht i).coeFn_toLp, (hv i).coeFn_toLp, hbound i] with x hx hy hz
    rw [hx, hy]
    exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hsum : MemLp (fun x => ∑ i, t i x) 2 μ := memLp_finsetSum _ (fun i _ => ht i)
  refine ⟨hsum, ?_⟩
  have heq : hsum.toLp (fun x => ∑ i, t i x) = ∑ i, (ht i).toLp (t i) := by
    apply Lp.ext
    filter_upwards [hsum.coeFn_toLp, Lp.coeFn_fun_finsetSum (Finset.univ) (fun i => (ht i).toLp (t i)),
      ae_all_iff.mpr (fun i => (ht i).coeFn_toLp)] with x hx hy hz
    rw [hx, hy]
    change (∑ i, t i x) = ∑ i, ((ht i).toLp (t i)) x
    exact Finset.sum_congr rfl (fun i _ => (hz i).symm)
  rw [heq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hn i))

theorem exists_finite_frame_word_sobolev_bound {n k : ℕ} {B : Type*} [Fintype B]
    (U : Set (Space n)) (hU : IsOpen U)
    (fields : B → Space n → Space n)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ (Space n), ∀ b, e b = fields b x)
    (A : LocalBall n) (hA : Metric.closedBall A.center A.radius ⊆ U) :
    ∃ S : Finset (List B), (∀ w ∈ S, w.length ≤ k) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) f U →
        ∀ hLp : ∀ w ∈ S, MemLp (directionalWord fields w f) 2 (volume.restrict A.carrier),
        ∀ M : ℝ, 0 ≤ M →
        (∀ w (hw : w ∈ S), ‖(hLp w hw).toLp (directionalWord fields w f)‖ ≤ M) →
        ∃ u : IntegerSobolev A k,
          f =ᵐ[volume.restrict A.carrier]
            (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) ∧
          u.sobolevNorm ≤ C * M := by
  classical
  have hsub : A.carrier ⊆ U := Metric.ball_subset_closedBall.trans hA
  have htransport (α : MultiIndex n k) := transport U U hU hU fields hfields hframe
    id contDiffOn_id (fun x hx => hx) (α.directions.map (fun i => EuclideanSpace.single i 1))
  choose N c w hc hw he using htransport
  have hclosed : IsCompact (Metric.closedBall A.center A.radius) := isCompact_closedBall _ _
  choose b hb using fun (α : MultiIndex n k) (i : Fin (N α)) =>
    hclosed.exists_bound_of_continuousOn ((hc α i).continuousOn.mono hA)
  let J := Σ α : MultiIndex n k, Fin (N α)
  let S : Finset (List B) := Finset.univ.image (fun p : J => w p.1 p.2)
  have hmem (α : MultiIndex n k) (i : Fin (N α)) : w α i ∈ S :=
    Finset.mem_image.mpr ⟨⟨α, i⟩, Finset.mem_univ _, rfl⟩
  let b' := fun α i => max (b α i) 0
  let D : ℝ := 1 + ∑ α : MultiIndex n k, ∑ i : Fin (N α), b' α i
  have hD : 0 < D := by dsimp [D, b']; positivity
  obtain ⟨C, hC, hSob⟩ := CoordinateSobolevBound.exists_sobolev_bound_of_coordinate_lpNorm (k := k) A
  refine ⟨S, ?_, C * D, mul_pos hC hD, ?_⟩
  · intro r hr
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr
    exact (hw p.1 p.2).trans (by
      rw [List.length_map]
      have hh : p.1.directions.length = p.1.degree := by
        simp [MultiIndex.directions, MultiIndex.degree, List.length_flatMap,
          List.finRange, List.sum_ofFn, Function.comp_def]
      rw [hh]
      exact p.1.property)
  intro f hf hLp M hM hm
  have hcLp (α : MultiIndex n k) :
      ∃ h : MemLp (coordinateDerivative α f) 2 (volume.restrict A.carrier),
        ‖h.toLp (coordinateDerivative α f)‖ ≤ D * M := by
    have heq : coordinateDerivative α f =ᵐ[volume.restrict A.carrier]
        (fun x => ∑ i : Fin (N α), c α i x • directionalWord fields (w α i) f x) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hh := he α f hf x (hsub hx)
      simpa only [Function.comp_id, id_eq, coordinate_as_word, coordinateDerivative] using hh
    obtain ⟨hh, hhn⟩ := finite_lp_combination (volume.restrict A.carrier) (c α)
      (fun i => directionalWord fields (w α i) f)
      (fun i => ((hc α i).continuousOn.mono hsub).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      (fun i => hLp (w α i) (hmem α i)) (b' α)
      (fun i => le_max_right _ _) (fun i => by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        exact (hb α i x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _))
    have hh' : MemLp (coordinateDerivative α f) 2 (volume.restrict A.carrier) := hh.ae_eq heq.symm
    refine ⟨hh', ?_⟩
    have hclass : hh'.toLp (coordinateDerivative α f) =
        hh.toLp (fun x => ∑ i : Fin (N α), c α i x • directionalWord fields (w α i) f x) := by
      apply Lp.ext
      exact hh'.coeFn_toLp.trans (heq.trans hh.coeFn_toLp.symm)
    rw [hclass]
    calc
      _ ≤ ∑ i : Fin (N α), b' α i * ‖(hLp (w α i) (hmem α i)).toLp (directionalWord fields (w α i) f)‖ := hhn
      _ ≤ ∑ i : Fin (N α), b' α i * M := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hm (w α i) (hmem α i)) (le_max_right _ _))
      _ = (∑ i : Fin (N α), b' α i) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ D * M := mul_le_mul_of_nonneg_right (by
        have hh := Finset.single_le_sum (s := Finset.univ)
          (f := fun β : MultiIndex n k => ∑ i : Fin (N β), b' β i)
          (fun β _ => Finset.sum_nonneg (fun i _ => le_max_right _ _)) (Finset.mem_univ α)
        dsimp [D]; linarith) hM
  choose hCoord hnorm using hcLp
  obtain ⟨u, hu, hn⟩ := hSob f (hf.mono hsub) hCoord (D * M) (mul_nonneg hD.le hM) hnorm
  exact ⟨u, hu, hn.trans_eq (by ring)⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue.RightWordSobolev

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical NumberField BigOperators
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue.GroupChartSobolev
open KPContLocalNorm KPContActualSphericalRightFieldIdentification

private theorem rightWord_eq_directional {n b : ℕ}
    (fields : Fin b → Space n → Space n) (w : List (Fin b)) (f : Space n → ℂ) :
    KPContRightJets.rightWord fields w f = RightFrame.PullbackWords.directionalWord fields w f := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [KPContRightJets.rightWord, RightFrame.PullbackWords.directionalWord, ih]

theorem exists_actual_group_chart_word_sobolev_bound
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
    {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
    {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
    (chart : GroupChart F ζ hζ U R P H) (A : LocalBall (groupDimension F))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chart.T.carrier) (k : ℕ) :
    ∃ S : Finset (List (Fin (groupDimension F))), (∀ w ∈ S, w.length ≤ k) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (chart.groupLift x)) chart.T.carrier →
        ∀ hLp : ∀ w ∈ S, MemLp (fun x => actualRightWord F ζ hζ w f (chart.groupLift x))
          2 (volume.restrict A.carrier),
        ∀ M : ℝ, 0 ≤ M →
        (∀ w (hw : w ∈ S),
          ‖(hLp w hw).toLp (fun x => actualRightWord F ζ hζ w f (chart.groupLift x))‖ ≤ M) →
        ∃ u : IntegerSobolev A k,
          (fun x => f (chart.groupLift x)) =ᵐ[volume.restrict A.carrier]
            (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex (groupDimension F) k) x) ∧
          u.sobolevNorm ≤ C * M := by
  obtain ⟨S, hS, C, hC, hb⟩ := RightWordSobolev.exists_finite_frame_word_sobolev_bound
    chart.T.carrier Metric.isOpen_ball chart.fields chart.fields_smooth_actual
    (KPSpatialExponentialPullback.group_chart_fields_basis chart) A hA
  refine ⟨S, hS, C, hC, ?_⟩
  intro f hf hLp M hM hm
  have heq (w : List (Fin (groupDimension F))) :
      (fun x => actualRightWord F ζ hζ w f (chart.groupLift x)) =ᵐ[volume.restrict A.carrier]
        RightFrame.PullbackWords.directionalWord chart.fields w (fun x => f (chart.groupLift x)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hxT := hA (Metric.ball_subset_closedBall hx)
    exact (chart.identification.right_iteration f hf w x hxT).trans
      (congrFun (rightWord_eq_directional chart.fields w _) x)
  have hd (w : List (Fin (groupDimension F))) (hw : w ∈ S) :
      MemLp (RightFrame.PullbackWords.directionalWord chart.fields w (fun x => f (chart.groupLift x)))
        2 (volume.restrict A.carrier) := (hLp w hw).ae_eq (heq w)
  apply hb (fun x => f (chart.groupLift x)) hf hd M hM
  intro w hw
  have he : (hd w hw).toLp (RightFrame.PullbackWords.directionalWord chart.fields w
      (fun x => f (chart.groupLift x))) =
        (hLp w hw).toLp (fun x => actualRightWord F ζ hζ w f (chart.groupLift x)) := by
    apply Lp.ext
    exact (hd w hw).coeFn_toLp.trans ((heq w).symm.trans (hLp w hw).coeFn_toLp.symm)
  rw [he]
  exact hm w hw

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue.GroupChartSobolev

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.CompactPointwiseBounds
section










noncomputable section
open MeasureTheory Topology
open scoped Classical NumberField ENNReal
namespace DedekindZetaZeroFree.FourierContinuation.ResidualOutputSobolev
open KPContActualSphericalRightFieldIdentification KPMsGreenFlux KPContLocalNorm
open KPContLocalCubeEmbedding KPMsClearedTruncationL2.NativeWordBridge
open KPGlobalResidualConstruction.CanonicalWholeCoreNative.NativeWordInverse.ActualInverseValue
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
local notation "q" => KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
local notation "X" => KPSmoothLocalQuotientCharts.X F ζ hζ
def quotientWord (w : List (Fin (groupDimension F))) (f : X → ℂ) : X → ℂ :=
  KPSmoothActualFlowData.wordDerivative F ζ hζ (w.map (wordIndexEquiv F)) f

theorem quotientWord_lift (w : List (Fin (groupDimension F))) (f : X → ℂ)
    (g : Cover F ζ hζ) :
    quotientWord w f (q g) = actualRightWord F ζ hζ w (fun g => f (q g)) g :=
  (actualRightWord_eq_wordDerivative F ζ hζ w f g).symm

theorem quotientWord_level (f : X → ℂ)
    (hf : ∀ (v : U.toOpenSubgroup) (g : Cover F ζ hζ), f (q (g*v.val.val)) = f (q g))
    (w : List (Fin (groupDimension F))) :
    ∀ (v : U.toOpenSubgroup) (g : Cover F ζ hζ),
      quotientWord w f (q (g*v.val.val)) = quotientWord w f (q g) := by
  intro v g
  rw [quotientWord_lift,quotientWord_lift]
  exact ResidueContinuity.ScalarSourceJointContinuity.actual_word_right_level (fun g => f (q g))
    (fun g u => hf u g) w g v

theorem exists_original_ball_l2_bound
    (chart : GroupChart F ζ hζ U R P H) (A : LocalBall (groupDimension F))
    (hAT : closedCarrier A ⊆ chart.T.carrier) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℂ, MemLp f 2 R.quotientHaar →
      (∀ (v : U.toOpenSubgroup) (g : Cover F ζ hζ), f (q (g*v.val.val)) = f (q g)) →
      MemLp (fun x => f (q (chart.groupLift x))) 2 (volume.restrict A.carrier) ∧
      lpNorm (fun x => f (q (chart.groupLift x))) 2 (volume.restrict A.carrier) ≤
        C * lpNorm f 2 R.quotientHaar := by
  obtain ⟨C,hC,hb⟩ := exists_original_chart_l2_bound chart (closedCarrier A)
    (isCompact_closedBall _ _) hAT
  refine ⟨C,hC,?_⟩
  intro f hf hl
  obtain ⟨hLp,hn⟩ := hb f hf hl
  have hμ : volume.restrict A.carrier ≤ volume.restrict (closedCarrier A) :=
    Measure.restrict_mono Metric.ball_subset_closedBall le_rfl
  refine ⟨hLp.mono_measure hμ,?_⟩
  exact (ENNReal.toReal_mono hLp.eLpNorm_ne_top
    (eLpNorm_mono_measure (p := 2) _ hμ)).trans hn

theorem exists_original_compact_point_bound
    (chart : GroupChart F ζ hζ U R P H) (A : LocalBall (groupDimension F))
    (hAT : closedCarrier A ⊆ chart.T.carrier) :
    ∃ W : Finset (List (Fin (groupDimension F))),
      (∀ w ∈ W, w.length ≤ groupDimension F) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (q (chart.groupLift x))) chart.T.carrier →
        (∀ (v : U.toOpenSubgroup) (g : Cover F ζ hζ), f (q (g*v.val.val)) = f (q g)) →
        (∀ w ∈ W, MemLp (quotientWord w f) 2 R.quotientHaar) →
        ∀ M : ℝ, 0 ≤ M →
          (∀ w ∈ W, lpNorm (quotientWord w f) 2 R.quotientHaar ≤ M) →
          ∀ x ∈ closedCarrier A, ‖f (q (chart.groupLift x))‖ ≤ C*M := by
  obtain ⟨B,hBT,E,hE,hev⟩ := exists_outer_ball_sobolev_point_bound A chart.T hAT
  obtain ⟨W,hW,C,hC,hsob⟩ :=
    GroupChartSobolev.exists_actual_group_chart_word_sobolev_bound chart B hBT (groupDimension F)
  obtain ⟨D,hD,htube⟩ := exists_original_ball_l2_bound chart B hBT
  refine ⟨W,hW,E*C*D,by positivity,?_⟩
  intro f hs hl hp M hM hm
  have hlocal (w) (hw : w ∈ W) :=
    htube (quotientWord w f) (hp w hw) (quotientWord_level f hl w)
  have hLp (w) (hw : w ∈ W) :
      MemLp (fun x => actualRightWord F ζ hζ w (fun g => f (q g)) (chart.groupLift x))
        2 (volume.restrict B.carrier) := by
    simpa only [quotientWord_lift] using (hlocal w hw).1
  obtain ⟨u,hu,hn⟩ := hsob (fun g => f (q g)) hs hLp (D*M) (mul_nonneg hD.le hM) (by
    intro w hw
    rw [Lp.norm_toLp]
    have hb := (hlocal w hw).2.trans (mul_le_mul_of_nonneg_left (hm w hw) hD.le)
    simpa only [quotientWord_lift, lpNorm] using hb)
  intro x hx
  have hc : ContinuousOn (fun x => f (q (chart.groupLift x))) B.carrier :=
    hs.continuousOn.mono (fun y hy => hBT (Metric.ball_subset_closedBall hy))
  exact (hev _ hc u hu x hx).trans ((mul_le_mul_of_nonneg_left hn hE.le).trans_eq (by ring))

end DedekindZetaZeroFree.FourierContinuation.ResidualOutputSobolev

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SmoothChartsAndCompactBounds
section








noncomputable section
open MeasureTheory Topology
open scoped Classical NumberField ENNReal
namespace DedekindZetaZeroFree.FourierContinuation.ResidualOutputSobolev
open KPContActualSphericalRightFieldIdentification KPMsGreenFlux KPContLocalNorm
open KPContLocalCubeEmbedding KPGlobalResidualConstruction
open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
open LocalQuotientCharts.ExponentialHaarFrame
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
local notation "q" => KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
local notation "X" => KPSmoothLocalQuotientCharts.X F ζ hζ
theorem smooth_group_chart (f : Cover F ζ hζ → ℂ) (hf : Smooth F ζ hζ f)
    (chart : GroupChart F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (chart.groupLift x)) chart.T.carrier := by
  let g := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ chart.groupCenter *
    chart.finiteRepresentative
  have hsm := (hf.2 g).comp ((coordinateReindex F).contDiff.comp (groupCoordinates F).contDiff)
  apply hsm.contDiffOn.congr
  intro x hx
  unfold GroupChart.groupLift
  rw [chart.exponential.exponential_formula (groupCoordinates F x)
    (chart.closure_source ⟨x,subset_closure hx,rfl⟩)]
  rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
    ← actual_exponential_coordinate_reindex]
  have hc := ActualScalarCasimirTransport.insertion_commutes_finiteRepresentative F ζ hζ
    (KPSmoothActualFlowData.exponential F ((coordinateReindex F) (groupCoordinates F x)))
    chart.finiteRepresentative
  change _ = f (g * _)
  dsimp [g]
  rw [mul_assoc,hc.eq,← mul_assoc]

theorem exists_original_compact_bound (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K : Set (Cover F ζ hζ)) (hK : IsCompact K) :
    ∃ W : Finset (List (Fin (groupDimension F))),
      (∀ w ∈ W, w.length ≤ groupDimension F) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℂ,
        Smooth F ζ hζ (fun g => f (q g)) →
        (∀ (v : U.toOpenSubgroup) (g : Cover F ζ hζ), f (q (g*v.val.val)) = f (q g)) →
        (∀ w ∈ W, MemLp (quotientWord w f) 2 R.quotientHaar) →
        ∀ M : ℝ, 0 ≤ M →
          (∀ w ∈ W, lpNorm (quotientWord w f) 2 R.quotientHaar ≤ M) →
          ∀ g ∈ K, ‖f (q g)‖ ≤ C*M := by
  choose D hD using chart_at_point F ζ hζ U R P H
  have hb (g : Cover F ζ hζ) : ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (0 : Space (groupDimension F)) r ⊆ (D g).T.carrier :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Metric.isOpen_ball.mem_nhds (D g).zero_mem)
  choose r hr hsub using hb
  let A (g : Cover F ζ hζ) : LocalBall (groupDimension F) :=
    ⟨(D g).T.dimension_pos,0,r g,hr g⟩
  have hAT (g) : closedCarrier (A g) ⊆ (D g).T.carrier := hsub g
  have hnhds (g) : (D g).piece (closedCarrier (A g)) ∈ 𝓝 g := by
    simpa only [hD g, closedCarrier, A] using (D g).piece_nhds _ (Metric.closedBall_mem_nhds _ (hr g)) (hAT g)
  obtain ⟨S,_,hcover⟩ := hK.elim_nhds_subcover
    (fun g => (D g).piece (closedCarrier (A g))) (fun g _ => hnhds g)
  choose W hW C hC hbound using fun g => exists_original_compact_point_bound (D g) (A g) (hAT g)
  refine ⟨S.biUnion W,?_,(∑ g ∈ S,C g)+1,?_,?_⟩
  · intro w hw
    obtain ⟨g,hg,hwg⟩ := Finset.mem_biUnion.mp hw
    exact hW g w hwg
  · have : 0 ≤ ∑ g ∈ S,C g := Finset.sum_nonneg (fun g _ => (hC g).le)
    linarith
  intro f hf hl hp M hM hm g hg
  obtain ⟨a,ha,hga⟩ := Set.mem_iUnion₂.mp (hcover hg)
  obtain ⟨x,hx,u,hgu⟩ := hga
  have hmem (w) (hw : w ∈ W a) : w ∈ S.biUnion W := Finset.mem_biUnion.mpr ⟨a,ha,hw⟩
  have ht := hbound a f (smooth_group_chart _ hf _) hl
    (fun w hw => hp w (hmem w hw)) M hM (fun w hw => hm w (hmem w hw)) x hx
  have hCa : C a ≤ (∑ a ∈ S,C a)+1 := by
    have hs := Finset.single_le_sum (fun a _ => (hC a).le) ha
    linarith
  rw [hgu,hl u]
  exact ht.trans (mul_le_mul_of_nonneg_right hCa hM)
theorem raw_smooth_green (f : Cover F ζ hζ → ℂ)
    (hf : KPLiteralRaw.Smooth F ζ hζ f) : Smooth F ζ hζ f :=
  ⟨hf.1,fun g => RawWordKFinite.expLift_smooth f hf.2.1 g⟩

theorem exists_original_compact_bound_raw (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K : Set (Cover F ζ hζ)) (hK : IsCompact K) :
    ∃ W : Finset (List (Fin (groupDimension F))),
      (∀ w ∈ W, w.length ≤ groupDimension F) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℂ,
        KPLiteralRaw.Smooth F ζ hζ (fun g => f (q g)) →
        (∀ (v : U.toOpenSubgroup) (g : Cover F ζ hζ), f (q (g*v.val.val)) = f (q g)) →
        (∀ w ∈ W, MemLp (quotientWord w f) 2 R.quotientHaar) →
        ∀ M : ℝ, 0 ≤ M →
          (∀ w ∈ W, lpNorm (quotientWord w f) 2 R.quotientHaar ≤ M) →
          ∀ g ∈ K, ‖f (q g)‖ ≤ C*M := by
  obtain ⟨W,hW,C,hC,hb⟩ := exists_original_compact_bound U R P H K hK
  exact ⟨W,hW,C,hC,fun f hf => hb f (raw_smooth_green _ hf)⟩
end DedekindZetaZeroFree.FourierContinuation.ResidualOutputSobolev

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Residual.DifferentialWords
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualQuotientWordsMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualQuotientWordsBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

theorem coreResidueQuotient_word_of_raw (x y : Core)
    (b : List (Fin (groupDimension F)))
    (hx : ∀g, coreResidueQuotient R P C x (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C x g)
    (hy : ∀g, coreResidueQuotient R P C y (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C y g)
    (he : actualRightWord F ζ hζ b (coreResidue R P C x)=coreResidue R P C y) :
    ResidualOutputSobolev.quotientWord b (coreResidueQuotient R P C x)=coreResidueQuotient R P C y := by
  funext q
  induction q using Quotient.inductionOn with
  | h g =>
    change ResidualOutputSobolev.quotientWord b (coreResidueQuotient R P C x)
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=_
    rw [ResidualOutputSobolev.quotientWord_lift]
    rw [show (fun g => coreResidueQuotient R P C x
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))=coreResidue R P C x from funext hx, he]
    exact (hy g).symm

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.ScalarTensorEquivalence
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming productCovariance → productCovariance
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation → tensorEvaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation_covariant → tensorEvaluation_covariant
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation_smooth → tensorEvaluation_smooth
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming fiberEvaluation → fiberEvaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming scalarization → scalarization
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming coordinates_scaled → coordinates_scaled
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming scalarization_injective → scalarization_injective
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming scalarization_polarized_borel → scalarization_polarized_borel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming scalarization_smooth → scalarization_smooth
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming scalarization_recovery → scalarization_recovery
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming deltaHalf_ne_zero → deltaHalf_ne_zero
open _root_.DedekindZetaZeroFree.NativeScalarFiniteSamplingGeneration renaming functionTensorEquiv → functionTensorEquiv
open _root_.DedekindZetaZeroFree.NativeScalarFiniteSamplingGeneration renaming functionTensorEquiv_formula → functionTensorEquiv_formula
open _root_.DedekindZetaZeroFree.NativeScalarFiniteSamplingGeneration renaming actualTensorSections → actualTensorSections
open _root_.DedekindZetaZeroFree.NativeScalarFiniteSamplingGeneration renaming actualTensorSections_bijective → actualTensorSections_bijective
open _root_.DedekindZetaZeroFree.NativeScalarFiniteSamplingGeneration renaming productSections → productSections
open _root_.DedekindZetaZeroFree.KPLocalStoneVonNeumann renaming inducedCosetEquiv → inducedCosetEquiv
local notation "Coordinates" => KPLiteralTensor.KernelAndHCRange.PointwiseKernel.tensorEvaluation

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

 abbrev Torus (q : S) := KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val
 abbrev Polar (q : S) := (M q.val).polarization.L.comap
  (M q.val).heisenberg.π
 abbrev Cosets (q : S) := Torus F ζ hζ S q ⧸ Polar F ζ hζ M S q
local instance (q : S) : Finite (Cosets F ζ hζ M S q) := inferInstance
local instance (q : S) : Fintype (Cosets F ζ hζ M S q) := Fintype.ofFinite _

 def representative (q : S) : Cosets F ζ hζ M S q → Torus F ζ hζ S q :=
  Function.surjInv (QuotientGroup.mk'_surjective (Polar F ζ hζ M S q))

 theorem representative_coset (q : S) (c : Cosets F ζ hζ M S q) :
    QuotientGroup.mk (representative F ζ hζ M S q c) = c :=
  Function.surjInv_eq (QuotientGroup.mk'_surjective (Polar F ζ hζ M S q)) c

 def polarPart (q : S) (t : Torus F ζ hζ S q) : Polar F ζ hζ M S q :=
  ⟨t * (representative F ζ hζ M S q (QuotientGroup.mk t))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (Polar F ζ hζ M S q) (_ * _⁻¹) = 1
    rw [map_mul, map_inv]
    change QuotientGroup.mk t * (QuotientGroup.mk
      (representative F ζ hζ M S q (QuotientGroup.mk t)))⁻¹ = 1
    rw [representative_coset, mul_inv_cancel]⟩

private theorem polarPart_representative (q : S) (t : Torus F ζ hζ S q) :
    (polarPart F ζ hζ M S q t : Torus F ζ hζ S q) *
      representative F ζ hζ M S q (QuotientGroup.mk t) = t := by
  dsimp [polarPart]
  simp

 def fiberCosets (q : S) : Fiber F ζ hζ M S q ≃ₗ[ℂ]
    (Cosets F ζ hζ M S q → ℂ) :=
  inducedCosetEquiv (Polar F ζ hζ M S q) (M q.val).polarization.ωL.toMonoidHom

private theorem fiberCosets_apply (q : S) (v : Fiber F ζ hζ M S q)
    (c : Cosets F ζ hζ M S q) :
    fiberCosets F ζ hζ M S q v c =
      fiberEvaluation F ζ hζ M S q (representative F ζ hζ M S q c) v := rfl

 def tensorFiberCosets : ProductFiber F ζ hζ M S ≃ₗ[ℂ]
    ((∀ q : S, Cosets F ζ hζ M S q) → ℂ) :=
  (PiTensorProduct.congr (fiberCosets F ζ hζ M S)).trans
    (functionTensorEquiv.trans (LinearEquiv.piCongrRight fun _ =>
      (PiTensorProduct.constantBaseRingEquiv S ℂ).toLinearEquiv))

private theorem tensorFiberCosets_apply (v : ProductFiber F ζ hζ M S)
    (c : ∀ q : S, Cosets F ζ hζ M S q) :
    tensorFiberCosets F ζ hζ M S v c =
      Coordinates (fun q => fiberEvaluation F ζ hζ M S q
        (representative F ζ hζ M S q (c q))) v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    simp only [map_smul]
    change a * _ = a * _
    congr 1
    simp only [tensorFiberCosets, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
      functionTensorEquiv_formula, PiTensorProduct.map_tprod,
      LinearEquiv.piCongrRight_apply,
      LinearMap.proj_apply, fiberCosets_apply,
      KPLiteralTensor.KernelAndHCRange.PointwiseKernel.tensorEvaluation,
      PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    exact PiTensorProduct.constantBaseRingEquiv_tprod _
  | add v w hv hw => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hv hw

private theorem coordinates_polarPart (v : ProductFiber F ζ hζ M S)
    (t : ∀ q : S, Torus F ζ hζ S q) :
    Coordinates (fun q => fiberEvaluation F ζ hζ M S q (t q)) v =
      (∏ q, ((M q.val).polarization.ωL (polarPart F ζ hζ M S q (t q)) : ℂ)) *
        tensorFiberCosets F ζ hζ M S v (fun q => QuotientGroup.mk (t q)) := by
  rw [tensorFiberCosets_apply]
  have h (q : S) : fiberEvaluation F ζ hζ M S q (t q) =
      ((M q.val).polarization.ωL (polarPart F ζ hζ M S q (t q)) : ℂ) •
        fiberEvaluation F ζ hζ M S q
          (representative F ζ hζ M S q (QuotientGroup.mk (t q))) := by
    ext u
    change u.val (t q) = _ * u.val _
    conv_lhs => rw [← polarPart_representative F ζ hζ M S q (t q)]
    exact u.property _ _
  simp only [h]
  exact coordinates_scaled F ζ hζ M S _ _ v

open _root_.DedekindZetaZeroFree.KPLocalPrincipalSeries renaming normPower_mul → normPower_mul
open _root_.DedekindZetaZeroFree.KPLocalPrincipalSeries renaming normPower_one → normPower_one

private theorem half_mul (q : S) (b c : (M q.val).borel.B) :
    KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b * c) =
      KPLocalPrincipalSeries.deltaHalf (M q.val).borel b *
        KPLocalPrincipalSeries.deltaHalf (M q.val).borel c := by
  simp only [KPLocalPrincipalSeries.deltaHalf, map_mul, normPower_mul]

private theorem half_one (q : S) :
    KPLocalPrincipalSeries.deltaHalf (M q.val).borel 1 = 1 := by
  simp only [KPLocalPrincipalSeries.deltaHalf, map_one, normPower_one]

 def scalarCovariance : Submodule ℂ (ProductCover F ζ hζ S → ℂ) where
  carrier := { φ | ∀ (b : ∀ q : S, (M q.val).borel.B)
    (hb : ∀ q, (M q.val).heisenberg.π ((M q.val).borel.retract (b q)) ∈
      (M q.val).polarization.L) g,
    φ (fun q => b q * g q) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q) *
        ((M q.val).polarization.ωL
          ⟨(M q.val).borel.retract (b q), hb q⟩ : ℂ)) * φ g }
  zero_mem' := by simp
  add_mem' := by intro f h hf hh b hb g; simp only [Pi.add_apply, hf b hb g, hh b hb g, mul_add]
  smul_mem' := by
    intro c f hf b hb g
    simp only [Pi.smul_apply, smul_eq_mul, hf b hb g]
    ring

 def recoveredCoordinate (φ : ProductCover F ζ hζ S → ℂ)
    (t : ∀ q : S, Torus F ζ hζ S q) (g : ProductCover F ζ hζ S) : ℂ :=
  (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel
    ((M q.val).borel.torus (t q)))⁻¹ *
      φ (fun q => (M q.val).borel.torus (t q) * g q)

 def vectorization : (ProductCover F ζ hζ S → ℂ) →ₗ[ℂ]
    ProductFunctions F ζ hζ M S where
  toFun φ g := (tensorFiberCosets F ζ hζ M S).symm
    (fun c => recoveredCoordinate F ζ hζ M S φ
      (fun q => representative F ζ hζ M S q (c q)) g)
  map_add' φ ψ := by
    funext g
    simp only [Pi.add_apply]
    rw [← map_add]
    congr 1
    funext c
    exact mul_add _ _ _
  map_smul' a φ := by
    funext g
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext c
    change _ * (a * _) = a * (_ * _)
    ring

private theorem recoveredCoordinate_polarPart
    (φ : ProductCover F ζ hζ S → ℂ) (hφ : φ ∈ scalarCovariance F ζ hζ M S)
    (t : ∀ q : S, Torus F ζ hζ S q) (g : ProductCover F ζ hζ S) :
    recoveredCoordinate F ζ hζ M S φ t g =
      (∏ q, ((M q.val).polarization.ωL (polarPart F ζ hζ M S q (t q)) : ℂ)) *
        recoveredCoordinate F ζ hζ M S φ
          (fun q => representative F ζ hζ M S q (QuotientGroup.mk (t q))) g := by
  let a q := polarPart F ζ hζ M S q (t q)
  let r q := representative F ζ hζ M S q (QuotientGroup.mk (t q))
  let b q := (M q.val).borel.torus (a q)
  have hb q : (M q.val).heisenberg.π ((M q.val).borel.retract (b q)) ∈
      (M q.val).polarization.L := by
    rw [(M q.val).borel.retract_torus]
    exact (a q).property
  have he : (fun q => (b q : Cover F ζ hζ S q) *
      ((M q.val).borel.torus (r q) * g q)) =
      (fun q => (M q.val).borel.torus (t q) * g q) := by
    funext q
    dsimp [b]
    rw [← mul_assoc, ← Subgroup.coe_mul, ← map_mul, polarPart_representative]
  have hd : (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel
      ((M q.val).borel.torus (t q))) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q)) *
        (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel
          ((M q.val).borel.torus (r q))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    rw [← half_mul, ← map_mul]
    congr 2
    exact (polarPart_representative F ζ hζ M S q (t q)).symm
  have hc := hφ b hb (fun q => (M q.val).borel.torus (r q) * g q)
  rw [he] at hc
  have hchar : (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q) *
      ((M q.val).polarization.ωL
        ⟨(M q.val).borel.retract (b q), hb q⟩ : ℂ)) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q)) *
        (∏ q, ((M q.val).polarization.ωL (a q) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    congr 3
    apply Subtype.ext
    exact (M q.val).borel.retract_torus _
  unfold recoveredCoordinate
  rw [hc, hd, hchar, mul_inv_rev]
  have hn : (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => deltaHalf_ne_zero F ζ hζ M S q _)
  dsimp only [a, r]
  field_simp

private theorem vectorization_coordinates
    (φ : ProductCover F ζ hζ S → ℂ) (hφ : φ ∈ scalarCovariance F ζ hζ M S)
    (t : ∀ q : S, Torus F ζ hζ S q) (g : ProductCover F ζ hζ S) :
    Coordinates (fun q => fiberEvaluation F ζ hζ M S q (t q))
      (vectorization F ζ hζ M S φ g) = recoveredCoordinate F ζ hζ M S φ t g := by
  rw [coordinates_polarPart, recoveredCoordinate_polarPart F ζ hζ M S φ hφ]
  congr 1
  change (tensorFiberCosets F ζ hζ M S
    ((tensorFiberCosets F ζ hζ M S).symm _)) _ = _
  rw [LinearEquiv.apply_symm_apply]

 theorem scalarization_vectorization
    (φ : ProductCover F ζ hζ S → ℂ) (hφ : φ ∈ scalarCovariance F ζ hζ M S) :
    scalarization F ζ hζ M S (vectorization F ζ hζ M S φ) = φ := by
  funext g
  change Coordinates _ (vectorization F ζ hζ M S φ g) = _
  rw [vectorization_coordinates F ζ hζ M S φ hφ]
  simp [recoveredCoordinate, map_one, half_one]

private theorem recoveredCoordinate_borel
    (φ : ProductCover F ζ hζ S → ℂ) (hφ : φ ∈ scalarCovariance F ζ hζ M S)
    (t : ∀ q : S, Torus F ζ hζ S q)
    (b : ∀ q : S, (M q.val).borel.B) (g : ProductCover F ζ hζ S) :
    recoveredCoordinate F ζ hζ M S φ t (fun q => b q * g q) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q)) *
        recoveredCoordinate F ζ hζ M S φ
          (fun q => t q * (M q.val).borel.retract (b q)) g := by
  let a q := (M q.val).borel.torus (t q)
  let d q := (M q.val).borel.torus
    (t q * (M q.val).borel.retract (b q))
  let c q := a q * b q * (d q)⁻¹
  have hc q : (M q.val).borel.retract (c q) = 1 := by
    simp only [c, a, d, map_mul, map_inv, (M q.val).borel.retract_torus]
    exact mul_inv_cancel _
  have hcp q : (M q.val).heisenberg.π ((M q.val).borel.retract (c q)) ∈
      (M q.val).polarization.L := by rw [hc, map_one]; exact Subgroup.one_mem _
  have hhalf q : KPLocalPrincipalSeries.deltaHalf (M q.val).borel (c q) = 1 := by
    simp only [KPLocalPrincipalSeries.deltaHalf, hc, map_one, normPower_one]
  have hchar q : (M q.val).polarization.ωL
      ⟨(M q.val).borel.retract (c q), hcp q⟩ = 1 := by
    convert map_one (M q.val).polarization.ωL using 1
    exact congrArg _ (Subtype.ext (hc q))
  have hv := hφ c hcp (fun q => d q * g q)
  simp only [hhalf, hchar, Units.val_one, mul_one, Finset.prod_const_one, one_mul] at hv
  have he : (fun q => (c q : Cover F ζ hζ S q) * ((d q : Cover F ζ hζ S q) * g q)) =
      (fun q => (a q : Cover F ζ hζ S q) * ((b q : Cover F ζ hζ S q) * g q)) := by
    funext q
    simp only [c, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [he] at hv
  have hd q : KPLocalPrincipalSeries.deltaHalf (M q.val).borel (d q) =
      KPLocalPrincipalSeries.deltaHalf (M q.val).borel (a q) *
        KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q) := by
    have hh := half_mul F ζ hζ M S q (c q) (d q)
    have heq' : c q * d q = a q * b q := by dsimp only [c]; group
    rw [heq', hhalf, one_mul, half_mul] at hh
    exact hh.symm
  unfold recoveredCoordinate
  change (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (a q))⁻¹ *
      φ (fun q => a q * (b q * g q)) = _
  rw [hv, show (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (d q)) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (a q)) *
        (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q)) by
        simp only [hd, Finset.prod_mul_distrib], mul_inv_rev]
  have hn : (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => deltaHalf_ne_zero F ζ hζ M S q _)
  field_simp
  rfl

open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.PointwiseKernel renaming tensorEvaluation_map → tensorEvaluation_map

private theorem coordinates_inducingAction
    (v : ProductFiber F ζ hζ M S) (t : ∀ q : S, Torus F ζ hζ S q)
    (b : ∀ q : S, (M q.val).borel.B) :
    Coordinates (fun q => fiberEvaluation F ζ hζ M S q (t q))
      (PiTensorProduct.map (fun q => KPLocalPrincipalSeries.inducingAction
        (M q.val).borel (M q.val).polarization .plus 0 (b q)) v) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q)) *
        Coordinates (fun q => fiberEvaluation F ζ hζ M S q
          (t q * (M q.val).borel.retract (b q))) v := by
  rw [tensorEvaluation_map]
  have he : (fun q => (fiberEvaluation F ζ hζ M S q (t q)).comp
      (KPLocalPrincipalSeries.inducingAction (M q.val).borel
        (M q.val).polarization .plus 0 (b q))) =
      fun q => KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q) •
        fiberEvaluation F ζ hζ M S q (t q * (M q.val).borel.retract (b q)) := by
    funext q
    ext u
    change KPLocalPrincipalSeries.inducingScalar (M q.val).borel 0 (b q) *
      u.val (t q * (M q.val).borel.retract (b q)) = _
    simp [KPLocalPrincipalSeries.inducingScalar, KPLocalPrincipalSeries.normPower,
      fiberEvaluation]
  rw [he, coordinates_scaled]

 theorem vectorization_covariant
    (φ : ProductCover F ζ hζ S → ℂ) (hφ : φ ∈ scalarCovariance F ζ hζ M S) :
    vectorization F ζ hζ M S φ ∈ productCovariance F ζ hζ M S := by
  intro b g
  apply sub_eq_zero.mp
  apply KPLiteralTensor.KernelAndHCRange.PointwiseKernel.tensor_evaluations_separate
    (fun q t => fiberEvaluation F ζ hζ M S q t)
  · intro q v hv
    apply Subtype.ext
    funext t
    exact hv t
  · intro t
    rw [map_sub, coordinates_inducingAction,
      vectorization_coordinates F ζ hζ M S φ hφ,
      vectorization_coordinates F ζ hζ M S φ hφ,
      recoveredCoordinate_borel F ζ hζ M S φ hφ, sub_self]

private theorem vectorization_right_stabilizer
    (φ : ProductCover F ζ hζ S → ℂ) (J : OpenSubgroup (ProductCover F ζ hζ S))
    (hJ : ∀ a ∈ J, KPLocalPrincipalSeries.vectorRightTranslation a φ = φ) :
    ∀ a ∈ J, KPLocalPrincipalSeries.vectorRightTranslation a
      (vectorization F ζ hζ M S φ) = vectorization F ζ hζ M S φ := by
  intro a ha
  funext g
  change (tensorFiberCosets F ζ hζ M S).symm _ = (tensorFiberCosets F ζ hζ M S).symm _
  congr 1
  funext c
  unfold recoveredCoordinate
  congr 1
  have he : (fun q => (M q.val).borel.torus
      (representative F ζ hζ M S q (c q)) * (g * a) q) =
      (fun q => (M q.val).borel.torus
        (representative F ζ hζ M S q (c q)) * g q) * a := by
    funext q
    exact (mul_assoc _ _ _).symm
  rw [he]
  exact congrFun (hJ a ha) _

 theorem vectorization_smooth
    (φ : ProductCover F ζ hζ S → ℂ)
    (hφ : SmoothVector KPLocalPrincipalSeries.vectorRightTranslation φ) :
    SmoothVector KPLocalPrincipalSeries.vectorRightTranslation (vectorization F ζ hζ M S φ) := by
  obtain ⟨J, hJ⟩ := hφ
  exact ⟨J, vectorization_right_stabilizer F ζ hζ M S φ J hJ⟩

 theorem vectorization_scalarization
    (f : ProductFunctions F ζ hζ M S) (hf : f ∈ productCovariance F ζ hζ M S) :
    vectorization F ζ hζ M S (scalarization F ζ hζ M S f) = f := by
  apply scalarization_injective F ζ hζ M S
  · exact vectorization_covariant F ζ hζ M S _
      (scalarization_polarized_borel F ζ hζ M S f hf)
  · exact hf
  · exact scalarization_vectorization F ζ hζ M S _
      (scalarization_polarized_borel F ζ hζ M S f hf)

 def scalarSections : Submodule ℂ (ProductCover F ζ hζ S → ℂ) :=
  scalarCovariance F ζ hζ M S ⊓ smoothSubmodule KPLocalPrincipalSeries.vectorRightTranslation

 def scalarTransitivity : productSections F ζ hζ M S ≃ₗ[ℂ]
    scalarSections F ζ hζ M S where
  toFun f := ⟨scalarization F ζ hζ M S f.val,
    scalarization_polarized_borel F ζ hζ M S f.val f.property.1,
    (mem_smoothSubmodule _ _).mpr (scalarization_smooth F ζ hζ M S f.val f.property.2)⟩
  invFun φ := ⟨vectorization F ζ hζ M S φ.val,
    vectorization_covariant F ζ hζ M S φ.val φ.property.1,
    vectorization_smooth F ζ hζ M S φ.val ((mem_smoothSubmodule _ _).mp φ.property.2)⟩
  left_inv f := Subtype.ext (vectorization_scalarization F ζ hζ M S f.val f.property.1)
  right_inv φ := Subtype.ext (scalarization_vectorization F ζ hζ M S φ.val φ.property.1)
  map_add' f h := Subtype.ext (map_add (scalarization F ζ hζ M S) f.val h.val)
  map_smul' a f := Subtype.ext (map_smul (scalarization F ζ hζ M S) a f.val)

local instance (q : S) : AddCommGroup (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusAdd F ζ hζ M (Sum.inr q.val)
local instance (q : S) : Module ℂ (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusModule F ζ hζ M (Sum.inr q.val)

 def scalarTensorEquiv : PiTensorProduct ℂ (Source F ζ hζ M S) ≃ₗ[ℂ]
    scalarSections F ζ hζ M S :=
  (LinearEquiv.ofBijective (actualTensorSections F ζ hζ M S)
    (actualTensorSections_bijective F ζ hζ M S)).trans (scalarTransitivity F ζ hζ M S)

private theorem scalarTensorEquiv_formula
    (x : PiTensorProduct ℂ (Source F ζ hζ M S)) (g : ProductCover F ζ hζ S) :
    (scalarTensorEquiv F ζ hζ M S x).val g =
      scalarization F ζ hζ M S (tensorEvaluation F ζ hζ M S x) g := rfl

private theorem scalarTensorEquiv_surjective
    (φ : ProductCover F ζ hζ S → ℂ) (hφ : φ ∈ scalarCovariance F ζ hζ M S)
    (hs : SmoothVector KPLocalPrincipalSeries.vectorRightTranslation φ) :
    ∃ x : PiTensorProduct ℂ (Source F ζ hζ M S),
      scalarization F ζ hζ M S (tensorEvaluation F ζ hζ M S x) = φ := by
  obtain ⟨x, hx⟩ := (scalarTensorEquiv F ζ hζ M S).surjective
    ⟨φ, hφ, (mem_smoothSubmodule _ _).mpr hs⟩
  exact ⟨x, congrArg Subtype.val hx⟩

open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming scalarization_tensor_slot_action → scalarization_tensor_slot_action
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity renaming scalarization_tensor_pure → scalarization_tensor_pure

 theorem scalarTensorEquiv_pure
    (x : ∀ q : S, Source F ζ hζ M S q) (g : ProductCover F ζ hζ S) :
    (scalarTensorEquiv F ζ hζ M S (PiTensorProduct.tprod ℂ x)).val g =
      ∏ q, ((x q).val (g q)).val 1 :=
  scalarization_tensor_pure F ζ hζ M S x g

private theorem scalarTensorEquiv_slot_action
    (q : S) (a : Cover F ζ hζ S q)
    (x : PiTensorProduct ℂ (Source F ζ hζ M S)) (g : ProductCover F ζ hζ S) :
    (scalarTensorEquiv F ζ hζ M S
      (PiTensorProduct.map (Function.update
        (fun _j => LinearMap.id : ∀ j : S, Source F ζ hζ M S j →ₗ[ℂ] Source F ζ hζ M S j)
        q (KPLocalPrincipalSeries.IPlus (M q.val).borel
          (M q.val).polarization a)) x)).val g =
      (scalarTensorEquiv F ζ hζ M S x).val
        (g * Function.update (fun j : S => (1 : Cover F ζ hζ S j)) q a) :=
  scalarization_tensor_slot_action F ζ hζ M S q a x g

end DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.TensorProducts.MixedTensorGeneration
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.NativeScalarMixedTensorGeneration
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open KPLiteralScalarArchIndependentSlices KPLiteralScalarArchUniformBands
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices renaming harmonicBand_finite → harmonicBand_finite
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices renaming finite_interpolation → finite_interpolation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse renaming scalarSections → scalarSections
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse renaming scalarTensorEquiv → scalarTensorEquiv
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse renaming scalarTensorEquiv_pure → scalarTensorEquiv_pure

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]

def familyTranslate (k : ι → ComplexSU2) :
    (Y → multiPrincipalSeries positiveParameter ι) →ₗ[ℂ]
      (Y → multiPrincipalSeries positiveParameter ι) :=
  LinearMap.pi (fun y => (multiTranslate positiveParameter k).comp (LinearMap.proj y))

def familyOrbit (h : Y → multiPrincipalSeries positiveParameter ι) :
    Submodule ℂ (Y → multiPrincipalSeries positiveParameter ι) :=
  Submodule.span ℂ (Set.range (fun k => familyTranslate k h))

open _root_.DedekindZetaZeroFree.KPLiteralScalarArchUniformBands renaming multiTranslate_mul → multiTranslate_mul
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchUniformBands renaming harmonicBand_mono → harmonicBand_mono

omit [Fintype ι] in
private theorem familyTranslate_mul (k l : ι → ComplexSU2)
    (h : Y → multiPrincipalSeries positiveParameter ι) :
    familyTranslate k (familyTranslate l h) = familyTranslate (k * l) h := by
  funext y
  exact multiTranslate_mul positiveParameter k l (h y)

omit [Fintype ι] in
private theorem familyOrbit_stable (h : Y → multiPrincipalSeries positiveParameter ι)
    (k : ι → ComplexSU2) (v : Y → multiPrincipalSeries positiveParameter ι)
    (hv : v ∈ familyOrbit h) : familyTranslate k v ∈ familyOrbit h := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [familyTranslate_mul]
    exact Submodule.subset_span ⟨k * l, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

theorem familyOrbit_uniform_bands (h : Y → multiPrincipalSeries positiveParameter ι)
    [FiniteDimensional ℂ (familyOrbit h)] (y : Y) (i : ι)
    (a : ι → ComplexGL2) :
    evaluateSlice positiveParameter i a (h y) ∈
      harmonicBand positiveParameter (Module.finrank ℂ (familyOrbit h)) := by
  let L := ((evaluateSlice positiveParameter i a).comp (LinearMap.proj y)).comp
    (familyOrbit h).subtype
  have hinv : IsKInvariant positiveParameter L.range := by
    intro k f hf
    obtain ⟨v, rfl⟩ := hf
    obtain ⟨u, hu⟩ := k.property
    refine ⟨⟨familyTranslate (Function.update (fun _ => 1) i u) v.val,
      familyOrbit_stable h _ v.val v.property⟩, ?_⟩
    change evaluateSlice positiveParameter i a
      (multiTranslate positiveParameter (Function.update (fun _ => 1) i u) (v.val y)) = _
    rw [slice_slot_translate]
    change Matrix.ProjGenLinGroup.mk (complexSU2Embedding u) = k.val at hu
    rw [hu]
    rfl
  have hmem : h ∈ familyOrbit h := by
    have heq : familyTranslate (fun _ => 1) h = h := by
      funext y
      apply Subtype.ext
      funext a
      change (h y).val (fun j => a j * complexSU2Embedding 1) = (h y).val a
      simp
    exact Submodule.subset_span ⟨fun _ => 1, heq⟩
  have hr : evaluateSlice positiveParameter i a (h y) ∈ L.range := ⟨⟨h, hmem⟩, rfl⟩
  exact harmonicBand_mono positiveParameter (LinearMap.finrank_range_le L)
    (invariant_subspace_le_band positiveParameter L.range hinv hr)

 def bandInclusion (N : ℕ) :
    harmonicBand positiveParameter N →ₗ[ℂ] KPLiteralTensor.harmonicPlus :=
  (harmonicBand positiveParameter N).inclusion (by
    apply Finset.sup_le
    intro ℓ _
    exact le_iSup _ ℓ)

def bandTensorEvaluation (N : ℕ) :
    PiTensorProduct ℂ (fun _ : ι => harmonicBand positiveParameter N) →ₗ[ℂ]
      ((ι → ComplexGL2) → ℂ) :=
  plusTensorEvaluation.comp (PiTensorProduct.map (fun _ => bandInclusion N))

omit [DecidableEq ι] in
private theorem bandTensorEvaluation_finite (N : ℕ) :
    Module.Finite ℂ (bandTensorEvaluation (ι := ι) N).range := by
  let : ∀ _ : ι, Module.Finite ℂ (harmonicBand positiveParameter N) :=
    fun _ => harmonicBand_finite _ _
  let : Module.Finite ℂ (PiTensorProduct ℂ (fun _ : ι => harmonicBand positiveParameter N)) :=
    @PiTensorProduct.finite ℂ _ ι _ (fun _ : ι => harmonicBand positiveParameter N)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => harmonicBand_finite _ _)
  exact Module.Finite.range (bandTensorEvaluation N)

theorem family_value_mem_band_range (h : Y → multiPrincipalSeries positiveParameter ι)
    [FiniteDimensional ℂ (familyOrbit h)] (y : Y) :
    (h y).val ∈ (bandTensorEvaluation (Module.finrank ℂ (familyOrbit h))).range := by
  let N := Module.finrank ℂ (familyOrbit h)
  let S : Submodule ℂ (ComplexGL2 → ℂ) := (harmonicBandEvaluation positiveParameter N).range
  let : Module.Finite ℂ (harmonicBand positiveParameter N) := harmonicBand_finite _ _
  have hs : ∀ i a, (fun x => (h y).val (Function.update a i x)) ∈ S := by
    intro i a
    exact ⟨⟨evaluateSlice positiveParameter i a (h y), familyOrbit_uniform_bands h y i a⟩, rfl⟩
  have hp := independent_slices_mem_product_span (fun _ : ι => S) (h y).val hs
  apply (Submodule.span_le.mpr ?_) hp
  rintro _ ⟨f, rfl⟩
  choose b hb using fun i => (f i).property
  refine ⟨PiTensorProduct.tprod ℂ b, ?_⟩
  funext a
  simp only [bandTensorEvaluation, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    plusTensorEvaluation_pure]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (hb i) (a i)

theorem family_finite_interpolation (h : Y → multiPrincipalSeries positiveParameter ι)
    [FiniteDimensional ℂ (familyOrbit h)] :
    ∃ (n : ℕ) (a : Fin n → (ι → ComplexGL2))
      (t : Fin n → PiTensorProduct ℂ (fun _ : ι => KPLiteralTensor.harmonicPlus)),
      ∀ y x, (h y).val x = ∑ j, (h y).val (a j) * plusTensorEvaluation (t j) x := by
  let L := bandTensorEvaluation (ι := ι) (Module.finrank ℂ (familyOrbit h))
  let : Module.Finite ℂ L.range := bandTensorEvaluation_finite _
  obtain ⟨n, a, b, hb⟩ := finite_interpolation L.range
  choose t ht using fun j => (b j).property
  refine ⟨n, a, fun j => PiTensorProduct.map (fun _ => bandInclusion _) (t j), ?_⟩
  intro y x
  have hi := hb ⟨(h y).val, family_value_mem_band_range h y⟩ x
  convert hi using 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact congrFun (ht j) x

section ActualFinitePlaces
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
local instance (q : S) : AddCommGroup (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusAdd F ζ hζ M (Sum.inr q.val)
local instance (q : S) : Module ℂ (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusModule F ζ hζ M (Sum.inr q.val)

def finiteTensorEvaluation : PiTensorProduct ℂ (Source F ζ hζ M S) →ₗ[ℂ]
    (ProductCover F ζ hζ S → ℂ) :=
  (scalarSections F ζ hζ M S).subtype.comp (scalarTensorEquiv F ζ hζ M S).toLinearMap

def mixedTensorEvaluation :
    (PiTensorProduct ℂ (fun _ : ι => KPLiteralTensor.harmonicPlus)) ⊗[ℂ]
      (PiTensorProduct ℂ (Source F ζ hζ M S)) →ₗ[ℂ]
        ((ι → ComplexGL2) → ProductCover F ζ hζ S → ℂ) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v a g => plusTensorEvaluation u a * finiteTensorEvaluation F ζ hζ M S v g
          map_add' := by intro v w; ext a g; simp [mul_add]
          map_smul' := by intro c v; ext a g; simp [mul_left_comm] }
      map_add' := by intro u w; ext v a g; simp [add_mul]
      map_smul' := by intro c u; ext v a g; simp [mul_assoc] }

omit [DecidableEq ι] in
@[simp] theorem mixedTensorEvaluation_tmul
    (u : PiTensorProduct ℂ (fun _ : ι => KPLiteralTensor.harmonicPlus))
    (v : PiTensorProduct ℂ (Source F ζ hζ M S))
    (a : ι → ComplexGL2) (g : ProductCover F ζ hζ S) :
    mixedTensorEvaluation F ζ hζ M S (u ⊗ₜ[ℂ] v) a g =
      plusTensorEvaluation u a * finiteTensorEvaluation F ζ hζ M S v g := rfl

theorem mixed_tensor_exists
    (h : ProductCover F ζ hζ S → multiPrincipalSeries positiveParameter ι)
    [FiniteDimensional ℂ (familyOrbit h)]
    (hfinite : ∀ a : ι → ComplexGL2,
      (fun g => (h g).val a) ∈ scalarSections F ζ hζ M S) :
    ∃ t : (PiTensorProduct ℂ (fun _ : ι => KPLiteralTensor.harmonicPlus)) ⊗[ℂ]
        (PiTensorProduct ℂ (Source F ζ hζ M S)),
      ∀ a g, mixedTensorEvaluation F ζ hζ M S t a g = (h g).val a := by
  obtain ⟨n, a, u, hu⟩ := family_finite_interpolation h
  let v : Fin n → PiTensorProduct ℂ (Source F ζ hζ M S) := fun j =>
    (scalarTensorEquiv F ζ hζ M S).symm ⟨fun g => (h g).val (a j), hfinite (a j)⟩
  have hv (j : Fin n) (g : ProductCover F ζ hζ S) :
      finiteTensorEvaluation F ζ hζ M S (v j) g = (h g).val (a j) := by
    have he := (scalarTensorEquiv F ζ hζ M S).apply_symm_apply
      ⟨fun g => (h g).val (a j), hfinite (a j)⟩
    exact congrArg (fun f : scalarSections F ζ hζ M S => f.val g) he
  refine ⟨∑ j, u j ⊗ₜ[ℂ] v j, ?_⟩
  intro x g
  simp only [map_sum, Finset.sum_apply, mixedTensorEvaluation_tmul, hv]
  simpa only [mul_comm] using (hu g x).symm

abbrev mixedSource : ι ⊕ S → Type :=
  Sum.elim (fun _ => KPLiteralTensor.harmonicPlus) (Source F ζ hζ M S)

local instance (j : ι ⊕ S) : AddCommGroup (mixedSource (ι := ι) F ζ hζ M S j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance
local instance (j : ι ⊕ S) : Module ℂ (mixedSource (ι := ι) F ζ hζ M S j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance

def allSlotEvaluation : PiTensorProduct ℂ (mixedSource (ι := ι) F ζ hζ M S) →ₗ[ℂ]
    ((ι → ComplexGL2) → ProductCover F ζ hζ S → ℂ) :=
  (mixedTensorEvaluation F ζ hζ M S).comp
    (PiTensorProduct.tmulEquivDep ℂ (mixedSource (ι := ι) F ζ hζ M S)).symm.toLinearMap

@[simp] theorem allSlotEvaluation_pure
    (x : ∀ j : ι ⊕ S, mixedSource (ι := ι) F ζ hζ M S j)
    (a : ι → ComplexGL2) (g : ProductCover F ζ hζ S) :
    allSlotEvaluation F ζ hζ M S (PiTensorProduct.tprod ℂ x) a g =
      (∏ i, (x (Sum.inl i)).val (a i)) *
        ∏ q : S, ((x (Sum.inr q)).val (g q)).val 1 := by
  change mixedTensorEvaluation F ζ hζ M S
    ((PiTensorProduct.tmulEquivDep ℂ (mixedSource (ι := ι) F ζ hζ M S)).symm
      (PiTensorProduct.tprod ℂ x)) a g = _
  rw [PiTensorProduct.tmulEquivDep_symm_apply, mixedTensorEvaluation_tmul]
  change plusTensorEvaluation (PiTensorProduct.tprod ℂ
      (fun i : ι => (x (Sum.inl i) : KPLiteralTensor.harmonicPlus))) a *
    finiteTensorEvaluation F ζ hζ M S (PiTensorProduct.tprod ℂ
      (fun q : S => (x (Sum.inr q) : Source F ζ hζ M S q))) g = _
  rw [plusTensorEvaluation_pure]
  congr 1
  exact scalarTensorEquiv_pure F ζ hζ M S (fun q => x (Sum.inr q)) g

theorem allSlotEvaluation_finite_action
    (q : S) (b : Cover F ζ hζ S q)
    (t : PiTensorProduct ℂ (mixedSource (ι := ι) F ζ hζ M S))
    (a : ι → ComplexGL2) (g : ProductCover F ζ hζ S) :
    allSlotEvaluation F ζ hζ M S
      (PiTensorProduct.map (Function.update
        (fun _j => LinearMap.id : ∀ j : ι ⊕ S,
          mixedSource (ι := ι) F ζ hζ M S j →ₗ[ℂ] mixedSource (ι := ι) F ζ hζ M S j)
        (Sum.inr q) (KPLocalPrincipalSeries.IPlus (M q.val).borel
          (M q.val).polarization b)) t) a g =
      allSlotEvaluation F ζ hζ M S t a
        (g * Function.update (fun j : S => (1 : Cover F ζ hζ S j)) q b) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [PiTensorProduct.map_tprod]
    simp only [allSlotEvaluation_pure]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      simp only [Function.update_of_ne (Sum.inl_ne_inr), LinearMap.id_apply]
    · apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = q
      · subst j
        simp only [Function.update_self, Pi.mul_apply]
        rfl
      · have hsum : (Sum.inr j : ι ⊕ S) ≠ Sum.inr q := fun h => hj (Sum.inr.inj h)
        simp only [Function.update_of_ne hsum, LinearMap.id_apply,
          Pi.mul_apply, Function.update_of_ne hj, mul_one]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (· + ·) hx hy

theorem all_slot_tensor_exists
    (h : ProductCover F ζ hζ S → multiPrincipalSeries positiveParameter ι)
    [FiniteDimensional ℂ (familyOrbit h)]
    (hfinite : ∀ a : ι → ComplexGL2,
      (fun g => (h g).val a) ∈ scalarSections F ζ hζ M S) :
    ∃ t : PiTensorProduct ℂ (mixedSource (ι := ι) F ζ hζ M S),
      ∀ a g, allSlotEvaluation F ζ hζ M S t a g = (h g).val a := by
  obtain ⟨t, ht⟩ := mixed_tensor_exists F ζ hζ M S h hfinite
  refine ⟨PiTensorProduct.tmulEquivDep ℂ (mixedSource (ι := ι) F ζ hζ M S) t, ?_⟩
  intro a g
  change mixedTensorEvaluation F ζ hζ M S
    ((PiTensorProduct.tmulEquivDep ℂ (mixedSource (ι := ι) F ζ hζ M S)).symm
      ((PiTensorProduct.tmulEquivDep ℂ (mixedSource (ι := ι) F ζ hζ M S)) t)) a g = _
  rw [LinearEquiv.symm_apply_apply]
  exact ht a g

end ActualFinitePlaces
end DedekindZetaZeroFree.NativeScalarMixedTensorGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.FiniteHarishChandraFamilies
section








noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentFiniteFamily
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCFiniteInsertion
open KPLiteralScalarHCFiniteProduct KPLiteralScalarHCFiniteOutside
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCSliceCharts KPLiteralScalarHCExtraction
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open KPLiteralScalarArchUniformBands KPLiteralScalarArchIndependentSlices
open NativeScalarMixedTensorGeneration CurrentArchFamily
open KPLocalPrincipalSeries
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
variable (K : Subgroup (KPLiteralRaw.G F A.zeta12 A.primitive_zeta12)) (hK : IwasawaCompact F A.zeta12 A.primitive_zeta12 K)
variable (f : Flat F A.zeta12 A.primitive_zeta12 K)
abbrev nativeInducingData : SourceReconstruction.InducingData F ζ hζ :=
  fun q => { C.canonical q with polarization := C.polarization q }

theorem scalar_canonical_borel
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (b : (C.canonical q).borel.B)
    (hb : (C.canonical q).heisenberg.π ((C.canonical q).borel.retract b) ∈ (C.polarization q).L)
    (g : KPLiteralRaw.G F ζ hζ) :
    productHCScalar F ζ hζ K hK P f ((finiteInsertion F ζ hζ q b.val).val * g) =
      deltaHalf (C.canonical q).borel b *
        ((C.polarization q).ωL ⟨(C.canonical q).borel.retract b, hb⟩ : ℂ) *
          productHCScalar F ζ hζ K hK P f g := by
  simpa only [LiteralSource.originalProductScalar_HC A P K hK f] using
    LiteralSource.originalProductScalar_finite_borel A P C (f.val 0) (f.property.1 0) q b hb g
theorem productHCScalar_product_right_level :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
        (j : productInsertionLevel F ζ hζ T J)
        (a : FiniteProductCover F ζ hζ T)
        (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
        (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2),
        productHCScalar F ζ hζ K hK P f
          ((b * finiteProductInsertion F ζ hζ T (a * j.val)).val * archMatrixInsertion F ζ hζ m) =
        productHCScalar F ζ hζ K hK P f
          ((b * finiteProductInsertion F ζ hζ T a).val * archMatrixInsertion F ζ hζ m) := by
  obtain ⟨J, hJ⟩ := productHCScalar_right_level F ζ hζ K hK P f
  refine ⟨J, ?_⟩
  intro T j a b m
  let d := finiteProductInsertion F ζ hζ T j.val
  have hd : d ∈ J.toOpenSubgroup := finiteProductInsertion_mem_level F ζ hζ T J j.val j.property
  have hdc := (archMatrixInsertion_commutes_finite F ζ hζ m d).eq
  have hc := hJ ((b * finiteProductInsertion F ζ hζ T a).val * archMatrixInsertion F ζ hζ m)
    d.val ⟨d, hd, rfl⟩
  change productHCScalar F ζ hζ K hK P f
    ((b.val * (finiteProductInsertion F ζ hζ T (a * j.val)).val) * archMatrixInsertion F ζ hζ m) = _
  rw [map_mul]
  change productHCScalar F ζ hζ K hK P f
    ((b.val * ((finiteProductInsertion F ζ hζ T a).val * d.val)) * archMatrixInsertion F ζ hζ m) = _
  rw [← mul_assoc, mul_assoc, ← hdc, ← mul_assoc]
  exact hc

theorem productHCScalar_product_smooth
    (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    SmoothVector KPLocalPrincipalSeries.vectorRightTranslation
      (fun a : FiniteProductCover F ζ hζ T =>
        productHCScalar F ζ hζ K hK P f
          ((b * finiteProductInsertion F ζ hζ T a).val * archMatrixInsertion F ζ hζ m)) := by
  obtain ⟨J, hJ⟩ := productHCScalar_product_right_level A P K hK f
  refine ⟨productInsertionLevel F ζ hζ T J, ?_⟩
  intro j hj
  funext a
  exact hJ T ⟨j, hj⟩ a b m

variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
def productHCFamily (b : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    FiniteProductCover F ζ hζ T → multiPrincipalSeries positiveParameter (InfinitePlace F) :=
  fun a => positiveHCFamily F ζ hζ K hK P f (b * finiteProductInsertion F ζ hζ T a)

theorem productHCFamily_pin (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (a : FiniteProductCover F ζ hζ T) (m : InfinitePlace F → ComplexGL2) :
    (productHCFamily A P K hK f T b a).val m =
      productHCScalar F ζ hζ K hK P f
        ((b * finiteProductInsertion F ζ hζ T a).val * archMatrixInsertion F ζ hζ m) := rfl

theorem productHCFamily_orbit_finite (b : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Module.Finite ℂ (familyOrbit (productHCFamily A P K hK f T b)) := by
  apply actual_familyOrbit_finite F ζ hζ K hK
    (productHCScalar F ζ hζ K hK P f)
    (productHCScalar_kFinite F ζ hζ K hK P f)
    (fun a : FiniteProductCover F ζ hζ T => (b * finiteProductInsertion F ζ hζ T a).val)
  rfl

theorem productHCFamily_columns_smooth (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (m : InfinitePlace F → ComplexGL2) :
    SmoothVector KPLocalPrincipalSeries.vectorRightTranslation
      (fun a : FiniteProductCover F ζ hζ T => (productHCFamily A P K hK f T b a).val m) :=
  productHCScalar_product_smooth A P K hK f T b m
theorem productHCFamily_slot_borel
    (d : outsideStage F ζ hζ T) (j : T) (b : (C.canonical j.val).borel.B)
    (hb : (C.canonical j.val).heisenberg.π ((C.canonical j.val).borel.retract b) ∈ (C.polarization j.val).L)
    (a : FiniteProductCover F ζ hζ T) (m : InfinitePlace F → ComplexGL2) :
    (productHCFamily A P K hK f T d.val (Function.update a j (b.val * a j))).val m =
      (deltaHalf (C.canonical j.val).borel b *
        ((C.polarization j.val).ωL ⟨(C.canonical j.val).borel.retract b, hb⟩ : ℂ)) *
        (productHCFamily A P K hK f T d.val a).val m := by
  have he : Function.update a j (b.val * a j) = Pi.mulSingle j b.val * a := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    · simp [Function.update_of_ne hi, Pi.mulSingle_eq_of_ne hi]
  rw [productHCFamily_pin, productHCFamily_pin, he, map_mul, finiteProductInsertion_single]
  rw [← mul_assoc, (outsideStage_commute_local F ζ hζ T d j b.val).eq, mul_assoc]
  change productHCScalar F ζ hζ K hK P f
    (((finiteInsertion F ζ hζ j.val b.val).val *
      (d.val * finiteProductInsertion F ζ hζ T a).val) * archMatrixInsertion F ζ hζ m) = _
  rw [mul_assoc]
  exact scalar_canonical_borel A P C K hK f j.val b hb _

private theorem independent_slot_covariance
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    (φ : (∀ i, G i) → ℂ) (b : ∀ i, G i) (c : ι → ℂ)
    (h : ∀ i g, φ (Function.update g i (b i * g i)) = c i * φ g) (g : ∀ i, G i) :
    φ (b * g) = (∏ i, c i) * φ g := by
  have he (s : Finset ι) :
      φ (fun i => if i ∈ s then b i * g i else g i) = (∏ i ∈ s, c i) * φ g := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hf : (fun j => if j ∈ insert i s then b j * g j else g j) =
          Function.update (fun j => if j ∈ s then b j * g j else g j) i (b i * g i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hi]
        · simp [hj]
      rw [hf]
      have hx := h i (fun j => if j ∈ s then b j * g j else g j)
      simp only [ite_eq_right hi] at hx
      rw [hx, ih, Finset.prod_insert hi, mul_assoc]
  change φ (fun i => b i * g i) = _
  simpa using he Finset.univ

theorem productHCFamily_product_borel
    (d : outsideStage F ζ hζ T) (b : ∀ j : T, (C.canonical j.val).borel.B)
    (hb : ∀ j, (C.canonical j.val).heisenberg.π ((C.canonical j.val).borel.retract (b j)) ∈ (C.polarization j.val).L)
    (a : FiniteProductCover F ζ hζ T) (m : InfinitePlace F → ComplexGL2) :
    (productHCFamily A P K hK f T d.val (fun j => (b j).val * a j)).val m =
      (∏ j, deltaHalf (C.canonical j.val).borel (b j) *
        ((C.polarization j.val).ωL ⟨(C.canonical j.val).borel.retract (b j), hb j⟩ : ℂ)) *
          (productHCFamily A P K hK f T d.val a).val m := by
  exact independent_slot_covariance
    (fun a : FiniteProductCover F ζ hζ T => (productHCFamily A P K hK f T d.val a).val m)
    (fun j => (b j).val)
    (fun j => deltaHalf (C.canonical j.val).borel (b j) *
      ((C.polarization j.val).ωL ⟨(C.canonical j.val).borel.retract (b j), hb j⟩ : ℂ))
    (fun j g => productHCFamily_slot_borel A P C K hK f T d j (b j) (hb j) g m) a
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse renaming scalarSections → scalarSections
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse renaming scalarCovariance → scalarCovariance
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductScalarInverse renaming scalarTensorEquiv → scalarTensorEquiv
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover

private theorem productHCFamily_slot_borel_transport
    (d : outsideStage F ζ hζ T) (j : T)
    (R : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ j.val)
    (hR : R = { C.canonical j.val with polarization := C.polarization j.val })
    (b : R.borel.B) (hb : R.heisenberg.π (R.borel.retract b) ∈ R.polarization.L)
    (a : FiniteProductCover F ζ hζ T) (m : InfinitePlace F → ComplexGL2) :
    (productHCFamily A P K hK f T d.val (Function.update a j (b.val * a j))).val m =
      (deltaHalf R.borel b * (R.polarization.ωL ⟨R.borel.retract b, hb⟩ : ℂ)) *
        (productHCFamily A P K hK f T d.val a).val m := by
  cases hR
  exact productHCFamily_slot_borel A P C K hK f T d j b hb a m

theorem productHCFamily_mem_scalarSections
    (d : outsideStage F ζ hζ T) (m : InfinitePlace F → ComplexGL2) :
    (fun a : ProductCover F ζ hζ T =>
      (productHCFamily A P K hK f T d.val a).val m) ∈
        scalarSections F ζ hζ (nativeInducingData A P C) T := by
  refine ⟨?_, (mem_smoothSubmodule _ _).mpr
      (productHCFamily_columns_smooth A P K hK f T d.val m)⟩
  intro b hb a
  exact independent_slot_covariance
    (fun a : FiniteProductCover F ζ hζ T => (productHCFamily A P K hK f T d.val a).val m)
    (fun j => (b j).val)
    (fun j => deltaHalf (nativeInducingData A P C j.val).borel (b j) *
      ((nativeInducingData A P C j.val).polarization.ωL
        ⟨(nativeInducingData A P C j.val).borel.retract (b j), hb j⟩ : ℂ))
    (fun j g => productHCFamily_slot_borel_transport A P C K hK f T d j _
      rfl (b j) (hb j) g m) a

open NativeScalarMixedTensorGeneration
open KPLiteralScalarArchIndependentSlices

theorem productHCFamily_mixed_tensor
    (d : outsideStage F ζ hζ T) :
    ∃ x : (PiTensorProduct ℂ (fun _ : InfinitePlace F => KPLiteralTensor.harmonicPlus)) ⊗[ℂ]
      (PiTensorProduct ℂ (Source F ζ hζ (nativeInducingData A P C) T)),
      ∀ m a, mixedTensorEvaluation F ζ hζ (nativeInducingData A P C) T x m a =
        productHCScalar F ζ hζ K hK P f
          ((d.val * finiteProductInsertion F ζ hζ T a).val * archMatrixInsertion F ζ hζ m) := by
  let := productHCFamily_orbit_finite A P K hK f T d.val
  exact mixed_tensor_exists F ζ hζ (nativeInducingData A P C) T
    (productHCFamily A P K hK f T d.val)
    (productHCFamily_mem_scalarSections A P C K hK f T d)
local instance (j : InfinitePlace F ⊕ T) :
    AddCommGroup (mixedSource F ζ hζ (nativeInducingData A P C) T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusAdd F ζ hζ (nativeInducingData A P C) (Sum.inr q.val)
local instance (j : InfinitePlace F ⊕ T) :
    Module ℂ (mixedSource F ζ hζ (nativeInducingData A P C) T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusModule F ζ hζ (nativeInducingData A P C) (Sum.inr q.val)

theorem productHCFamily_all_slot_tensor
    (d : outsideStage F ζ hζ T) :
    ∃ x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F ζ hζ (nativeInducingData A P C) T),
      ∀ m a, allSlotEvaluation F ζ hζ (nativeInducingData A P C) T x m a =
        productHCScalar F ζ hζ K hK P f
          ((d.val * finiteProductInsertion F ζ hζ T a).val * archMatrixInsertion F ζ hζ m) := by
  let := productHCFamily_orbit_finite A P K hK f T d.val
  exact all_slot_tensor_exists F ζ hζ (nativeInducingData A P C) T
    (productHCFamily A P K hK f T d.val)
    (productHCFamily_mem_scalarSections A P C K hK f T d)

end DedekindZetaZeroFree.FourierContinuation.CurrentFiniteFamily

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.FiniteStageInsertion
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentNativeStage
open NativeScalarMixedTensorGeneration
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => CurrentFiniteFamily.nativeInducingData A P C
local notation "r₀" => LiteralSource.plusReference A P C
local notation "Raw" => KPAdelicCoverRestrictedProduct.RestrictedCover F A.zeta12 A.primitive_zeta12
variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
local instance (j : InfinitePlace F ⊕ T) : AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusAdd F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
local instance (j : InfinitePlace F ⊕ T) : Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusModule F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)

def fullStage (hT : C.exceptional ⊆ T) : RestrictedTensorSimple.Level (LiteralSource.bad A P C) :=
  ⟨Finset.univ.disjSum T, by
    intro v hv
    change v ∈ KPGlobalResidualConstruction.ScalarAbsorption.fullBad (A := InfinitePlace F) C.exceptional at hv
    cases v with
    | inl w => simp
    | inr q =>
      have hq : q ∈ C.exceptional := by
        simpa [KPGlobalResidualConstruction.ScalarAbsorption.fullBad] using hv
      simpa using hT hq⟩

def slotIndex (hT : C.exceptional ⊆ T) : (fullStage A P C T hT).val ≃ InfinitePlace F ⊕ T where
  toFun j := match j with
    | ⟨Sum.inl w, _⟩ => Sum.inl w
    | ⟨Sum.inr q, hq⟩ => Sum.inr ⟨q, by simpa [fullStage] using hq⟩
  invFun j := match j with
    | Sum.inl w => ⟨Sum.inl w, by simp [fullStage]⟩
    | Sum.inr q => ⟨Sum.inr q.val, by simpa [fullStage] using q.property⟩
  left_inv j := by rcases j with ⟨w | q, hj⟩ <;> rfl
  right_inv j := by cases j <;> rfl

 def slotVectorEquiv (hT : C.exceptional ⊆ T) (j : InfinitePlace F ⊕ T) :
    LiteralSource.Plus A P C
      ((slotIndex A P C T hT).symm j).val ≃ₗ[ℂ]
      mixedSource F A.zeta12 A.primitive_zeta12 M T j := by
  cases j with
  | inl w => exact LinearEquiv.refl ℂ _
  | inr q => exact LinearEquiv.refl ℂ _

def nativeStageEquiv (hT : C.exceptional ⊆ T) :
    RestrictedTensorSimple.Stage (LiteralSource.Plus A P C) (fullStage A P C T hT).val ≃ₗ[ℂ]
      PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T) :=
  (PiTensorProduct.reindex ℂ
    (fun j : (fullStage A P C T hT).val => LiteralSource.Plus A P C j.val)
    (slotIndex A P C T hT)).trans (PiTensorProduct.congr (slotVectorEquiv A P C T hT))

def nativeCoreInsertion (hT : C.exceptional ⊆ T) :
    PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T) →ₗ[ℂ]
      RestrictedTensorSimple.Core (LiteralSource.Plus A P C) r₀ (LiteralSource.bad A P C) :=
  (RestrictedTensorSimple.stageInclusion (LiteralSource.Plus A P C) r₀ (LiteralSource.bad A P C) (fullStage A P C T hT)).comp
    (nativeStageEquiv A P C T hT).symm.toLinearMap

def stageComponents (hT : C.exceptional ⊆ T)
    (x : ∀ j : InfinitePlace F ⊕ T, mixedSource F A.zeta12 A.primitive_zeta12 M T j)
    (j : (fullStage A P C T hT).val) : LiteralSource.Plus A P C j.val :=
  match j with
  | ⟨Sum.inl w, _⟩ => x (Sum.inl w)
  | ⟨Sum.inr q, hq⟩ => x (Sum.inr ⟨q, by simpa [fullStage] using hq⟩)

theorem nativeStageEquiv_pure (hT : C.exceptional ⊆ T)
    (x : ∀ j : InfinitePlace F ⊕ T, mixedSource F A.zeta12 A.primitive_zeta12 M T j) :
    nativeStageEquiv A P C T hT
      (PiTensorProduct.tprod ℂ (stageComponents A P C T hT x)) =
        PiTensorProduct.tprod ℂ x := by
  simp only [nativeStageEquiv, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.congr_tprod, Equiv.apply_symm_apply]
  congr 1
  funext j
  cases j <;> rfl

theorem nativeCoreInsertion_pure (hT : C.exceptional ⊆ T)
    (x : ∀ j : InfinitePlace F ⊕ T, mixedSource F A.zeta12 A.primitive_zeta12 M T j) :
    nativeCoreInsertion A P C T hT (PiTensorProduct.tprod ℂ x) =
      RestrictedTensorSimple.stageInclusion (LiteralSource.Plus A P C) r₀ (LiteralSource.bad A P C) (fullStage A P C T hT)
        (PiTensorProduct.tprod ℂ (stageComponents A P C T hT x)) := by
  dsimp only [nativeCoreInsertion, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← nativeStageEquiv_pure A P C T hT x]
  exact congrArg (RestrictedTensorSimple.stageInclusion (LiteralSource.Plus A P C) r₀ (LiteralSource.bad A P C) (fullStage A P C T hT))
    ((nativeStageEquiv A P C T hT).symm_apply_apply _)

end DedekindZetaZeroFree.FourierContinuation.CurrentNativeStage

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.StandardCompactTailEvaluation
section







noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace DedekindZetaZeroFree.FourierContinuation.CurrentTailLevel
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCExtraction
open KPLiteralScalarHCFiniteDecomposition KPGlobalTorusFiniteStagesIdentification
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
variable (K : Subgroup (KPLiteralRaw.G F A.zeta12 A.primitive_zeta12)) (hK : IwasawaCompact F A.zeta12 A.primitive_zeta12 K)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
variable (f : Flat F A.zeta12 A.primitive_zeta12 K)

theorem productHCSection_standard_tail :
    ∃ T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)), C.exceptional ⊆ T ∧
      ∀ (r : RestrictedCover F ζ hζ)
        (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
        (hin : ∀ q ∈ T, KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (r (Sum.inr q)) = 1)
        (hout : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (r (Sum.inr q)) ∈
          pglCompact F ζ hζ (Sum.inr q))
        (g : KPLiteralRaw.G F ζ hζ),
        (productHCSection F ζ hζ K hK P f).val.val
          (g * scalarQuotient F ζ hζ (amalgamation F ζ hζ r)) =
        (productHCSection F ζ hζ K hK P f).val.val g := by
  obtain ⟨J, hJ⟩ := productHCSection_right_level F ζ hζ K hK P f
  obtain ⟨S, hS⟩ := finite_level_contains_standard_compact_tail F ζ hζ J
  let T := S ∪ C.exceptional
  refine ⟨T, Finset.subset_union_right, ?_⟩
  intro r hi hin hout g
  apply hJ
  apply hS r hi
  · intro q hq
    exact hin q (Finset.mem_union_left _ hq)
  · intro q hq
    by_cases hT : q ∈ T
    · rw [hin q hT]; exact Subgroup.one_mem _
    · exact hout q hT

open KPLiteralScalarHCFiniteProduct KPLiteralScalarHCCompactOrbit KPCplxCharacterHaar
open KPLiteralScalarHCSliceCharts

open NativeScalarMixedTensorGeneration CurrentFiniteFamily

open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open scoped TensorProduct
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (j : InfinitePlace F ⊕ T) :
    AddCommGroup (mixedSource F ζ hζ (nativeInducingData A P C) T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusAdd F ζ hζ (nativeInducingData A P C) (Sum.inr q.val)
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (j : InfinitePlace F ⊕ T) :
    Module ℂ (mixedSource F ζ hζ (nativeInducingData A P C) T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusModule F ζ hζ (nativeInducingData A P C) (Sum.inr q.val)

end DedekindZetaZeroFree.FourierContinuation.CurrentTailLevel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RestrictedTensors.VariableSlotOperators
section








noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration TensorActionSource
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (H : ∀ q, LocalImageData R q)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

 theorem stageImageWord_variable_slot
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : s.val, actualLocal R (imageData R P C H) j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (b : List (Fin (groupDimension F))) :
    ∃ (y : ∀ j : s.val, actualLocal R (imageData R P C H) j.val)
      (a : List ComplexGenerator), ∀ v : complexCore,
      stageImageWord R P C H s (b.map StageGenerator.lie)
        (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ v)) =
      PiTensorProduct.tprod ℂ (Function.update y ⟨Sum.inl w,hw⟩ (complexWord a v)) := by
  induction b with
  | nil => exact ⟨x,[],fun _ => rfl⟩
  | cons i b ih =>
    obtain ⟨y,a,ha⟩ := ih
    let q := (actualLieIndexEquiv (F := F) i).1
    let k := (actualLieIndexEquiv (F := F) i).2
    have hq : Sum.inl q ∈ s.val := s.property (by simp [bad, ScalarAbsorption.fullBad])
    let j : s.val := ⟨Sum.inl q,hq⟩
    let j₀ : s.val := ⟨Sum.inl w,hw⟩
    let T := localOperation R (imageData R P C H) (Sum.inl q) [Sum.inr k]
    have hstep (v : complexCore) :
        stageImageWord R P C H s ((i::b).map StageGenerator.lie)
          (PiTensorProduct.tprod ℂ (Function.update x j₀ v)) =
        PiTensorProduct.tprod ℂ (Function.update (Function.update y j₀ (complexWord a v)) j
          (T ((Function.update y j₀ (complexWord a v)) j))) := by
      change tensorSlot j T (stageImageWord R P C H s (b.map StageGenerator.lie)
        (PiTensorProduct.tprod ℂ (Function.update x j₀ v))) = _
      rw [ha, tensorSlot_tprod]
    by_cases hqw : q = w
    · have hj : j = j₀ := Subtype.ext (congrArg Sum.inl hqw)
      refine ⟨y,Sum.inr k :: a,?_⟩
      intro v
      rw [hstep]
      subst q
      simp only [j,j₀] at hj
      cases hqw
      simp only [j,j₀,Function.update_self,Function.update_idem]
      rfl
    · have hj : j ≠ j₀ := fun h => hqw (Sum.inl.inj (congrArg Subtype.val h))
      refine ⟨Function.update y j (T (y j)),a,?_⟩
      intro v
      rw [hstep]
      change PiTensorProduct.tprod ℂ _ = PiTensorProduct.tprod ℂ
        (Function.update (Function.update y j (T (y j))) j₀ (complexWord a v))
      congr 1
      funext z
      by_cases hz : z = j
      · subst z
        simp only [Function.update_self,Function.update_of_ne hj]
      · by_cases hz₀ : z = j₀
        · subst z
          simp only [Function.update_self,Function.update_of_ne (Ne.symm hj)]
        · simp only [Function.update_of_ne hz,Function.update_of_ne hz₀]

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.LieOperatorWords
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration TensorActionSource
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem stageImageQuotient_variable_slot (H : ∀ q, LocalImageData R q)
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : s.val, Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (v : complexCore) :
    stageImageQuotient R P C H s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ (harmonicInverse v))) =
    PiTensorProduct.tprod ℂ (Function.update
      (fun j : s.val => localImageQuotient R P C H j.val (x j)) ⟨Sum.inl w,hw⟩ v) := by
  rw [stageImageQuotient, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = ⟨Sum.inl w,hw⟩
  · subst j
    simp only [Function.update_self]
    apply Subtype.ext
    exact harmonicInverse_pin v
  · simp only [Function.update_of_ne hj]

theorem stageScalarWord_lie (s : RestrictedTensorSimple.Level (bad R.A P C))
    (b : List (Fin (groupDimension F))) (f : Functions R) :
    stageScalarWord R P C s (b.map StageGenerator.lie) f =
      actualRightWord F R.A.zeta12 R.A.primitive_zeta12 b f := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    change actualRight F R.A.zeta12 R.A.primitive_zeta12 i
      (stageScalarWord R P C s (b.map StageGenerator.lie) f) = _
    rw [ih]
    rfl

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

theorem actualStageWord_eq_image
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (b : List (StageGenerator R P C s)) :
    actualStageWord R P C μ hμ s b =
      stageImageWord R P C (actualImageData R P C μ hμ) s b := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    change (actualStageGenerator R P C μ hμ s i).comp
      (actualStageWord R P C μ hμ s b) = _
    rw [ih]
    rfl

include μ hμ in
theorem restrictedSlot_residue_native_word (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : s.val, Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (b : List (Fin (groupDimension F))) :
    ∃ (y : ∀ j : s.val, Plus R.A P C j.val) (a : List ComplexGenerator),
      ∀ v : complexCore,
      actualRightWord F R.A.zeta12 R.A.primitive_zeta12 b
        (coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)) =
      coreResidue R P C (restrictedSlotTensor R.A P C s y w hw (complexWord a v)) := by
  let H := actualImageData R P C μ hμ
  let X := fun j : s.val => localImageQuotient R P C H j.val (x j)
  obtain ⟨Y,a,hY⟩ := stageImageWord_variable_slot R P C H s X w hw b
  let y : ∀ j : s.val, Plus R.A P C j.val := fun j =>
    Classical.choose (localImageQuotient_surjective R P C H j.val (Y j))
  have hy : (fun j : s.val => localImageQuotient R P C H j.val (y j)) = Y := by
    funext j
    exact Classical.choose_spec (localImageQuotient_surjective R P C H j.val (Y j))
  refine ⟨y,a,?_⟩
  intro v
  let u := PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ (harmonicInverse v))
  let u' := PiTensorProduct.tprod ℂ
    (Function.update y ⟨Sum.inl w,hw⟩ (harmonicInverse (complexWord a v)))
  have he : actualStageWord R P C μ hμ s (b.map StageGenerator.lie)
      (sourceStageQuotient R H s.val u) = sourceStageQuotient R H s.val u' := by
    rw [actualStageWord_eq_image]
    change stageImageWord R P C H s (b.map StageGenerator.lie)
      (stageImageQuotient R P C H s u) = stageImageQuotient R P C H s u'
    rw [stageImageQuotient_variable_slot,stageImageQuotient_variable_slot,hy]
    exact hY v
  have hh := actualCoreResidue_stage_word R P C μ hμ N s (b.map StageGenerator.lie)
    (sourceStageQuotient R H s.val u)
  rw [he,actualCoreResidue_source_stage,actualCoreResidue_source_stage,
    stageScalarWord_lie] at hh
  exact hh.symm

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RestrictedTensors.OperatorWordEvaluation
section






noncomputable section
open scoped Classical NumberField TensorProduct NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem restrictedSlot_native_word (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : s.val, Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (b : List (Fin (groupDimension F))) :
    ∃ (y : ∀ j : s.val, Plus R.A P C j.val) (a : List ComplexGenerator),
      (∀ v : complexCore,
        actualRightWord F R.A.zeta12 R.A.primitive_zeta12 b
          (coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)) =
        coreResidue R P C (restrictedSlotTensor R.A P C s y w hw (complexWord a v))) ∧
      ∀ orders : Finset ℕ, ∃ inputOrders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
        ∀ v : complexCore, (orders.sup coreSeminorm) (complexWord a v) ≤
          B * (inputOrders.sup coreSeminorm) v := by
  let μ := fun q : KPFinitePlace F => Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  let : ∀ q, (μ q).IsAddHaarMeasure := fun q => inferInstance
  obtain ⟨y,a,ha⟩ := restrictedSlot_residue_native_word R P C μ
    (fun _ => Measure.addHaarMeasure_self) N s x w hw b
  exact ⟨y,a,ha,complexWord_seminorm_bound a⟩

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.WordL2
section








noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

include N in
theorem restrictedSlot_residue_word_l2
    (D : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (HR : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (HP : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (M : NativeMeasuredSource F ζ hζ HR HP)

    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
    (b : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧ ∀v : complexCore,
      lpNorm (ResidualOutputSobolev.quotientWord b
        (LiteralSource.coreResidueQuotient R P C (restrictedSlotTensor R.A P C s x w hw v)))
        2 HR.quotientHaar ≤ B*(orders.sup coreSeminorm) v := by
  obtain ⟨J₀,os₀,B₀,hB₀,hJ₀,hx⟩ := restrictedSlot_quotient_residue_l2 R N P C D HR HP M  dk s x w hw
  obtain ⟨y,a,ha,hseminorm⟩ := restrictedSlot_native_word R P C N s x w hw b
  obtain ⟨J,os,B,hB,hJ,hy⟩ := restrictedSlot_quotient_residue_l2 R N P C D HR HP M  dk s y w hw
  obtain ⟨orders,Cd,hCd,hc⟩ := hseminorm os
  have hCdpos : 0 < (Cd : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hCd)
  refine ⟨orders,B*Cd,mul_pos hB hCdpos,?_⟩
  intro v
  have he := LiteralSource.coreResidueQuotient_word_of_raw R P C _ _ b
    (hx v).2.1 (hy (HCGeneration.complexWord a v)).2.1 (ha v)
  rw [he]
  exact ((hy (HCGeneration.complexWord a v)).2.2.trans
    (mul_le_mul_of_nonneg_left (hc v) hB.le)).trans_eq (mul_assoc B (Cd:ℝ) _).symm

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.LieDerivatives
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration TensorActionSource
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem restrictedSlot_residue_lie (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : s.val, Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (i : Fin 6) (v : complexCore) :
    actualRight F R.A.zeta12 R.A.primitive_zeta12
      ((actualLieIndexEquiv (F := F)).symm (w,i))
      (coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)) =
    coreResidue R P C
      (restrictedSlotTensor R.A P C s x w hw (NativeComplexHCOperators.operators i v)) := by
  let μ := fun q : KPFinitePlace F => Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  let : ∀ q, (μ q).IsAddHaarMeasure := fun q => inferInstance
  have hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1 :=
    fun _ => Measure.addHaarMeasure_self
  let H := actualImageData R P C μ hμ
  let u := fun v : complexCore => PiTensorProduct.tprod ℂ
    (Function.update x ⟨Sum.inl w,hw⟩ (harmonicInverse v))
  let b : List (StageGenerator R P C s) :=
    [Sum.inr i].map (stageComplexIndex R P C s w)
  have he : actualStageWord R P C μ hμ s b (sourceStageQuotient R H s.val (u v)) =
      sourceStageQuotient R H s.val (u (NativeComplexHCOperators.operators i v)) := by
    rw [actualStageWord_eq_image]
    change stageImageWord R P C H s ([Sum.inr i].map (stageComplexIndex R P C s w))
      (stageImageQuotient R P C H s (u v)) =
      stageImageQuotient R P C H s (u (NativeComplexHCOperators.operators i v))
    rw [stageComplexIndex_word R P C H s w hw,
      stageImageQuotient_variable_slot,stageImageQuotient_variable_slot,tensorSlot_tprod]
    simp only [Function.update_self,Function.update_idem]
    rfl
  have hh := actualCoreResidue_stage_word R P C μ hμ N s b
    (sourceStageQuotient R H s.val (u v))
  rw [he,actualCoreResidue_source_stage,actualCoreResidue_source_stage] at hh
  exact hh.symm

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.CompactResidueBounds
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

include N in
theorem restrictedSlot_residue_compact_bound
    (D : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (HR : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (HP : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (M : NativeMeasuredSource F ζ hζ HR HP)

    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
    (K : Set (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact K) :
    ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧ ∀v : complexCore, ∀g∈K,
      ‖LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g‖ ≤
        B*(orders.sup coreSeminorm) v := by
  obtain ⟨J,os₀,B₀,hB₀,hJ,hx⟩ := restrictedSlot_quotient_residue_l2 R N P C D HR HP M  dk s x w hw
  let U := EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ J
  obtain ⟨W,hW,Cs,hCs,hsob⟩ := ResidualOutputSobolev.exists_original_compact_bound_raw
    U HR HP (nativeFamily F ζ hζ HR HP) K hK
  choose os B hB hb using fun b => restrictedSlot_residue_word_l2 R N P C D HR HP M  dk s x w hw b
  let orders := W.biUnion os
  let Bt : ℝ := (∑b∈W,B b)+1
  have hBt : 0 < Bt := by
    have hn : 0 ≤ ∑b∈W,B b := Finset.sum_nonneg (fun b _ => (hB b).le)
    dsimp [Bt]
    linarith
  refine ⟨orders,Cs*Bt,mul_pos hCs hBt,?_⟩
  intro v g hg
  let f := LiteralSource.coreResidueQuotient R P C (restrictedSlotTensor R.A P C s x w hw v)
  have hpin : (fun g => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
      LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) := funext (hx v).2.1
  have hsmooth : KPLiteralRaw.Smooth F ζ hζ
      (fun g => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) := by
    rw [hpin]
    exact (LiteralSource.coreResidue_raw_automorphic R P C _).1
  have hlevel (u : U.toOpenSubgroup) (a : KPLiteralRaw.G F ζ hζ) :
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (a*u.val.val)) =
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a) := by
    rw [show f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (a*u.val.val)) = _ from (hx v).2.1 _,
      show f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a) = _ from (hx v).2.1 _]
    apply hJ v a u.val.val
    rw [EisensteinSmoothGerms.ScalarSource.level_matching]
    exact ⟨u.val,u.property,rfl⟩
  have hmem (b) (h : b∈W) : MemLp (ResidualOutputSobolev.quotientWord b f) 2 HR.quotientHaar :=
    ((hx v).1 (b.map (KPMsClearedTruncationL2.NativeWordBridge.wordIndexEquiv F))).2
  have hnorm (b) (h : b∈W) : lpNorm (ResidualOutputSobolev.quotientWord b f) 2 HR.quotientHaar ≤
      Bt*(orders.sup coreSeminorm) v := by
    have hsub : os b ⊆ orders := Finset.subset_biUnion_of_mem os h
    have hm : (os b).sup coreSeminorm v ≤ orders.sup coreSeminorm v :=
      (Finset.sup_mono (f:=coreSeminorm) hsub) v
    have hsum : B b ≤ Bt := by
      have hh := Finset.single_le_sum (fun b _ => (hB b).le) h
      dsimp [Bt]
      linarith
    exact (hb b v).trans ((mul_le_mul_of_nonneg_left hm (hB b).le).trans
      (mul_le_mul_of_nonneg_right hsum (apply_nonneg _ _)))
  have hfinal := hsob f hsmooth hlevel hmem (Bt*(orders.sup coreSeminorm) v)
    (mul_nonneg hBt.le (apply_nonneg _ _)) hnorm g hg
  rw [show f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=_ from (hx v).2.1 g] at hfinal
  exact hfinal.trans_eq (mul_assoc Cs Bt _).symm

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.WordCompactBounds
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

include N in
theorem restrictedSlot_residue_word_compact_bound
    (D : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (HR : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (HP : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (M : NativeMeasuredSource F ζ hζ HR HP)

    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
    (b : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (K : Set (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact K) :
    ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧ ∀v : complexCore, ∀g∈K,
      ‖KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ b
        (LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)) g‖ ≤
        B*(orders.sup coreSeminorm) v := by
  obtain ⟨y,a,ha,hseminorm⟩ := restrictedSlot_native_word R P C N s x w hw b
  obtain ⟨os,B,hB,hy⟩ := restrictedSlot_residue_compact_bound R N P C D HR HP M  dk s y w hw K hK
  obtain ⟨orders,Cd,hCd,hc⟩ := hseminorm os
  have hCdpos : 0 < (Cd : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hCd)
  refine ⟨orders,B*Cd,mul_pos hB hCdpos,?_⟩
  intro v g hg
  rw [ha]
  exact ((hy (HCGeneration.complexWord a v) g hg).trans
    (mul_le_mul_of_nonneg_left (hc v) hB.le)).trans_eq (mul_assoc B (Cd:ℝ) _).symm

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.CompactTranslationBounds
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

include N in
theorem restrictedSlot_actual_word_compact_bound

    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
    (b : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (K : Set (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact K) :
    ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧ ∀v : complexCore, ∀g∈K,
      ‖KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ b
        (LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)) g‖ ≤
        B*(orders.sup coreSeminorm) v := by
  letI : T2Space (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨HR,_,_,HP,⟨HH⟩⟩ := kp_ms_fixed_haar_disintegration F ζ hζ
    (Measure.haar : Measure (KPLiteralRaw.G F ζ hζ)) inferInstance
  obtain ⟨M⟩ := exists_native_measured_source F ζ hζ HR HP
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨D,_⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  letI : CompactSpace compactSubgroup := isCompact_iff_compactSpace.mp compactSubgroup_isCompact
  let KD : TopologicalSpace.PositiveCompacts (KPMsGreenFlux.K F) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  let dk := Measure.haarMeasure KD
  letI : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  exact restrictedSlot_residue_word_compact_bound R N P C D HR HP M  dk s x w hw b K hK

include N in
theorem restrictedSlot_actual_compact_bound

    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
    (K : Set (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact K) :
    ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧ ∀v : complexCore, ∀g∈K,
      ‖LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g‖ ≤
        B*(orders.sup coreSeminorm) v := by
  exact restrictedSlot_actual_word_compact_bound R N P C  s x w hw [] K hK
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.OrbitBounds
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open _root_.DedekindZetaZeroFree.TorusChartTransport renaming compact_lift_of_open_surjective → TorusChartTransport.compact_lift_of_open_surjective

include N in
theorem restrictedSlot_actual_orbit_bound

    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
    (g : MomentSources.Group R) :
    ∃orders : Finset ℕ, ∃B : ℝ, 0<B ∧ ∀v : complexCore,
      ∀q : KPAdditiveQuotient F,
      ‖LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g)‖ ≤
        B*(orders.sup coreSeminorm) v := by
  letI : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let p : KPAdeles F → KPAdditiveQuotient F := QuotientAddGroup.mk
  obtain ⟨A,hA,hp⟩ := TorusChartTransport.compact_lift_of_open_surjective p
    QuotientAddGroup.continuous_mk QuotientAddGroup.isOpenMap_coe
    QuotientAddGroup.mk_surjective Set.univ isCompact_univ
  let ng : KPAdeles F → MomentSources.Group R := fun a => KPGlobalTorusFunctionData.N F ζ hζ a*g
  have hn : Continuous ng :=
    (KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ).mul continuous_const
  obtain ⟨orders,B,hB,hbound⟩ := restrictedSlot_actual_compact_bound R N P C  s x w hw
    (ng '' A) (hA.image hn)
  refine ⟨orders,B,hB,?_⟩
  intro v q
  let f := LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)
  have hnorm (q : KPAdditiveQuotient F) :
      ‖f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g)‖ ≤
        B*(orders.sup coreSeminorm) v := by
    have hq : q∈p '' A := by rw [hp]; trivial
    obtain ⟨a,ha,rfl⟩ := hq
    obtain ⟨r,he⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) a
    obtain ⟨t,ht⟩ := r.property
    have hauto := LiteralSource.coreResidue_raw_automorphic R P C (restrictedSlotTensor R.A P C s x w hw v)
    change ‖f (KPGlobalTorusFunctionData.N F ζ hζ
      (Quotient.out (QuotientAddGroup.mk a : KPAdditiveQuotient F))*g)‖ ≤ _
    rw [he,←ht,add_comm,KPGlobalTorusFunctionData.N_add,mul_assoc,
      ←KPLiteralExceptionalResidue.rationalLift_unipotent]
    change ‖LiteralSource.coreResidue R P C _ (_ * _)‖ ≤ _
    rw [hauto.2.1]
    exact hbound v (ng a) ⟨a,ha,rfl⟩
  exact hnorm q
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.ReferenceSectionNormalization
section






noncomputable section
open scoped Classical NumberField
open NumberField ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralScalarCanonicalReferenceComparison
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalGoodSphericalImage

section Local
variable {K : Type*} [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : LocalHeisenbergData H D}

theorem fixed_section_eq_identity_scalar
    (B : LocalBorelData (K := K) (G := G) T) (P : Polarization T) (I : IwasawaData B)
    (h : UnramifiedCompactInducingData B P I)
    (f f₀ : sectionSpace B P .plus 0)
    (hf : f ∈ fixedSubmodule (IPlus B P) I.compact.toOpenSubgroup)
    (hf₀ : f₀ ∈ fixedSubmodule (IPlus B P) I.compact.toOpenSubgroup)
    (h₀ : (f₀.val 1).val 1 = 1) :
    f = (f.val 1).val 1 • f₀ := by
  let : AddCommGroup (sectionSpace B P .plus 0) := Module.addCommMonoidToAddCommGroup ℂ
  let U := fixedSubmodule (V := sectionSpace B P .plus 0)
    (IPlus B P) (I.compact.toOpenSubgroup : Subgroup G)
  obtain ⟨hfinite, hrank⟩ := plus_compact_fixed_line B P I h
  let : Module.Finite ℂ U := hfinite
  have hn : (⟨f₀, hf₀⟩ : U) ≠ 0 := by
    intro he
    have hz : (f₀.val 1).val 1 = 0 := congrArg (fun u : U => (u.val.val 1).val 1) he
    rw [h₀] at hz
    exact one_ne_zero hz
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hrank hn (⟨f, hf⟩ : U)
  have he : c • f₀ = f := congrArg Subtype.val hc
  have hs : c = (f.val 1).val 1 := by
    have hval := congrArg (fun u : sectionSpace B P .plus 0 => (u.val 1).val 1) he
    simpa only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, h₀, mul_one] using hval
  exact he.symm.trans (congrArg (fun c : ℂ => c • f₀) hs)

end Local

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)

end DedekindZetaZeroFree.KPLiteralScalarCanonicalReferenceComparison

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.FixedSliceFactorization
section








noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace DedekindZetaZeroFree.FourierContinuation.CurrentFixedSlices
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
open NativeScalarMixedTensorGeneration KPLiteralScalarHCCompactOrbit
open KPLiteralTensor.KernelAndHCRange.PointwiseKernel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices renaming contraction → contraction
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices renaming contractionMultilinear → contractionMultilinear
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming normalized_reference → normalized_reference

section Contraction
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem evaluation_contraction (q : ι) (l : ∀ i, V i →ₗ[ℂ] ℂ)
    (e : V q →ₗ[ℂ] ℂ) (x : PiTensorProduct ℂ V) :
    tensorEvaluation (Function.update l q e) x = e (contraction q l x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, contraction, PiTensorProduct.lift.tprod,
      tensorEvaluation, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, contractionMultilinear, MultilinearMap.mk'_apply]
    congr 1
    rw [smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [Function.update_self]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  | add x y hx hy => simp only [map_add, hx, hy]
end Contraction

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => CurrentFiniteFamily.nativeInducingData A P C

section Local
variable (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
local notation "B" => (C.canonical q).borel
local notation "L" => C.polarization q
local notation "Section" => sectionSpace B L .plus 0

def localScalar : Section →ₗ[ℂ]
    (KPLocalExceptionalConstruction.ActualCover F A.zeta12 A.primitive_zeta12 q → ℂ) where
  toFun f a := (f.val a).val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localScalar_recovery (f : Section)
    (t : KPLocalExceptionalConstruction.actualTorus F A.zeta12 A.primitive_zeta12 q)
    (g : KPLocalExceptionalConstruction.ActualCover F A.zeta12 A.primitive_zeta12 q) :
    (f.val g).val t = (deltaHalf B ((C.canonical q).borel.torus t))⁻¹ *
      localScalar A P C q f (((C.canonical q).borel.torus t).val * g) := by
  have h := f.property.1 ((C.canonical q).borel.torus t) g
  have hv := congrArg (fun v : InducedModule L => v.val 1) h
  change localScalar A P C q f (((C.canonical q).borel.torus t).val * g) =
    inducingScalar B 0 ((C.canonical q).borel.torus t) *
      (f.val g).val (1 * (C.canonical q).borel.retract ((C.canonical q).borel.torus t)) at hv
  rw [(C.canonical q).borel.retract_torus, one_mul] at hv
  simp only [inducingScalar, normPower, zero_mul, Complex.exp_zero, mul_one] at hv
  rw [hv, inv_mul_cancel_left₀]
  exact Complex.exp_ne_zero _

theorem localScalar_injective : Function.Injective (localScalar A P C q) := by
  intro f g h
  apply Subtype.ext
  funext a
  apply Subtype.ext
  funext t
  rw [localScalar_recovery A P C q, localScalar_recovery A P C q, h]

theorem canonical_fixed_section_factorization (hq : q ∉ C.exceptional)
    (f : Section)
    (hf : ∀ k : (C.canonical q).iwasawa.compact.toOpenSubgroup,
      ∀ a, (f.val (a * k.val)).val 1 = (f.val a).val 1) :
    f = (f.val 1).val 1 • LiteralSource.plusReference A P C (Sum.inr q) := by
  apply KPLiteralScalarCanonicalReferenceComparison.fixed_section_eq_identity_scalar
    B L (C.canonical q).iwasawa (C.unramified q hq)
  · intro k
    apply localScalar_injective A P C q
    funext a
    exact hf k a
  · exact LiteralSource.plusReference_fixed A P C q hq
  · simp only [LiteralSource.plusReference, dite_eq_left hq]
    rw [(normalized_reference A P C q hq).choose_spec.2]
    simp only [KPGlobalTorusFiniteStages.localReference, map_one, Subgroup.one_mem, dite_true]
    change (((C.polarization q).ωL 1 : ℂˣ) : ℂ) = 1
    rw [map_one, Units.val_one]
end Local

theorem finite_plus_scalar_injective (q : KPFinitePlace F)
    (f g : SourceReconstruction.localPlus F A.zeta12 A.primitive_zeta12 M (Sum.inr q))
    (he : ∀ a, (f.val a).val 1 = (g.val a).val 1) : f = g :=
  localScalar_injective A P C q (funext he)

section Tensor
variable (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
local instance (j : InfinitePlace F ⊕ U) :
    AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M U j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusAdd F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
local instance (j : InfinitePlace F ⊕ U) :
    Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M U j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact SourceReconstruction.localPlusModule F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)

def slotEvaluation (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (g : KPLiteralScalarHCFiniteProduct.FiniteProductCover F A.zeta12 A.primitive_zeta12 U)
    (j : InfinitePlace F ⊕ U) : mixedSource F A.zeta12 A.primitive_zeta12 M U j →ₗ[ℂ] ℂ := by
  cases j with
  | inl w => exact { toFun := fun x => x.val (m w), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | inr q => exact { toFun := fun x => (x.val (g q)).val 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem allSlotEvaluation_eq_product
    (x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U))
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (g : KPLiteralScalarHCFiniteProduct.FiniteProductCover F A.zeta12 A.primitive_zeta12 U) :
    allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U x m g =
      tensorEvaluation (slotEvaluation A P C U m g) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, Pi.smul_apply]
    congr 1
    rw [allSlotEvaluation_pure]
    simp only [tensorEvaluation, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Fintype.prod_sum_type]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem allSlotEvaluation_finite_slice
    (x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U))
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (g : KPLiteralScalarHCFiniteProduct.FiniteProductCover F A.zeta12 A.primitive_zeta12 U)
    (q : U) :
    ∃ v : SourceReconstruction.localPlus F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val),
      ∀ a, (v.val a).val 1 =
        allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U x m (Function.update g q a) := by
  refine ⟨contraction (Sum.inr q) (slotEvaluation A P C U m g) x, ?_⟩
  intro a
  rw [allSlotEvaluation_eq_product]
  have hl : slotEvaluation A P C U m (Function.update g q a) =
    Function.update (slotEvaluation A P C U m g) (Sum.inr q)
      (slotEvaluation A P C U m (Function.update g q a) (Sum.inr q)) := by
    funext j
    cases j with
    | inl w => simp [slotEvaluation]
    | inr r =>
      by_cases hr : r = q
      · subst r; simp
      · have hs : (Sum.inr r : InfinitePlace F ⊕ U) ≠ Sum.inr q := fun h => hr (Sum.inr.inj h)
        simp [slotEvaluation, Function.update_of_ne hr, Function.update_of_ne hs]
  rw [hl, evaluation_contraction]
  simp only [slotEvaluation, Function.update_self, LinearMap.coe_mk, AddHom.coe_mk]
end Tensor
end DedekindZetaZeroFree.FourierContinuation.CurrentFixedSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.EvaluationSeparation
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace DedekindZetaZeroFree.FourierContinuation.CurrentReferenceFactorization
open FourierContinuation.CurrentFixedSlices NativeScalarMixedTensorGeneration
open KPLiteralScalarHCFiniteProduct
open KPLiteralTensor.KernelAndHCRange.PointwiseKernel
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
variable (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
local notation "M" => FourierContinuation.CurrentFiniteFamily.nativeInducingData A P C
local notation "Source" => mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U
local notation "Eval" => allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U
local instance (j : InfinitePlace F ⊕ U) : AddCommGroup (Source j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusAdd F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
local instance (j : InfinitePlace F ⊕ U) : Module ℂ (Source j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusModule F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)

theorem allSlotEvaluation_fixed_reference
    (q : U) (hq : q.val ∉ C.exceptional)
    (x : PiTensorProduct ℂ Source)
    (hfix : ∀ (k : (C.canonical q.val).iwasawa.compact.toOpenSubgroup)
      (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
      (a : FiniteProductCover F A.zeta12 A.primitive_zeta12 U),
      Eval x m (Function.update a q (a q * k.val)) = Eval x m a)
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (a : FiniteProductCover F A.zeta12 A.primitive_zeta12 U) :
    Eval x m a = ((FourierContinuation.LiteralSource.plusReference A P C (Sum.inr q.val)).val (a q)).val 1 *
      Eval x m (Function.update a q 1) := by
  obtain ⟨v, hv⟩ := allSlotEvaluation_finite_slice A P C U x m a q
  have hf : ∀ (k : (C.canonical q.val).iwasawa.compact.toOpenSubgroup) b,
      (v.val (b * k.val)).val 1 = (v.val b).val 1 := by
    intro k b
    rw [hv, hv]
    simpa only [Function.update_self, Function.update_idem] using
      (hfix k m (Function.update a q b))
  have he := canonical_fixed_section_factorization A P C q.val hq v hf
  have hval := congrArg (fun w => (w.val (a q)).val 1) he
  change (v.val (a q)).val 1 = (v.val 1).val 1 *
    ((FourierContinuation.LiteralSource.plusReference A P C (Sum.inr q.val)).val (a q)).val 1 at hval
  rw [hv, hv] at hval
  simpa only [Function.update_eq_self, mul_comm] using hval

 abbrev Arguments : InfinitePlace F ⊕ U → Type
  | Sum.inl _ => KPCplxCharacterHaar.ComplexGL2
  | Sum.inr q => KPLocalExceptionalConstruction.ActualCover F A.zeta12 A.primitive_zeta12 q.val

 def detector (j : InfinitePlace F ⊕ U) (a : Arguments A U j) : Source j →ₗ[ℂ] ℂ := by
  cases j with
  | inl w => exact { toFun := fun v => v.val a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | inr q => exact { toFun := fun v => (v.val a).val 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem allSlotEvaluation_injective : Function.Injective (allSlotEvaluation (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U) := by
  intro x y he
  apply sub_eq_zero.mp
  apply tensor_evaluations_separate (detector A P C U)
  · intro j v hv
    cases j with
    | inl w =>
      apply Subtype.ext
      apply Subtype.ext
      funext a
      exact hv a
    | inr q =>
      apply finite_plus_scalar_injective A P C q.val
      intro a
      exact hv a
  · intro a
    let m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun w => a (Sum.inl w)
    let g : FiniteProductCover F A.zeta12 A.primitive_zeta12 U := fun q => a (Sum.inr q)
    have hl : (fun j => detector A P C U j (a j)) = slotEvaluation A P C U m g := by
      funext j
      cases j <;> rfl
    rw [hl, ← allSlotEvaluation_eq_product]
    simp only [map_sub, Pi.sub_apply, he, sub_self]

end DedekindZetaZeroFree.FourierContinuation.CurrentReferenceFactorization

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.HarishChandraTailInvariance
section








noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace DedekindZetaZeroFree.FourierContinuation.CurrentTailFixation
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCExtraction
open KPLiteralScalarHCFiniteInsertion KPLiteralScalarHCFiniteProduct KPLiteralScalarHCCompactOrbit
open NativeScalarMixedTensorGeneration KPLiteralScalarHCSliceCharts
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => FourierContinuation.CurrentFiniteFamily.nativeInducingData A P C
local notation "Raw" => RestrictedCover F A.zeta12 A.primitive_zeta12
variable (K : Subgroup (KPLiteralRaw.G F A.zeta12 A.primitive_zeta12))
variable (hK : IwasawaCompact F A.zeta12 A.primitive_zeta12 K)
variable (f : Flat F A.zeta12 A.primitive_zeta12 K)
variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
variable (hT : C.exceptional ⊆ T) (hbad : ∀ q, Bad F q → q ∈ T)
variable (htail : ∀ (r : RestrictedCover F A.zeta12 A.primitive_zeta12)
    (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
    (hin : ∀ q ∈ T, KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) = 1)
    (hout : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) ∈ pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q))
    (g : KPLiteralRaw.G F A.zeta12 A.primitive_zeta12),
    (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val
      (g * scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r)) =
    (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val g)

include hT hbad htail in

theorem original_HC_added_slot_fixed
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hq : q ∉ T)
    (k : (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (g : KPLiteralRaw.G F A.zeta12 A.primitive_zeta12) :
    productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
      (g * (finiteInsertion F A.zeta12 A.primitive_zeta12 q k.val).val) =
    productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f g := by
  obtain ⟨ht, hc⟩ := C.actual_compact q (fun h => hq (hT h))
  have hk : k.val ∈ (KPLocalExceptionalConstruction.actualGoodCompactSplit F A.zeta12 A.primitive_zeta12 q ht).range := by
    rw [← hc]
    exact k.property
  obtain ⟨k₀, hk₀⟩ := hk
  let a := KPGoodCompactSplitting.kStar F A.zeta12 A.primitive_zeta12 q ht k₀
  let r := localToRestricted F A.zeta12 A.primitive_zeta12 (Sum.inr q) a
  have hquot : KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) a = k.val := hk₀
  have he := htail r (by intro w; simp [r, localToRestricted, RestrictedProduct.coe_mulSingle_apply])
    (by
      intro p hp
      have hn : p ≠ q := by intro h; subst p; exact hq hp
      simp [r, localToRestricted, RestrictedProduct.coe_mulSingle_apply, hn])
    (by
      intro p hp
      by_cases he : p = q
      · subst p
        have hr : r (Sum.inr q) = a := by simp [r, localToRestricted]
        rw [hr, hquot]
        change k.val ∈ (finiteCompact F A.zeta12 A.primitive_zeta12 q).map _
        simp only [finiteCompact, dite_eq_right (fun h => hq (hbad q h))]
        rw [← MonoidHom.range_comp, ← KPLocalExceptionalConstruction.actualGoodCompactSplit, ← hc]
        exact k.property
      · simp [r, localToRestricted, RestrictedProduct.coe_mulSingle_apply, he]) g
  have hi : scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r) =
      (finiteInsertion F A.zeta12 A.primitive_zeta12 q k.val).val := by
    rw [finiteInsertion_value, ← hquot, finiteGroupInsertion_raw]
    rfl
  rw [hi] at he
  exact congrArg (fun v => v.val.val 1) he
local instance (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ U) : AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M U j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusAdd F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
local instance (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ U) : Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M U j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusModule F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
include hT hbad htail in

theorem HC_tensor_added_slot_fixed
    (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U))
    (hx : ∀ m a, allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U x m a =
      productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
        ((finiteProductInsertion F A.zeta12 A.primitive_zeta12 U a).val * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m))
    (q : U) (hq : q.val ∉ T)
    (k : (C.canonical q.val).iwasawa.compact.toOpenSubgroup)
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (a : FiniteProductCover F A.zeta12 A.primitive_zeta12 U) :
    allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U x m (Function.update a q (a q * k.val)) =
    allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U x m a := by
  have ha : Function.update a q (a q * k.val) = a * Pi.mulSingle q k.val := by
    funext j
    by_cases hj : j = q
    · subst j; simp
    · simp [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj]
  rw [ha, hx, hx, map_mul, finiteProductInsertion_single]
  change productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
    (((finiteProductInsertion F A.zeta12 A.primitive_zeta12 U a).val *
       (finiteInsertion F A.zeta12 A.primitive_zeta12 q.val k.val).val) * _) = _
  rw [mul_assoc, ← (archMatrixInsertion_commutes_finite F A.zeta12 A.primitive_zeta12 m
    (finiteInsertion F A.zeta12 A.primitive_zeta12 q.val k.val)).eq, ← mul_assoc]
  exact original_HC_added_slot_fixed A P C K hK f T hT hbad htail q.val hq k _

end DedekindZetaZeroFree.FourierContinuation.CurrentTailFixation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.FiniteReferenceProducts
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentReferenceProduct

theorem finite_update_factorization {J : Type*} [DecidableEq J]
    {G : J → Type*} [∀ j, One (G j)]
    (φ : (∀ j, G j) → ℂ) (r : ∀ j, G j → ℂ) (s : Finset J)
    (hs : ∀ j ∈ s, ∀ g, φ g = r j (g j) * φ (Function.update g j 1))
    (g : ∀ j, G j) :
    φ g = (∏ j ∈ s, r j (g j)) * φ (fun j => if j ∈ s then 1 else g j) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    rw [hs a (Finset.mem_insert_self _ _) g]
    rw [ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))]
    rw [Finset.prod_insert ha]
    have hp : (∏ j ∈ s, r j (Function.update g a 1 j)) = ∏ j ∈ s, r j (g j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hn : j ≠ a := by intro h; subst j; exact ha hj
      rw [Function.update_of_ne hn]
    have he : (fun j => if j ∈ s then 1 else Function.update g a 1 j) =
        (fun j => if j ∈ insert a s then 1 else g j) := by
      funext j
      by_cases hj : j = a
      · subst j; simp [ha]
      · simp [hj, Function.update_of_ne hj]
    rw [hp, he, mul_assoc]
end DedekindZetaZeroFree.FourierContinuation.CurrentReferenceProduct

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.InsertionEnlargement
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentInsertionEnlargement
open KPLiteralScalarHCFiniteProduct KPLiteralScalarHCFiniteInsertion
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (T U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hTU : T ⊆ U)

def extendCover : FiniteProductCover F ζ hζ T →* FiniteProductCover F ζ hζ U where
  toFun a q := if h : q.val ∈ T then a ⟨q.val, h⟩ else 1
  map_one' := by funext q; by_cases hq : q.val ∈ T <;> simp [hq]
  map_mul' a b := by funext q; by_cases hq : q.val ∈ T <;> simp [hq]

include hTU in

theorem finiteProductInsertion_extend (a : FiniteProductCover F ζ hζ T) :
    finiteProductInsertion F ζ hζ U (extendCover F ζ hζ T U a) =
      finiteProductInsertion F ζ hζ T a := by
  have he : (finiteProductInsertion F ζ hζ U).comp (extendCover F ζ hζ T U) =
      finiteProductInsertion F ζ hζ T := by
    apply MonoidHom.pi_ext
    intro q b
    have hs : extendCover F ζ hζ T U (Pi.mulSingle q b) =
        Pi.mulSingle (⟨q.val, hTU q.property⟩ : U) b := by
      funext j
      by_cases hj : j.val = q.val
      · have hmem : j.val ∈ T := hj.symm ▸ q.property
        have heT : (⟨j.val, hmem⟩ : T) = q := Subtype.ext hj
        have heU : j = (⟨q.val, hTU q.property⟩ : U) := Subtype.ext hj
        subst j
        simp [extendCover, q.property]
      · have heU : j ≠ (⟨q.val, hTU q.property⟩ : U) := fun h => hj (congrArg Subtype.val h)
        by_cases hmem : j.val ∈ T
        · have heT : (⟨j.val, hmem⟩ : T) ≠ q := fun h => hj (congrArg Subtype.val h)
          simp [extendCover, hmem, Pi.mulSingle_eq_of_ne heT, Pi.mulSingle_eq_of_ne heU]
        · simp [extendCover, hmem, Pi.mulSingle_eq_of_ne heU]
    rw [MonoidHom.comp_apply, hs, finiteProductInsertion_single, finiteProductInsertion_single]
  exact DFunLike.congr_fun he a
end DedekindZetaZeroFree.FourierContinuation.CurrentInsertionEnlargement

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.HarishChandraReferenceTail
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace DedekindZetaZeroFree.FourierContinuation.CurrentReferenceTailFormula
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCExtraction
open KPLiteralScalarHCFiniteProduct KPLiteralScalarHCCompactOrbit
open NativeScalarMixedTensorGeneration FourierContinuation.CurrentTailFixation
open FourierContinuation.CurrentReferenceFactorization FourierContinuation.CurrentReferenceProduct
open FourierContinuation.CurrentInsertionEnlargement
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => FourierContinuation.CurrentFiniteFamily.nativeInducingData A P C
local instance (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ U) : AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M U j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusAdd F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
local instance (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ U) : Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M U j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusModule F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)

theorem HC_tensor_reference_tail_formula
    (K : Subgroup (KPLiteralRaw.G F A.zeta12 A.primitive_zeta12))
    (hK : IwasawaCompact F A.zeta12 A.primitive_zeta12 K)
    (f : Flat F A.zeta12 A.primitive_zeta12 K)
    (T U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (hT : C.exceptional ⊆ T) (hTU : T ⊆ U) (hbad : ∀ q, Bad F q → q ∈ T)
    (htail : ∀ (r : RestrictedCover F A.zeta12 A.primitive_zeta12)
      (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
      (hin : ∀ q ∈ T, KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) = 1)
      (hout : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) ∈ pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q))
      (g : KPLiteralRaw.G F A.zeta12 A.primitive_zeta12),
      (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val
        (g * scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r)) =
      (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val g)
    (xT : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T))
    (xU : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U))
    (hxT : ∀ m a, allSlotEvaluation F A.zeta12 A.primitive_zeta12 M T xT m a =
      productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
        ((finiteProductInsertion F A.zeta12 A.primitive_zeta12 T a).val * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m))
    (hxU : ∀ m a, allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U xU m a =
      productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
        ((finiteProductInsertion F A.zeta12 A.primitive_zeta12 U a).val * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m))
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (a : FiniteProductCover F A.zeta12 A.primitive_zeta12 U) :
    allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U xU m a =
      (∏ q : U with q.val ∉ T, ((FourierContinuation.LiteralSource.plusReference A P C (Sum.inr q.val)).val (a q)).val 1) *
        allSlotEvaluation F A.zeta12 A.primitive_zeta12 M T xT m
          (fun q => a ⟨q.val, hTU q.property⟩) := by
  let s := Finset.univ.filter (fun q : U => q.val ∉ T)
  let r : ∀ q : U, KPLocalExceptionalConstruction.ActualCover F A.zeta12 A.primitive_zeta12 q.val → ℂ :=
    fun q b => ((FourierContinuation.LiteralSource.plusReference A P C (Sum.inr q.val)).val b).val 1
  have hs : ∀ q ∈ s, ∀ g : FiniteProductCover F A.zeta12 A.primitive_zeta12 U,
      allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U xU m g =
        r q (g q) * allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U xU m (Function.update g q 1) := by
    intro q hq g
    have hn : q.val ∉ T := (Finset.mem_filter.mp hq).2
    have he : q.val ∉ C.exceptional := fun h => hn (hT h)
    have hh := allSlotEvaluation_fixed_reference A P C U q he xU
      (fun k m a => HC_tensor_added_slot_fixed A P C K hK f T hT hbad htail U xU hxU q hn k m a) m g
    simpa only [r] using hh
  have hformula := finite_update_factorization
    (fun g => allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U xU m g) r s hs a
  have hreset : (fun q : U => if q ∈ s then 1 else a q) =
      extendCover F A.zeta12 A.primitive_zeta12 T U (fun q => a ⟨q.val, hTU q.property⟩) := by
    funext q
    by_cases hq : q.val ∈ T
    · simp [s, extendCover, hq]
    · simp [s, extendCover, hq]
  rw [hreset, hxU m (extendCover F A.zeta12 A.primitive_zeta12 T U (fun q => a ⟨q.val, hTU q.property⟩)),
    finiteProductInsertion_extend F A.zeta12 A.primitive_zeta12 T U hTU, ← hxT] at hformula
  exact hformula
end DedekindZetaZeroFree.FourierContinuation.CurrentReferenceTailFormula

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.TransitionEvaluation
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option quotPrecheck false
namespace DedekindZetaZeroFree.FourierContinuation.CurrentTransitionEvaluation
open FourierContinuation.CurrentNativeStage NativeScalarMixedTensorGeneration
open KPLiteralScalarHCFiniteProduct
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => FourierContinuation.CurrentFiniteFamily.nativeInducingData A P C
local notation "V" => FourierContinuation.LiteralSource.Plus A P C
local notation "bad" => FourierContinuation.LiteralSource.bad A P C
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ T) : AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusAdd F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ T) : Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j with
  | inl w => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusModule F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
variable (T U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
variable (hT : C.exceptional ⊆ T) (hU : C.exceptional ⊆ U) (hTU : T ⊆ U)

include hTU in
theorem stageSubset : fullStage A P C T hT ≤ fullStage A P C U hU := by
  intro j hj
  cases j with
  | inl w => simp [fullStage]
  | inr q => simpa [fullStage] using hTU (by simpa [fullStage] using hj)

def nativeTransition :
    PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T) →ₗ[ℂ]
    PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U) :=
  (nativeStageEquiv A P C U hU).toLinearMap.comp
    ((RestrictedTensorSimple.transition V (FourierContinuation.LiteralSource.plusReference A P C) bad
      (fullStage A P C T hT) (fullStage A P C U hU) (stageSubset A P C T U hT hU hTU)).comp
        (nativeStageEquiv A P C T hT).symm.toLinearMap)

def enlargedComponents
    (x : ∀ j : InfinitePlace F ⊕ T, mixedSource F A.zeta12 A.primitive_zeta12 M T j) :
    ∀ j : InfinitePlace F ⊕ U, mixedSource F A.zeta12 A.primitive_zeta12 M U j
  | Sum.inl w => x (Sum.inl w)
  | Sum.inr q => if h : q.val ∈ T then x (Sum.inr ⟨q.val, h⟩) else FourierContinuation.LiteralSource.plusReference A P C (Sum.inr q.val)

theorem nativeTransition_pure
    (x : ∀ j : InfinitePlace F ⊕ T, mixedSource F A.zeta12 A.primitive_zeta12 M T j) :
    nativeTransition A P C T U hT hU hTU (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (enlargedComponents A P C T U x) := by
  have he := congrArg (nativeStageEquiv A P C T hT).symm
    (nativeStageEquiv_pure A P C T hT x)
  simp only [LinearEquiv.symm_apply_apply] at he
  dsimp only [nativeTransition, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← he]
  rw [RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure]
  have hv : (fun j : (fullStage A P C U hU).val =>
      if h : j.val ∈ (fullStage A P C T hT).val then
        stageComponents A P C T hT x ⟨j.val, h⟩ else FourierContinuation.LiteralSource.plusReference A P C j.val) =
      stageComponents A P C U hU (enlargedComponents A P C T U x) := by
    funext j
    rcases j with ⟨w | q, hj⟩
    · simp [fullStage, stageComponents, enlargedComponents]
    · by_cases hq : q ∈ T <;> simp [fullStage, stageComponents, enlargedComponents, hq]
  convert (congrArg (nativeStageEquiv A P C U hU)
    (congrArg (PiTensorProduct.tprod ℂ) hv)).trans
      (nativeStageEquiv_pure A P C U hU (enlargedComponents A P C T U x)) using 1
  congr 2
  funext j
  split <;> rfl
 def oldFiniteIndex : (Finset.univ.filter (fun q : U => q.val ∈ T)) ≃ T where
  toFun q := ⟨q.val.val, (Finset.mem_filter.mp q.property).2⟩
  invFun q := ⟨⟨q.val, hTU q.property⟩, by simp [q.property]⟩
  left_inv q := by cases q; rfl
  right_inv q := rfl

theorem nativeTransition_evaluation
    (x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T))
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (a : FiniteProductCover F A.zeta12 A.primitive_zeta12 U) :
    allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U
      (nativeTransition A P C T U hT hU hTU x) m a =
      (∏ q : U with q.val ∉ T, ((FourierContinuation.LiteralSource.plusReference A P C (Sum.inr q.val)).val (a q)).val 1) *
        allSlotEvaluation F A.zeta12 A.primitive_zeta12 M T x m
          (fun q => a ⟨q.val, hTU q.property⟩) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, nativeTransition_pure,
      allSlotEvaluation_pure]
    have hp :
        (∏ q : U, (((enlargedComponents A P C T U x) (Sum.inr q)).val (a q)).val 1) =
        (∏ q : T, ((x (Sum.inr q)).val (a ⟨q.val, hTU q.property⟩)).val 1) *
        (∏ q : U with q.val ∉ T, ((FourierContinuation.LiteralSource.plusReference A P C (Sum.inr q.val)).val (a q)).val 1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : U => q.val ∈ T)]
      congr 1
      · rw [← Finset.prod_coe_sort]
        apply Fintype.prod_equiv (oldFiniteIndex T U hTU)
        intro q
        simp [oldFiniteIndex, enlargedComponents, (Finset.mem_filter.mp q.property).2]
      · apply Finset.prod_congr rfl
        intro q hq
        simp [enlargedComponents, (Finset.mem_filter.mp hq).2]
    rw [hp]
    have ha : (∏ w : InfinitePlace F, (((enlargedComponents A P C T U x) (Sum.inl w)).val (m w))) =
        ∏ w : InfinitePlace F, ((x (Sum.inl w)).val (m w)) := rfl
    rw [ha]
    ring
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, mul_add]
end DedekindZetaZeroFree.FourierContinuation.CurrentTransitionEvaluation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.EnlargementCoherence
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
namespace DedekindZetaZeroFree.FourierContinuation.CurrentCoherentEnlargement
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCExtraction
open FourierContinuation.CurrentNativeStage NativeScalarMixedTensorGeneration
open KPLiteralScalarHCFiniteDecomposition
open KPLiteralScalarHCFiniteOutside KPLiteralScalarHCFiniteProduct KPLiteralScalarHCCompactOrbit
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => FourierContinuation.CurrentFiniteFamily.nativeInducingData A P C
local notation "V" => FourierContinuation.LiteralSource.Plus A P C
local notation "Raw" => RestrictedCover F A.zeta12 A.primitive_zeta12
local notation "bad" => FourierContinuation.LiteralSource.bad A P C
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ T) : AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j with
  | inl i => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusAdd F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (j : InfinitePlace F ⊕ T) : Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j with
  | inl i => dsimp [mixedSource]; infer_instance
  | inr q => exact FourierContinuation.SourceReconstruction.localPlusModule F A.zeta12 A.primitive_zeta12 M (Sum.inr q.val)

theorem native_HC_tensors_coherent
    (K : Subgroup (KPLiteralRaw.G F A.zeta12 A.primitive_zeta12))
    (hK : IwasawaCompact F A.zeta12 A.primitive_zeta12 K)
    (f : Flat F A.zeta12 A.primitive_zeta12 K)
    (T U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (hT : C.exceptional ⊆ T) (hU : C.exceptional ⊆ U) (hTU : T ⊆ U)
    (hbad : ∀ q, Bad F q → q ∈ T)
    (htail : ∀ (r : Raw)
      (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
      (hin : ∀ q ∈ T, KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) = 1)
      (hout : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) ∈
        pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q))
      (g : KPLiteralRaw.G F A.zeta12 A.primitive_zeta12),
      (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val
        (g * scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r)) =
      (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val g)
    (xT : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T))
    (xU : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M U))
    (hxT : ∀ m a, allSlotEvaluation F A.zeta12 A.primitive_zeta12 M T xT m a =
      productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
        ((finiteProductInsertion F A.zeta12 A.primitive_zeta12 T a).val * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m))
    (hxU : ∀ m a, allSlotEvaluation F A.zeta12 A.primitive_zeta12 M U xU m a =
      productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
        ((finiteProductInsertion F A.zeta12 A.primitive_zeta12 U a).val * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m)) :
    RestrictedTensorSimple.transition V (FourierContinuation.LiteralSource.plusReference A P C) bad
      (fullStage A P C T hT) (fullStage A P C U hU)
      (by intro j hj; cases j with
        | inl w => simp [fullStage]
        | inr q => simpa [fullStage] using hTU (by simpa [fullStage] using hj))
      ((nativeStageEquiv A P C T hT).symm xT) =
      (nativeStageEquiv A P C U hU).symm xU := by
  have he :
      FourierContinuation.CurrentTransitionEvaluation.nativeTransition A P C T U hT hU hTU xT = xU := by
    apply FourierContinuation.CurrentReferenceFactorization.allSlotEvaluation_injective A P C U
    funext m a
    rw [FourierContinuation.CurrentTransitionEvaluation.nativeTransition_evaluation]
    exact (FourierContinuation.CurrentReferenceTailFormula.HC_tensor_reference_tail_formula
      A P C K hK f T U hT hTU hbad htail xT xU hxT hxU m a).symm
  have h := congrArg (nativeStageEquiv A P C U hU).symm he
  dsimp only [FourierContinuation.CurrentTransitionEvaluation.nativeTransition,
    LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h
end DedekindZetaZeroFree.FourierContinuation.CurrentCoherentEnlargement

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.SphericalTruncations
section







open scoped NumberField Valued ValuativeRel BigOperators
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorActualJacquetShellsRaw

open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPExteriorUnitShellIntegrals

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))

def uniformizerUnit (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π) :
    (LocalField F v)ˣ :=
  Units.mk0 (π : LocalField F v) (by
    intro h
    apply hπ.ne_zero
    exact Subtype.ext h)

def truncationBall (π : (valuation (LocalField F v)).integer) (R : ℕ) : Set (LocalField F v) :=
  {x | ∃ u : (valuation (LocalField F v)).integer,
    x = (π : LocalField F v) ^ (-(R : ℤ)) * (u : LocalField F v)}

def sphericalBall (π : (valuation (LocalField F v)).integer) (e : ℕ) : Set (LocalField F v) :=
  {x | ∃ u : (valuation (LocalField F v)).integer,
    x = (π : LocalField F v) ^ e * (u : LocalField F v)}

def sphericalShell (π : (valuation (LocalField F v)).integer) (e : ℕ) (l : ℤ) :
    Set (LocalField F v) :=
  {x | ∃ u ∈ KPTameGauss.integerUnitShell (LocalField F v),
    x = (π : LocalField F v) ^ ((e : ℤ) - l) * u}

end
end DedekindZetaZeroFree.KPExteriorActualJacquetShellsRaw

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ValuationShellGeometry
section






open scoped NumberField Valued ValuativeRel BigOperators
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorActualJacquetShellsGeometry

open KPLocalExceptionalConstruction KPExteriorActualJacquetShellsRaw

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))

private theorem scaled_integer_eq (a : LocalField F v) (ha : a ≠ 0) :
    {x : LocalField F v | ∃ u : (valuation (LocalField F v)).integer,
      x = a * (u : LocalField F v)} =
      {x | valuation (LocalField F v) x ≤ valuation (LocalField F v) a} := by
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, rfl⟩
    rw [map_mul]
    exact mul_le_of_le_one_right (show 0 ≤ valuation (LocalField F v) a from bot_le) u.property
  · intro hx
    have hu : valuation (LocalField F v) (a⁻¹ * x) ≤ 1 := by
      rw [map_mul, map_inv₀]
      exact (inv_mul_le_one₀ ((valuation (LocalField F v)).pos_iff.mpr ha)).mpr hx
    exact ⟨⟨a⁻¹ * x, hu⟩, by simp [ha]⟩

theorem sphericalBall_eq_valuation_ball
    (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π) (e : ℕ) :
    sphericalBall F v π e =
      {x | valuation (LocalField F v) x ≤
        valuation (LocalField F v) ((π : LocalField F v) ^ e)} := by
  apply scaled_integer_eq
  exact pow_ne_zero _ (uniformizerUnit F v π hπ).ne_zero

theorem isCompact_sphericalBall
    (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π) (e : ℕ) :
    IsCompact (sphericalBall F v π e) := by
  rw [sphericalBall_eq_valuation_ball F v π hπ e]
  exact IsNonarchimedeanLocalField.isCompact_closedBall _ _

theorem measurableSet_sphericalBall
    (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π) (e : ℕ) :
    MeasurableSet (sphericalBall F v π e) :=
  (isCompact_sphericalBall F v π hπ e).isClosed.measurableSet

theorem integerUnitShell_eq_valuation_sphere :
    KPTameGauss.integerUnitShell (LocalField F v) =
      {x | valuation (LocalField F v) x = 1} := by
  ext x
  simp only [KPTameGauss.integerUnitShell, Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact (Valuation.integer.integers (valuation (LocalField F v))).isUnit_iff_valuation_eq_one.mp hu
  · intro hx
    exact ⟨⟨x, hx.le⟩, rfl,
      (Valuation.integer.integers (valuation (LocalField F v))).isUnit_iff_valuation_eq_one.mpr hx⟩

theorem sphericalShell_eq_valuation_sphere
    (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π) (e : ℕ) (l : ℤ) :
    sphericalShell F v π e l =
      {x | valuation (LocalField F v) x =
        valuation (LocalField F v) ((π : LocalField F v) ^ ((e : ℤ) - l))} := by
  let a : LocalField F v := (π : LocalField F v) ^ ((e : ℤ) - l)
  have ha : a ≠ 0 := zpow_ne_zero _ (uniformizerUnit F v π hπ).ne_zero
  ext x
  simp only [sphericalShell, Set.mem_setOf_eq]
  rw [integerUnitShell_eq_valuation_sphere F v]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [Set.mem_setOf_eq] at hu
    rw [map_mul, hu, mul_one]
  · intro hx
    refine ⟨a⁻¹ * x, ?_, by simp [a, ha]⟩
    change valuation (LocalField F v) (a⁻¹ * x) = 1
    rw [map_mul, map_inv₀, hx]
    exact inv_mul_cancel₀ ((valuation (LocalField F v)).ne_zero_iff.mpr ha)

theorem isCompact_sphericalShell
    (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π) (e : ℕ) (l : ℤ) :
    IsCompact (sphericalShell F v π e l) := by
  rw [sphericalShell_eq_valuation_sphere F v π hπ e l]
  apply (IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F v)
    (valuation (LocalField F v) ((π : LocalField F v) ^ ((e : ℤ) - l)))).of_isClosed_subset
  · simpa only [← (valuation (LocalField F v)).restrict_inj] using
      (valuation (LocalField F v)).isClosed_sphere
        ((valuation (LocalField F v)).restrict ((π : LocalField F v) ^ ((e : ℤ) - l)))
  · intro x hx
    exact hx.le

theorem measurableSet_sphericalShell
    (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π) (e : ℕ) (l : ℤ) :
    MeasurableSet (sphericalShell F v π e l) :=
  (isCompact_sphericalShell F v π hπ e l).isClosed.measurableSet

end
end DedekindZetaZeroFree.KPExteriorActualJacquetShellsGeometry

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ValuationShellIntegralPartition
section






open scoped NumberField Valued ValuativeRel BigOperators
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorActualJacquetShells

open KPLocalExceptionalConstruction KPExteriorActualJacquetShellsRaw

noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
 def B (p : K) (k : ℤ) : Set K := {x | ∃ u : (valuation K).integer, x = p ^ k * (u : K)}
 def S (p : K) (k : ℤ) : Set K := {x | ∃ u ∈ KPTameGauss.integerUnitShell K, x = p ^ k * u}
private lemma B_mem (p : K) (hp : p ≠ 0) (k : ℤ) (x : K) :
    x ∈ B p k ↔ p ^ (-k) * x ∈ ((valuation K).integer : Set K) := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [← mul_assoc, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, one_mul]
    exact u.property
  · intro hx
    refine ⟨⟨p ^ (-k) * x, hx⟩, ?_⟩
    rw [← mul_assoc, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, one_mul]
private lemma B_measurable (p : K) (hp : p ≠ 0) (k : ℤ) : MeasurableSet (B p k) := by
  have he : B p k = (fun x : K => p ^ (-k) * x) ⁻¹' ((valuation K).integer : Set K) := by
    ext x; exact B_mem p hp k x
  rw [he]
  exact (valuation K).isClosed_integer.measurableSet.preimage (by fun_prop)
private lemma parts (π : (valuation K).integer) (hπ : Irreducible π) (k : ℤ) :
    B (π : K) k = B (π : K) (k + 1) ∪ S (π : K) k ∧
    Disjoint (B (π : K) (k + 1)) (S (π : K) k) := by
  have hp : (π : K) ≠ 0 := by intro h; exact hπ.ne_zero (Subtype.ext h)
  have hval : valuation K (π : K) < 1 :=
    (Valuation.integer.integers (valuation K)).valuation_irreducible_lt_one hπ
  constructor
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : IsUnit u
      · exact Or.inr ⟨u, ⟨u, rfl, hu⟩, rfl⟩
      · have hd : π ∣ u := by
          have hm : u ∈ IsLocalRing.maximalIdeal ((valuation K).integer) := hu
          rwa [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
        obtain ⟨w, rfl⟩ := hd
        left
        refine ⟨w, ?_⟩
        simp [zpow_add₀ hp, mul_assoc]
    · rintro (⟨u, rfl⟩ | ⟨u, ⟨w, rfl, hw⟩, rfl⟩)
      · refine ⟨π * u, ?_⟩
        simp [zpow_add₀ hp, mul_assoc]
      · exact ⟨w, rfl⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨u, hx⟩ ⟨w, ⟨t, rfl, ht⟩, hx'⟩
    have he : (π : K) * (u : K) = (t : K) := by
      have he := hx.symm.trans hx'
      rw [zpow_add₀ hp, zpow_one, mul_assoc] at he
      exact mul_left_cancel₀ (zpow_ne_zero _ hp) he
    have htval : valuation K (t : K) = 1 :=
      (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp ht
    have hv : valuation K ((π : K) * (u : K)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le u.property) hval
    rw [he, htval] at hv
    exact (lt_irrefl _ hv)
private lemma S_measurable (π : (valuation K).integer) (hπ : Irreducible π) (k : ℤ) :
    MeasurableSet (S (π : K) k) := by
  have hp : (π : K) ≠ 0 := by intro h; exact hπ.ne_zero (Subtype.ext h)
  have he : S (π : K) k = B (π : K) k \ B (π : K) (k+1) := by
    rw [(parts π hπ k).1]
    ext x
    have hd := Set.disjoint_left.mp (parts π hπ k).2
    simp only [Set.mem_diff, Set.mem_union]
    constructor
    · intro hx; exact ⟨Or.inr hx, fun hb => hd hb hx⟩
    · rintro ⟨h | h, hn⟩
      · exact (hn h).elim
      · exact h
  rw [he]
  exact (B_measurable _ hp k).diff (B_measurable _ hp (k+1))
private lemma integral_partition {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure K) (π : (valuation K).integer) (hπ : Irreducible π)
    (f : K → V) (e : ℤ) (n : ℕ) (hf : IntegrableOn f (B (π : K) (e - n)) μ) :
    (∫ x in B (π : K) (e - n), f x ∂μ) =
      (∫ x in B (π : K) e, f x ∂μ) +
        ∑ l ∈ Finset.Icc 1 n, ∫ x in S (π : K) (e - l), f x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : e - ((n + 1 : ℕ) : ℤ) + 1 = e - n := by omega
    have hu := (parts π hπ (e - ((n + 1 : ℕ) : ℤ))).1
    rw [hk] at hu
    have hf' := hf
    rw [hu] at hf'
    rw [hu, setIntegral_union]
    · rw [ih hf'.left_of_union]
      rw [Finset.sum_Icc_succ_top (by omega)]
      exact add_assoc _ _ _
    · have hd := (parts π hπ (e - ((n + 1 : ℕ) : ℤ))).2
      rw [hk] at hd
      exact hd
    · exact S_measurable π hπ _
    · exact hf'.left_of_union
    · exact hf'.right_of_union

theorem spherical_partition_integral
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure (LocalField F v))
    (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π)
    (f : LocalField F v → V) (e R : ℕ)
    (hf : IntegrableOn f (truncationBall F v π R) μ) :
    (∫ x in truncationBall F v π R, f x ∂μ) =
      (∫ x in sphericalBall F v π e, f x ∂μ) +
        ∑ l ∈ Finset.Icc 1 (R + e),
          ∫ x in sphericalShell F v π e (l : ℤ), f x ∂μ := by
  have hk : (e : ℤ) - ((R + e : ℕ) : ℤ) = -(R : ℤ) := by omega
  have h := integral_partition μ π hπ f (e : ℤ) (R + e) (by
    simpa only [hk, B, truncationBall] using hf)
  simpa only [hk, B, S, zpow_natCast, truncationBall, sphericalBall, sphericalShell] using h

end
end DedekindZetaZeroFree.KPExteriorActualJacquetShells

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Bochner.StableIntegralLinearMap
section






namespace DedekindZetaZeroFree.KPExteriorActualJacquetShells

open MeasureTheory
noncomputable section

theorem linearMap_of_eventual_values
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (T : ℕ → U → V)
    (hadd : ∀ R f g, T R (f + g) = T R f + T R g)
    (hsmul : ∀ R (c : ℂ) f, T R (c • f) = c • T R f)
    (hstable : ∀ f, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → T R f = T R₀ f) :
    ∃! J : U →ₗ[ℂ] V, ∀ f, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → T R f = J f := by
  classical
  let bound : U → ℕ := fun f => (hstable f).choose
  let value : U → V := fun f => T (bound f) f
  have hvalue : ∀ f R, bound f ≤ R → T R f = value f := by
    intro f R hR
    exact (hstable f).choose_spec R hR
  let J : U →ₗ[ℂ] V :=
    { toFun := value
      map_add' := by
        intro f g
        let R := max (bound (f + g)) (max (bound f) (bound g))
        rw [← hvalue (f + g) R (by dsimp [R]; omega), hadd,
          hvalue f R (by dsimp [R]; omega), hvalue g R (by dsimp [R]; omega)]
      map_smul' := by
        intro c f
        let R := max (bound (c • f)) (bound f)
        change value (c • f) = c • value f
        rw [← hvalue (c • f) R (by dsimp [R]; omega), hsmul,
          hvalue f R (by dsimp [R]; omega)] }
  refine ⟨J, ?_, ?_⟩
  · intro f
    exact ⟨bound f, hvalue f⟩
  · intro J' hJ'
    apply LinearMap.ext
    intro f
    obtain ⟨R₀, hR₀⟩ := hJ' f
    exact (hR₀ (max R₀ (bound f)) (le_max_left _ _)).symm.trans
      (hvalue f (max R₀ (bound f)) (le_max_right _ _))

theorem linearMap_of_eventual_integrals
    {X U V : Type*} [MeasurableSpace X] [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (μ : Measure X) (B : ℕ → Set X) (g : U →ₗ[ℂ] (X → V))
    (hint : ∀ R f, IntegrableOn (g f) (B R) μ)
    (hstable : ∀ f, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (∫ x in B R, g f x ∂μ) = ∫ x in B R₀, g f x ∂μ) :
    ∃! J : U →ₗ[ℂ] V, ∀ f, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (∫ x in B R, g f x ∂μ) = J f := by
  apply linearMap_of_eventual_values (fun R f => ∫ x in B R, g f x ∂μ)
  · intro R f h
    simp only [map_add, Pi.add_apply]
    exact integral_add (hint R f) (hint R h)
  · intro R c f
    simp only [map_smul, Pi.smul_apply, integral_smul]
  · exact hstable

end
end DedekindZetaZeroFree.KPExteriorActualJacquetShells

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ThreeShellCoordinates
section







open scoped BigOperators Valued ValuativeRel
open ValuativeRel

namespace DedekindZetaZeroFree.KPExteriorActualJacquetShells

open KPExteriorUnitShellIntegrals

noncomputable section
set_option autoImplicit false

theorem finite_shell_coordinate_identity
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Fintype (IsLocalRing.ResidueField (valuation K).integer)]
    (χκ : MulChar (IsLocalRing.ResidueField (valuation K).integer) ℂ)
    (hχκ : orderOf χκ = 6)
    (ψbar : AddChar (IsLocalRing.ResidueField (valuation K).integer) ℂ) (e : ℕ) :
    qPower (K := K) (-2 * (e : ℝ) / 3) • KPThreeShell.basis (-(e : ℤ)) +
      ∑ l ∈ Finset.Icc 1 (e + 1),
        (qPower (K := K) (-2 * (e : ℝ) / 3) *
          qPower (K := K) ((l : ℝ) / 3) * shellValue χκ ψbar e (l : ℤ)) •
          KPThreeShell.basis (-(e : ℤ) + 2 * (l : ℤ)) =
      KPThreeShell.shell
        (Fintype.card (IsLocalRing.ResidueField (valuation K).integer) : ℝ)
        (g χκ ψbar 2) (g χκ ψbar 4) e := by
  classical
  let Q : ℝ := Fintype.card (IsLocalRing.ResidueField (valuation K).integer)
  have hq : qPower (K := K) (-1) = (Q⁻¹ : ℝ) := by
    simp [qPower, Q, Real.rpow_neg_one]
  have hg (j k : ℤ) (h : j % 6 = k % 6) : g χκ ψbar j = g χκ ψbar k := by
    have hp : χκ ^ j = χκ ^ k := by
      rw [← zpow_mod_orderOf χκ j, ← zpow_mod_orderOf χκ k, hχκ]
      exact congrArg (fun n : ℤ => χκ ^ n) h
    simp only [g, hp]
  have ht : shellValue χκ ψbar e ((e + 1 : ℕ) : ℤ) =
      KPThreeShell.tameFactor Q (g χκ ψbar 2) (g χκ ψbar 4) (e + 1) := by
    have hle : ¬ ((e + 1 : ℕ) : ℤ) ≤ (e : ℤ) := by omega
    have heq : ((e + 1 : ℕ) : ℤ) = (e : ℤ) + 1 := by push_cast; rfl
    have hd : (3 : ℤ) ∣ ((e + 1 : ℕ) : ℤ) ↔ (e + 1) % 3 = 0 := by omega
    simp only [shellValue, hle, ↓reduceIte, heq, ↓reduceIte]
    simp only [← heq, hle, ↓reduceIte, hd]
    unfold KPThreeShell.tameFactor
    split_ifs with h0 h1
    · rw [hq]
    · rw [hg (-2 * ((e + 1 : ℕ) : ℤ)) 4 (by omega)]
      simp only [qPower, Q, neg_div]
    · rw [hg (-2 * ((e + 1 : ℕ) : ℤ)) 2 (by omega)]
      simp only [qPower, Q, neg_div]
  have hi (l : ℕ) (hl : l ∈ Finset.Icc 1 e) :
      shellValue χκ ψbar e (l : ℤ) =
        if (3 : ℕ) ∣ l then (1 - (Q⁻¹ : ℝ) : ℂ) else 0 := by
    have hle : (l : ℤ) ≤ (e : ℤ) := by
      have := (Finset.mem_Icc.mp hl).2
      omega
    have hd : (3 : ℤ) ∣ (l : ℤ) ↔ (3 : ℕ) ∣ l := by omega
    simp only [shellValue, hle, ↓reduceIte, hd, hq]
  have hset : Finset.Icc 1 (e + 1) = insert (e + 1) (Finset.Icc 1 e) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : e + 1 ∉ Finset.Icc 1 e := by simp
  rw [hset, Finset.sum_insert hnot]
  have hs :
      (∑ l ∈ Finset.Icc 1 e,
        (qPower (K := K) (-2 * (e : ℝ) / 3) *
          qPower (K := K) ((l : ℝ) / 3) * shellValue χκ ψbar e (l : ℤ)) •
          KPThreeShell.basis (-(e : ℤ) + 2 * (l : ℤ))) =
      qPower (K := K) (-2 * (e : ℝ) / 3) •
        ((1 - (Q⁻¹ : ℝ) : ℂ) •
          ∑ l ∈ (Finset.range (e + 1)).filter (fun l => 1 ≤ l ∧ 3 ∣ l),
            qPower (K := K) ((l : ℝ) / 3) •
              KPThreeShell.basis (-(e : ℤ) + 2 * (l : ℤ))) := by
    have hf : (Finset.range (e + 1)).filter (fun l => 1 ≤ l ∧ 3 ∣ l) =
        (Finset.Icc 1 e).filter (fun l => 3 ∣ l) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hf, Finset.sum_filter, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hi l hl]
    split_ifs with hd
    · simp only [smul_smul]
      congr 1
      ring
    · simp
  rw [hs, ht]
  simp only [KPThreeShell.shell, qPower, Q, smul_add, smul_smul,
    Nat.cast_add, Nat.cast_one, mul_assoc]
  abel

end
end DedekindZetaZeroFree.KPExteriorActualJacquetShells

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.FiniteLevelsAndNormalizedSectionComparison
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace DedekindZetaZeroFree.KPLiteralScalarHCSourceComparison
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)

theorem localReference_one (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (KPGlobalTorusFiniteStages.localReference F ζ hζ P C q).val 1 = 1 := by
  simp only [KPGlobalTorusFiniteStages.localReference, map_one]
  simp only [Subgroup.one_mem, dite_true]
  change (((C.polarization q).ωL 1 : ℂˣ) : ℂ) = 1
  rw [map_one, Units.val_one]

theorem finiteTensorRealization_one
    (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hT : C.exceptional ⊆ T)
    (x : ∀ q : T, KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C q) :
    (KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P C T hT
      (PiTensorProduct.tprod ℂ x)).val.val 1 = ∏ q : T, (x q).val 1 := by
  rw [KPGlobalTorusFiniteStages.finiteTensorRealization_formula F ζ hζ P C T hT x
    1 (fun _ => 1) 1 (by intro w; rfl) (by intro q; exact (map_one _).symm)
    (by simp only [map_one, OneMemClass.coe_one])]
  have hlocal (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
      (f : KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C q) :
      KPGlobalTorusFiniteStages.localUntwistedEvaluation F ζ hζ P C q f 1 = f.val 1 := by
    simp [KPGlobalTorusFiniteStages.localUntwistedEvaluation,
      KPGlobalCenterRationalCharacter.localAbs]
  simp_rw [hlocal]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)]
  · rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro q _
    simp only [dite_eq_left q.property]
  · intro q hq
    by_contra hn
    apply hq
    have hn' : q ∉ T := hn
    simp only [dite_eq_right hn']
    exact localReference_one F ζ hζ P C q

end DedekindZetaZeroFree.KPLiteralScalarHCSourceComparison

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.CoreInsertionEvaluation
section









noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentNativeStage
open LiteralSource NativeScalarMixedTensorGeneration KPLiteralChamber
open KPLiteralScalarHCFiniteDecomposition KPLiteralScalarHCCompactOrbit
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => CurrentFiniteFamily.nativeInducingData A P C
variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming normalized_reference → normalized_reference

theorem reference_tail_localValue (hT : C.exceptional ⊆ T)
    (r : Raw A) (hc : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
      (Sum.inr q) (r (Sum.inr q)) ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    ∀ v, v ∉ (fullStage A P C T hT).val →
      localValue A P C v ((r * sectionTuple F A.zeta12 A.primitive_zeta12 m) v)
        (plusReference A P C v) = reference A P C v := by
  intro v hv
  cases v with
  | inl w => exact False.elim (hv (by simp [fullStage]))
  | inr q =>
    have hq : q ∉ T := by simpa [fullStage] using hv
    have he : q ∉ C.exceptional := fun h => hq (hT h)
    have hfix := plusReference_fixed A P C q he
      ⟨KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
        (Sum.inr q) (r (Sum.inr q)), hc q hq⟩
    have hval := congrArg (fun f : Plus A P C (Sum.inr q) => f.val 1) hfix
    change (plusReference A P C (Sum.inr q)).val
      (1 * KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
        (Sum.inr q) (r (Sum.inr q))) = _ at hval
    rw [one_mul] at hval
    change (plusReference A P C (Sum.inr q)).val
      (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
        (Sum.inr q) (r (Sum.inr q) * 1)) = _
    rw [mul_one,hval]
    simpa only [plusReference, dif_pos he, reference,
      KPGlobalResidualConstruction.ScalarAbsorption.fullReference] using
      (normalized_reference A P C q he).choose_spec.2
private theorem complexMatrix_section (w : InfinitePlace F)
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    complexMatrix A w ((sectionTuple F A.zeta12 A.primitive_zeta12 m) (Sum.inl w)) = m w := by
  apply Units.ext
  ext i j
  simp [sectionTuple, complexMatrix, KPLocalCover.sectionMap, Matrix.GeneralLinearGroup.map]

 def archIndex (hT : C.exceptional ⊆ T) : (fullStage A P C T hT).val.toLeft ≃ InfinitePlace F where
  toFun w := w.val
  invFun w := ⟨w, by simp [fullStage]⟩
  left_inv _ := rfl
  right_inv _ := rfl

 def finiteIndex (hT : C.exceptional ⊆ T) : (fullStage A P C T hT).val.toRight ≃ T where
  toFun q := ⟨q.val, by simpa [fullStage] using q.property⟩
  invFun q := ⟨q.val, by simpa [fullStage] using q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance (j : InfinitePlace F ⊕ T) : AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance
local instance (j : InfinitePlace F ⊕ T) : Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance

theorem nativeCoreInsertion_product_scalar
    (hT : C.exceptional ⊆ T)
    (x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T))
    (r : Raw A) (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
    (hc : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
      (Sum.inr q) (r (Sum.inr q)) ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    (rawCoreFiber A P C (r * sectionTuple F A.zeta12 A.primitive_zeta12 m)
      (nativeCoreInsertion A P C T hT x)).val.val 1 =
      allSlotEvaluation F A.zeta12 A.primitive_zeta12 M T x m
        (stageLocalQuotients F A.zeta12 A.primitive_zeta12 T (fun q => r (Sum.inr q.val))) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [nativeCoreInsertion_pure, rawCoreFiber_stage A P C _ _ _
      (reference_tail_localValue A P C T hT r hc m), rawStageFiber_pure]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    rw [KPLiteralScalarHCSourceComparison.finiteTensorRealization_one, allSlotEvaluation_pure]
    apply congrArg₂ (· * ·)
    · apply Fintype.prod_equiv (archIndex A P C T hT)
      intro w
      dsimp only [localValue, stageComponents, archIndex]
      rw [show (r * sectionTuple F A.zeta12 A.primitive_zeta12 m) (Sum.inl w.val) =
          (sectionTuple F A.zeta12 A.primitive_zeta12 m) (Sum.inl w.val) by
            change r (Sum.inl w.val) * _ = _; rw [hi w.val, one_mul]]
      rw [complexMatrix_section]
      simp [sectionTuple, KPLocalCover.sectionMap]
    · apply Fintype.prod_equiv (finiteIndex A P C T hT)
      intro q
      dsimp only [localValue, stageComponents, finiteIndex, stageLocalQuotients]
      simp only [RestrictedProduct.mul_apply]
      change ((x (Sum.inr ⟨q.val, _⟩)).val
        (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q.val)
          (r (Sum.inr q.val) * 1))).val 1 = _
      rw [mul_one]
      rfl
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (· + ·) hx hy
end DedekindZetaZeroFree.FourierContinuation.CurrentNativeStage

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RestrictedTensors.FiniteStageExtraction
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
open scoped NumberField Classical
namespace DedekindZetaZeroFree.FourierContinuation.CurrentGlobalSource
open NumberField KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCExtraction
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCFiniteDecomposition KPLiteralScalarHCFiniteProduct
open KPLiteralScalarHCFiniteOutside KPLiteralChamber
open CurrentFiniteFamily CurrentNativeStage NativeScalarMixedTensorGeneration
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
theorem groupDecomposition (g : KPLiteralRaw.G F A.zeta12 A.primitive_zeta12) :
    ∃ (r : RestrictedCover F A.zeta12 A.primitive_zeta12)
      (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2),
      (∀ w : InfinitePlace F, r (Sum.inl w) = 1) ∧
      g = scalarQuotient F A.zeta12 A.primitive_zeta12
        (amalgamation F A.zeta12 A.primitive_zeta12 r) * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m := by
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F A.zeta12 A.primitive_zeta12
  let p := e.symm g
  obtain ⟨r, hr, hrg⟩ := Subgroup.mem_map.mp p.2.property
  choose m hm using fun w => Matrix.ProjGenLinGroup.mk_surjective (p.1 w)
  refine ⟨r, m, ?_, ?_⟩
  · exact hr
  · have harch : archMatrixInsertion F A.zeta12 A.primitive_zeta12 m =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F A.zeta12 A.primitive_zeta12 p.1 := by
      change scalarQuotient F A.zeta12 A.primitive_zeta12
        (amalgamation F A.zeta12 A.primitive_zeta12 (sectionTuple F A.zeta12 A.primitive_zeta12 m)) = _
      rw [sectionTuple_insertion]
      congr 1
      exact funext hm
    have hfin : p.2.val ∈ KPGlobalTorusFunctionData.finitePart F A.zeta12 A.primitive_zeta12 := by
      apply Subgroup.mem_map.mpr
      refine ⟨r, ?_, hrg⟩
      exact Subgroup.mem_iInf.mpr hr
    have hc := KPLiteralScalarHCSliceCharts.archMatrixInsertion_commutes_finite
      F A.zeta12 A.primitive_zeta12 m (⟨p.2.val, hfin⟩ : KPGlobalTorusFunctionData.finitePart F A.zeta12 A.primitive_zeta12)
    exact (e.apply_symm_apply g).symm.trans ((he p.1 p.2).trans (by
      rw [← harch, hc.eq, ← hrg]
      rfl))

theorem rawStage (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : RestrictedCover F A.zeta12 A.primitive_zeta12) :
    ∃ U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)), T ⊆ U ∧
      ∀ q, q ∉ U → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
        (Sum.inr q) (r (Sum.inr q)) ∈ pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q) := by
  let B := (Filter.eventually_cofinite.mp r.property).toFinset.toRight
  refine ⟨T ∪ B, Finset.subset_union_left, ?_⟩
  intro q hq
  have hb : q ∉ B := fun h => hq (Finset.mem_union_right T h)
  have hc : r (Sum.inr q) ∈ compact F A.zeta12 A.primitive_zeta12 (Sum.inr q) := by
    by_contra h
    apply hb
    simp only [B, Finset.mem_toRight, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact h
  exact Subgroup.mem_map.mpr ⟨_, hc, rfl⟩

theorem standard_compact_mem_canonical
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (he : q ∉ C.exceptional)
    (hb : ¬ Bad F q) (g : KPPGLLocalCover.CubicPGL2 F A.zeta12 A.primitive_zeta12 (Sum.inr q))
    (hg : g ∈ pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q)) :
    g ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup := by
  obtain ⟨ht, hc⟩ := C.actual_compact q he
  change g ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup _)
  rw [hc]
  change g ∈ (finiteCompact F A.zeta12 A.primitive_zeta12 q).map (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q)) at hg
  simp only [finiteCompact, dite_eq_right hb] at hg
  rw [KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.range_comp]
  exact hg

variable (K : Subgroup (KPLiteralRaw.G F A.zeta12 A.primitive_zeta12))
  (hK : IwasawaCompact F A.zeta12 A.primitive_zeta12 K)
variable (f : Flat F A.zeta12 A.primitive_zeta12 K)
theorem remove_tail_at_stage
    (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (hT : ∀ (r : LiteralSource.Raw A)
      (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
      (hin : ∀ q ∈ T, KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) = 1)
      (hout : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) ∈
        pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q)) (g : KPLiteralRaw.G F A.zeta12 A.primitive_zeta12),
      productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
        (g * scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r)) = productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f g)
    (r : LiteralSource.Raw A) (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
    (hout : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) ∈
      pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q)) (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
      (scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r) * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m) =
    productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
      ((finiteProductInsertion F A.zeta12 A.primitive_zeta12 T (stageLocalQuotients F A.zeta12 A.primitive_zeta12 T (fun q => r (Sum.inr q.val)))).val *
        archMatrixInsertion F A.zeta12 A.primitive_zeta12 m) := by
  let a := stageLocalQuotients F A.zeta12 A.primitive_zeta12 T (fun q => r (Sum.inr q.val))
  let o := rawOutside F A.zeta12 A.primitive_zeta12 T r
  have ho := rawOutside_mem F A.zeta12 A.primitive_zeta12 T r hi
  have hoa : ∀ w : InfinitePlace F, o (Sum.inl w) = 1 := fun w => Subgroup.mem_iInf.mp ho.1 w
  have hot : ∀ q ∈ T, KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (o (Sum.inr q)) = 1 := by
    intro q hq
    have he : o (Sum.inr q) = 1 := Subgroup.mem_iInf.mp ho.2 ⟨q, hq⟩
    rw [he, map_one]
  have hoc : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (o (Sum.inr q)) ∈
      pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q) := by
    intro q hq
    change KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q)
      (r (Sum.inr q) * (stageRawInsertion F A.zeta12 A.primitive_zeta12 T _ (Sum.inr q))⁻¹) ∈ _
    rw [stageRawInsertion_outside F A.zeta12 A.primitive_zeta12 T _ q hq, inv_one, mul_one]
    exact hout q hq
  let d : KPGlobalTorusFunctionData.finitePart F A.zeta12 A.primitive_zeta12 :=
    ⟨scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 o), o, ho.1, rfl⟩
  have hd : d ∈ outsideStage F A.zeta12 A.primitive_zeta12 T := ⟨o, ho, rfl⟩
  have hcomm := (outsideStage_commute_product F A.zeta12 A.primitive_zeta12 T ⟨d, hd⟩ a).eq
  have hr : scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r) =
      (finiteProductInsertion F A.zeta12 A.primitive_zeta12 T a).val * d.val := by
    have hraw : r = o * stageRawInsertion F A.zeta12 A.primitive_zeta12 T (fun q => r (Sum.inr q.val)) := by
      dsimp [o, rawOutside]; group
    conv_lhs => rw [hraw]
    rw [map_mul, map_mul, stageRawInsertion_quotient]
    exact congrArg Subtype.val hcomm
  rw [hr, mul_assoc, ← (KPLiteralScalarHCSliceCharts.archMatrixInsertion_commutes_finite F A.zeta12 A.primitive_zeta12 m d).eq,
    ← mul_assoc]
  exact hT o hoa hot hoc _

local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (j : InfinitePlace F ⊕ T) :
    AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 (nativeInducingData A P C) T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (j : InfinitePlace F ⊕ T) :
    Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 (nativeInducingData A P C) T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance

theorem extractTensor (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    ∃ x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 (nativeInducingData A P C) T),
      ∀ m a, allSlotEvaluation F A.zeta12 A.primitive_zeta12 (nativeInducingData A P C) T x m a =
      productHCScalar F A.zeta12 A.primitive_zeta12 K hK P f
        ((finiteProductInsertion F A.zeta12 A.primitive_zeta12 T a).val * archMatrixInsertion F A.zeta12 A.primitive_zeta12 m) := by
  obtain ⟨x,hx⟩ := CurrentFiniteFamily.productHCFamily_all_slot_tensor A P C K hK f T 1
  refine ⟨x, ?_⟩
  intro m a
  simpa only [OneMemClass.coe_one,one_mul] using hx m a
end DedekindZetaZeroFree.FourierContinuation.CurrentGlobalSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.ProductScalarRecovery
section






noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentNativeStage
open LiteralSource NativeScalarMixedTensorGeneration KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCFiniteDecomposition
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "M" => CurrentFiniteFamily.nativeInducingData A P C
variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
local instance (j : InfinitePlace F ⊕ T) : AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance
local instance (j : InfinitePlace F ⊕ T) : Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 M T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance

theorem nativeCoreInsertion_originalProductScalar (hT : C.exceptional ⊆ T)
    (x : PiTensorProduct ℂ (mixedSource (ι := InfinitePlace F) F A.zeta12 A.primitive_zeta12 M T))
    (r : Raw A) (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
    (hc : ∀ q, q ∉ T → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12
      (Sum.inr q) (r (Sum.inr q)) ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (m : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    originalProductScalar A P (quotientCoreEvaluator A P C (nativeCoreInsertion A P C T hT x))
      (quotientCoreEvaluator_induced A P C (nativeCoreInsertion A P C T hT x))
      (scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r) *
        archMatrixInsertion F A.zeta12 A.primitive_zeta12 m) =
      allSlotEvaluation F A.zeta12 A.primitive_zeta12 M T x m
        (stageLocalQuotients F A.zeta12 A.primitive_zeta12 T (fun q => r (Sum.inr q.val))) := by
  change originalProductScalar A P _ _
    (scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r) *
      scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12
        (sectionTuple F A.zeta12 A.primitive_zeta12 m))) = _
  rw [← map_mul,← map_mul,originalProductScalar_core]
  exact nativeCoreInsertion_product_scalar A P C T hT x r hi hc m
end DedekindZetaZeroFree.FourierContinuation.CurrentNativeStage

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Evaluation.QuotientRange
section







noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentGlobalSource
open LiteralSource CurrentNativeStage CurrentFiniteFamily NativeScalarMixedTensorGeneration
open KPAdelicCoverRestrictedProduct KPLiteralRaw KPLiteralScalarHCExtraction
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCFiniteProduct
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (j : InfinitePlace F ⊕ T) :
    AddCommGroup (mixedSource F A.zeta12 A.primitive_zeta12 (nativeInducingData A P C) T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance
local instance (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (j : InfinitePlace F ⊕ T) :
    Module ℂ (mixedSource F A.zeta12 A.primitive_zeta12 (nativeInducingData A P C) T j) := by
  cases j <;> dsimp [mixedSource] <;> infer_instance

theorem quotientCoreEvaluator_source_range
    (K : Subgroup (KPLiteralRaw.G F A.zeta12 A.primitive_zeta12))
    (hK : IwasawaCompact F A.zeta12 A.primitive_zeta12 K)
    (f : Flat F A.zeta12 A.primitive_zeta12 K) :
    ∃ x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C),
      quotientCoreEvaluator A P C x = f.val 0 := by
  obtain ⟨S, heS, hS⟩ := CurrentTailLevel.productHCSection_standard_tail
    A K hK P C f
  let T := S ∪ (bad_finite F).toFinset
  have he : C.exceptional ⊆ T := heS.trans Finset.subset_union_left
  have hb : ∀ q, Bad F q → q ∈ T := fun q hq =>
    Finset.mem_union_right S ((bad_finite F).mem_toFinset.mpr hq)
  have ht (U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hTU : T ⊆ U)
      (r : RestrictedCover F A.zeta12 A.primitive_zeta12)
      (hi : ∀ w : InfinitePlace F, r (Sum.inl w) = 1)
      (hin : ∀ q ∈ U, KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) = 1)
      (hout : ∀ q, q ∉ U → KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (r (Sum.inr q)) ∈ pglCompact F A.zeta12 A.primitive_zeta12 (Sum.inr q))
      (g : KPLiteralRaw.G F A.zeta12 A.primitive_zeta12) :
      (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val
        (g * scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 r)) =
      (productHCSection F A.zeta12 A.primitive_zeta12 K hK P f).val.val g := by
    apply hS r hi
    · intro q hq
      exact hin q (hTU (Finset.mem_union_left _ hq))
    · intro q hq
      by_cases hqU : q ∈ U
      · rw [hin q hqU]; exact Subgroup.one_mem _
      · exact hout q hqU
  obtain ⟨xT, hxT⟩ := extractTensor A P C K hK f T
  refine ⟨nativeCoreInsertion A P C T he xT, ?_⟩
  apply originalProductScalar_injective A P _ _
    (quotientCoreEvaluator_induced A P C _) (f.property.1 0)
  rw [originalProductScalar_HC A P K hK f]
  funext g
  obtain ⟨r,m,hi,hg⟩ := groupDecomposition A g
  obtain ⟨U,hTU,hrU⟩ := rawStage A T r
  have heU : C.exceptional ⊆ U := he.trans hTU
  obtain ⟨xU,hxU⟩ := extractTensor A P C K hK f U
  have hc := CurrentCoherentEnlargement.native_HC_tensors_coherent
    A P C K hK f T U he heU hTU hb (ht T (Finset.Subset.refl T)) xT xU hxT hxU
  have hcore : nativeCoreInsertion A P C T he xT = nativeCoreInsertion A P C U heU xU := by
    change RestrictedTensorSimple.stageInclusion _ _ _ _ _ = RestrictedTensorSimple.stageInclusion _ _ _ _ _
    have hi := congrArg (RestrictedTensorSimple.stageInclusion
      (Plus A P C) (plusReference A P C) (bad A P C) (fullStage A P C U heU)) hc
    exact (Module.DirectLimit.of_f ..).symm.trans hi
  rw [hcore,hg]
  rw [nativeCoreInsertion_originalProductScalar A P C U heU xU r hi]
  · rw [hxU]
    apply Eq.symm
    apply remove_tail_at_stage A P K hK f U _ r hi hrU m
    intro o hoa hin hout g
    exact congrArg (fun v => v.val.val 1) (ht U hTU o hoa hin hout g)
  · intro q hq
    exact standard_compact_mem_canonical A P C q (fun h => hq (heU h))
      (fun h => hq (hTU (hb q h))) _ (hrU q hq)
end DedekindZetaZeroFree.FourierContinuation.CurrentGlobalSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.LocalActionAlgebrasAndCommutants
section








noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources KPGlobalResidualConstruction KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (M : ∀ q, LocalImageData R q)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

abbrev actualFiniteRepresentation (q : KPFinitePlace F) :=
  actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12 q
    (M q).inducing (M q).inducing.polarization (M q).haar (M q).haar_integer

def actualLocalAlgebra (v : KPHilbert.Place F) : Subalgebra ℂ (Module.End ℂ (actualLocal R M v)) :=
  match v with
  | .inl _ => NativeComplexHCSource.algebra NativeComplexHCOperators.operators
  | .inr q => NativeRepresentationAlgebra.algebra (actualFiniteRepresentation R M q)

instance (v : KPHilbert.Place F) : Module (actualLocalAlgebra R M v) (actualLocal R M v) :=
  Module.compHom _ (actualLocalAlgebra R M v).val.toRingHom
instance (v : KPHilbert.Place F) : IsScalarTower ℂ (actualLocalAlgebra R M v) (actualLocal R M v) :=
  ⟨fun _ _ _ => rfl⟩
instance (v : KPHilbert.Place F) : SMulCommClass (actualLocalAlgebra R M v) ℂ (actualLocal R M v) :=
  ⟨fun a c x => a.val.map_smul c x⟩

theorem actualLocalAlgebra_simple (v : KPHilbert.Place F) :
    IsSimpleOrder (Submodule (actualLocalAlgebra R M v) (actualLocal R M v)) := by
  cases v with
  | inl w => exact NativeComplexHCAlgebraic.native_operators_simple
  | inr q =>
    letI := (ActualSourcePredicates.actual_images_irreducible_of_length F R.A.zeta12
      R.A.primitive_zeta12 q (M q).inducing (M q).inducing.polarization
      (M q).haar (M q).haar_integer).1.2
    exact NativeRepresentationAlgebra.simple (actualFiniteRepresentation R M q)

instance actualLocalAlgebra_nontrivial (v : KPHilbert.Place F) : Nontrivial (actualLocal R M v) := by
  letI := actualLocalAlgebra_simple R M v
  exact (Submodule.nontrivial_iff (actualLocalAlgebra R M v)).mp inferInstance

instance actualLocalAlgebra_isSimpleModule (v : KPHilbert.Place F) :
    IsSimpleModule (actualLocalAlgebra R M v) (actualLocal R M v) :=
  (isSimpleModule_iff _ _).mpr (actualLocalAlgebra_simple R M v)

theorem actualFiniteAlgebra_scalar (q : KPFinitePlace F) :
    ∀ T : Module.End (actualLocalAlgebra R M (.inr q)) (actualLocal R M (.inr q)),
      ∃ c : ℂ, ∀ f, T f = c • f := by
  let A := (M q).inducing.borel
  let P := (M q).inducing.polarization
  let ρ := actualFiniteRepresentation R M q
  letI := (ActualSourcePredicates.actual_images_irreducible_of_length F R.A.zeta12
    R.A.primitive_zeta12 q (M q).inducing P (M q).haar (M q).haar_integer).1.2
  letI : T2Space (KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :=
    (KPPGLLocalCover.finite_topological_cover F R.A.zeta12 R.A.primitive_zeta12 q
      (KPAdelicCoverRestrictedProduct.depth F R.A.zeta12 R.A.primitive_zeta12 q)
      (KPAdelicCoverRestrictedProduct.depth_admissible F R.A.zeta12 R.A.primitive_zeta12 q)).1
  have hs : SmoothRepresentation ρ := by
    intro f
    obtain ⟨J, hJ⟩ := f.val.property.2
    exact ⟨J, fun j hj => Subtype.ext (Subtype.ext (hJ j hj))⟩
  apply NativeRepresentationAlgebra.scalar_commutant_of_compact_sublevels ρ hs
    (M q).inducing.iwasawa.compact
  intro J hJ
  letI : AddCommGroup (KPLocalPrincipalSeries.sectionSpace A P .minus 0) := inferInstance
  letI := NativeLocalFixedFinite.principal_series_fixed_finite A P
    (M q).inducing.iwasawa .minus 0 J hJ
  let inc : (fixedSubmodule ρ J.toOpenSubgroup.toSubgroup) →ₗ[ℂ]
      fixedSubmodule (KPLocalPrincipalSeries.IMinus A P) J.toOpenSubgroup.toSubgroup :=
    { toFun := fun f => ⟨f.val.val, fun j => congrArg Subtype.val (f.property j)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Module.Finite.of_injective inc
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun f => f.val) h

theorem actualLocalAlgebra_scalar : RestrictedTensorSimple.ScalarCommutant
    (actualLocal R M) (fun v => actualLocalAlgebra R M v) := by
  intro v
  cases v with
  | inl w => exact NativeComplexHCAlgebraic.native_operators_scalar
  | inr q => exact actualFiniteAlgebra_scalar R M q

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.KernelStability
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources HCGeneration KPGlobalResidualConstruction
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
local notation "A" => actualLocalAlgebra R H
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem tensorSlot_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) (a b : Module.End ℂ (V i)) :
    tensorSlot i (a+b) = tensorSlot i a + tensorSlot i b := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, tensorSlot_tprod]
  exact (PiTensorProduct.tprod ℂ).map_update_add x i (a (x i)) (b (x i))

private theorem tensorSlot_smul_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) (c : ℂ) :
    tensorSlot i (c • (LinearMap.id : Module.End ℂ (V i))) = c • LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
    LinearMap.id_apply, tensorSlot_tprod]
  simpa only [Function.update_eq_self, RingHom.id_apply] using
    (PiTensorProduct.tprod ℂ).map_update_smul x i c (x i)

theorem actualCoreResidue_generator_zero (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level E) (b : StageGenerator R P C s)
    (x : RestrictedTensorSimple.Stage W s.val)
    (hx : actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s x) = 0) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s
      (actualStageGenerator R P C μ hμ s b x)) = 0 := by
  rw [actualCoreResidue_stage_generator, hx]
  cases b <;> funext g <;> simp [stageScalarGenerator, KPLiteralRaw.rightAction, actualRight]

private theorem stage_kernel_algebra (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level E) (j : s.val) (a : A j.val)
    (x : RestrictedTensorSimple.Stage W s.val)
    (hx : actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s x) = 0) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s
      (tensorSlot (V := fun k : s.val => W k.val) j a.val x)) = 0 := by
  let K := LinearMap.ker ((actualCoreResidue R P C μ hμ N).comp
    (RestrictedTensorSimple.stageInclusion W e E s))
  change x ∈ K at hx
  change tensorSlot (V := fun k : s.val => W k.val) j a.val x ∈ K
  obtain ⟨j,hj⟩ := j
  cases j with
  | inl v =>
    obtain ⟨a,ha⟩ := a
    change tensorSlot (V := fun k : s.val => W k.val) ⟨Sum.inl v,hj⟩ a x ∈ K
    change a ∈ NativeComplexHCSource.algebra NativeComplexHCOperators.operators at ha
    induction ha using Algebra.adjoin_induction generalizing x with
    | mem a ha =>
      rcases ha with ⟨k,rfl⟩ | ⟨i,rfl⟩
      · have he : actualStageGenerator R P C μ hμ s (.compact v k) =
            tensorSlot (V := fun k : s.val => W k.val) ⟨Sum.inl v,hj⟩
              (complexCoreCompactLinearMap k) := by rfl
        have hh := actualCoreResidue_generator_zero R P C μ hμ N s (.compact v k) x hx
        exact (congrArg (fun T : Module.End ℂ (RestrictedTensorSimple.Stage W s.val) =>
          actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s (T x))) he).symm.trans hh
      · have hh := actualCoreResidue_generator_zero R P C μ hμ N s
          (.lie ((actualLieIndexEquiv (F := F)).symm (v,i))) x hx
        have he : actualStageGenerator R P C μ hμ s
            (.lie ((actualLieIndexEquiv (F := F)).symm (v,i))) =
            tensorSlot (V := fun k : s.val => W k.val) ⟨Sum.inl v,hj⟩
              (NativeComplexHCOperators.operators i) := by
          let slot (wb : InfinitePlace F × Fin 6) :
              Module.End ℂ (RestrictedTensorSimple.Stage W s.val) :=
            tensorSlot (V := fun k : s.val => W k.val)
              ⟨Sum.inl wb.1, s.property (by simp [bad, ScalarAbsorption.fullBad])⟩
              (localOperation R H (Sum.inl wb.1) [.inr wb.2])
          change slot (actualLieIndexEquiv (F := F)
            ((actualLieIndexEquiv (F := F)).symm (v,i))) = slot (v,i)
          exact congrArg slot ((actualLieIndexEquiv (F := F)).apply_symm_apply (v,i))
        exact (congrArg (fun T : Module.End ℂ (RestrictedTensorSimple.Stage W s.val) =>
          actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s (T x))) he).symm.trans hh
    | algebraMap c =>
      rw [show algebraMap ℂ (Module.End ℂ complexCore) c = c • LinearMap.id from rfl,
        tensorSlot_smul_id]
      exact K.smul_mem c hx
    | add a b ha hb iha ihb =>
      rw [tensorSlot_add]
      exact K.add_mem (iha x hx) (ihb x hx)
    | mul a b ha hb iha ihb =>
      rw [show a*b = a.comp b from rfl, tensorSlot_comp]
      exact iha _ (ihb x hx)
  | inr q =>
    obtain ⟨a,ha⟩ := a
    change tensorSlot (V := fun k : s.val => W k.val) ⟨Sum.inr q,hj⟩ a x ∈ K
    change a ∈ NativeRepresentationAlgebra.algebra (actualFiniteRepresentation R H q) at ha
    induction ha using Algebra.adjoin_induction generalizing x with
    | mem a ha =>
      obtain ⟨g,rfl⟩ := ha
      obtain ⟨raw,hr⟩ := QuotientGroup.mk'_surjective
        (KPPGLLocalCover.splitScalarSubgroup F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) g
      have hh := actualCoreResidue_generator_zero R P C μ hμ N s (.finite q hj raw) x hx
      have he : actualStageGenerator R P C μ hμ s (.finite q hj raw) =
          tensorSlot (V := fun k : s.val => W k.val) ⟨Sum.inr q,hj⟩
            (actualFiniteRepresentation R H q g) := by
        change tensorSlot (V := fun k : s.val => W k.val) ⟨Sum.inr q,hj⟩
          (actualFiniteRepresentation R H q (KPPGLLocalCover.coverQuotient F R.A.zeta12
            R.A.primitive_zeta12 (Sum.inr q) raw)) = _
        exact congrArg (fun g => tensorSlot (V := fun k : s.val => W k.val)
          ⟨Sum.inr q,hj⟩ (actualFiniteRepresentation R H q g)) hr
      exact (congrArg (fun T : Module.End ℂ (RestrictedTensorSimple.Stage W s.val) =>
        actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s (T x))) he).symm.trans hh
    | algebraMap c =>
      rw [show algebraMap ℂ (Module.End ℂ (W (.inr q))) c = c • LinearMap.id from rfl,
        tensorSlot_smul_id]
      exact K.smul_mem c hx
    | add a b ha hb iha ihb =>
      rw [tensorSlot_add]
      exact K.add_mem (iha x hx) (ihb x hx)
    | mul a b ha hb iha ihb =>
      rw [show a*b = a.comp b from rfl, tensorSlot_comp]
      exact iha _ (ihb x hx)

private theorem slotAction_stage
    (s : RestrictedTensorSimple.Level E) (j : KPHilbert.Place F) (hj : j ∈ s.val)
    (a : A j) (x : RestrictedTensorSimple.Stage W s.val) :
    RestrictedTensorSimple.slotAction W (fun v => ↥(A v)) e E j a
      (RestrictedTensorSimple.stageInclusion W e E s x) =
    RestrictedTensorSimple.stageInclusion W e E s (tensorSlot (V := fun k : s.val => W k.val) ⟨j,hj⟩ a.val x) := by
  have he : (RestrictedTensorSimple.slotAction W (fun v => ↥(A v)) e E j a).comp
      (RestrictedTensorSimple.stageInclusion W e E s) =
      (RestrictedTensorSimple.stageInclusion W e E s).comp (tensorSlot (V := fun k : s.val => W k.val) ⟨j,hj⟩ a.val) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      tensorSlot_tprod]
    apply (RestrictedTensorSimple.slotAction_pure W (fun v => ↥(A v)) e E j a s hj v).trans
    apply congrArg (RestrictedTensorSimple.stageInclusion W e E s)
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext k
    by_cases hk : k = ⟨j,hj⟩
    · subst k
      simp only [Function.update_self]
      rfl
    · simp only [Function.update, dif_neg hk]
  exact LinearMap.congr_fun he x

private theorem kernel_slot_stable (N : TraceHaarTransport R)
    (j : KPHilbert.Place F) (a : A j) (x : RestrictedTensorSimple.Core W e E)
    (hx : actualCoreResidue R P C μ hμ N x = 0) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.slotAction W (fun v => ↥(A v)) e E j a x) = 0 := by
  let : Nonempty (RestrictedTensorSimple.Level E) := ⟨⟨E,le_rfl⟩⟩
  obtain ⟨s,y,hy⟩ := Module.DirectLimit.exists_of x
  change RestrictedTensorSimple.stageInclusion W e E s y = x at hy
  let t : RestrictedTensorSimple.Level E := ⟨Insert.insert j s.val,
    s.property.trans (Finset.subset_insert j s.val)⟩
  let z := RestrictedTensorSimple.transition W e E s t (Finset.subset_insert j s.val) y
  have hz : RestrictedTensorSimple.stageInclusion W e E t z = x := by
    rw [← hy]
    exact Module.DirectLimit.of_f
  have ht : j ∈ t.val := Finset.mem_insert_self j s.val
  rw [← hz, slotAction_stage]
  exact stage_kernel_algebra R P C μ hμ N t ⟨j,ht⟩ a z (hz.symm ▸ hx)

theorem actualCoreResidue_kernel_stable (N : TraceHaarTransport R)
    (a : RestrictedTensorSimple.actionAlgebra W (fun v => ↥(A v)) e E)
    (x : RestrictedTensorSimple.Core W e E)
    (hx : actualCoreResidue R P C μ hμ N x = 0) :
    actualCoreResidue R P C μ hμ N (a • x) = 0 := by
  let K := LinearMap.ker (actualCoreResidue R P C μ hμ N)
  change x ∈ K at hx
  change a.val x ∈ K
  obtain ⟨a,ha⟩ := a
  change a x ∈ K
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    obtain ⟨j,b,rfl⟩ := ha
    exact kernel_slot_stable R P C μ hμ N j b x hx
  | algebraMap c => exact K.smul_mem c hx
  | add a b ha hb iha ihb => exact K.add_mem (iha x hx) (ihb x hx)
  | mul a b ha hb iha ihb => exact iha _ (ihb x hx)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.LocalEvaluations
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources HCGeneration KPGlobalResidualConstruction
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
local notation "A" => actualLocalAlgebra R H
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem actualCoreResidue_native_slots (N : TraceHaarTransport R) :
∀ t : RestrictedTensorSimple.Level E,
    let L := (actualCoreResidue R P C μ hμ N).comp (RestrictedTensorSimple.stageInclusion _ e E t)
    (∀ (w : NumberField.InfinitePlace F) (hw : Sum.inl w ∈ t.val)
      (k : KPCplxCharacterHaar.ComplexSU2),
      ∃ a : Group R, ∀ x,
        L (tensorSlot ⟨Sum.inl w, hw⟩ (complexGenerator (Sum.inl k)) x) =
          KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a (L x)) ∧
    (∀ (w : NumberField.InfinitePlace F) (hw : Sum.inl w ∈ t.val) (b : Fin 6),
      ∃ j : Fin (KPContActualSphericalRightFieldIdentification.groupDimension F), ∀ x,
        L (tensorSlot ⟨Sum.inl w, hw⟩ (complexGenerator (Sum.inr b)) x) =
          KPContActualSphericalRightFieldIdentification.actualRight
            F R.A.zeta12 R.A.primitive_zeta12 j (L x)) ∧
    (∀ (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val) (b : LocalOperation R (Sum.inr q)),
      ∃ a : Group R, ∀ x,
        L (tensorSlot ⟨Sum.inr q, hq⟩ (localOperation R H (Sum.inr q) b) x) =
          KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a (L x)) := by
  intro t
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro w hw k
    refine ⟨complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k, ?_⟩
    intro x
    exact actualCoreResidue_stage_generator R P C μ hμ N t (.compact w k) x
  · intro w hw b
    let j := (actualLieIndexEquiv (F := F)).symm (w,b)
    refine ⟨j,?_⟩
    intro x
    have he : actualStageGenerator R P C μ hμ t (.lie j) =
        tensorSlot (V := fun k : t.val => W k.val) ⟨Sum.inl w,hw⟩
          (complexGenerator (.inr b)) := by
      let slot (wb : InfinitePlace F × Fin 6) :
          Module.End ℂ (RestrictedTensorSimple.Stage W t.val) :=
        tensorSlot (V := fun k : t.val => W k.val)
          ⟨Sum.inl wb.1,t.property (by simp [bad,ScalarAbsorption.fullBad])⟩
          (localOperation R H (Sum.inl wb.1) [.inr wb.2])
      change slot (actualLieIndexEquiv (F := F) j) = slot (w,b)
      exact congrArg slot ((actualLieIndexEquiv (F := F)).apply_symm_apply (w,b))
    exact (congrArg (fun T : Module.End ℂ (RestrictedTensorSimple.Stage W t.val) =>
      actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E t (T x))) he).symm.trans
      (actualCoreResidue_stage_generator R P C μ hμ N t (.lie j) x)
  · intro q hq a
    obtain ⟨raw,hr⟩ := QuotientGroup.mk'_surjective
      (KPPGLLocalCover.splitScalarSubgroup F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) a
    refine ⟨KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) raw),?_⟩
    intro x
    have he : actualStageGenerator R P C μ hμ t (.finite q hq raw) =
        tensorSlot (V := fun k : t.val => W k.val) ⟨Sum.inr q,hq⟩
          (localOperation R H (Sum.inr q) a) := by
      change tensorSlot (V := fun k : t.val => W k.val) ⟨Sum.inr q,hq⟩
        (localOperation R H (Sum.inr q) (KPPGLLocalCover.coverQuotient F R.A.zeta12
          R.A.primitive_zeta12 (Sum.inr q) raw)) = _
      exact congrArg (fun g => tensorSlot (V := fun k : t.val => W k.val)
        ⟨Sum.inr q,hq⟩ (localOperation R H (Sum.inr q) g)) hr
    exact (congrArg (fun T : Module.End ℂ (RestrictedTensorSimple.Stage W t.val) =>
      actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E t (T x))) he).symm.trans
      (actualCoreResidue_stage_generator R P C μ hμ N t (.finite q hq raw) x)
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Tensors.LocalCovariance
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources HCGeneration KPGlobalResidualConstruction
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
local notation "A" => actualLocalAlgebra R H
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

theorem actual_finite_covariance (N : TraceHaarTransport R) : ∀ q (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hq : Sum.inr q ∈ s.val)
    (x : ∀ p : s.val, actualLocal R (actualImageData R P C μ hμ) p) g,
    (actualCoreResidue R P C μ hμ N) (RestrictedTensorSimple.stageInclusion _ (actualReference R P C μ hμ) (bad R.A P C) s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q ((actualImageData R P C μ hμ) q).inducing ((actualImageData R P C μ hμ) q).inducing.polarization
          ((actualImageData R P C μ hμ) q).haar ((actualImageData R P C μ hμ) q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩))))) g =
    (actualCoreResidue R P C μ hμ N) (RestrictedTensorSimple.stageInclusion _ (actualReference R P C μ hμ) (bad R.A P C) s (PiTensorProduct.tprod ℂ x))
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)) := by
  intro q a s hq v g
  exact actualCoreResidue_update_finite R P C μ hμ N s q hq a v g
theorem actual_complex_covariance (N : TraceHaarTransport R) : ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hw : Sum.inl w ∈ s.val)
    (x : ∀ p : s.val, actualLocal R (actualImageData R P C μ hμ) p) g,
    (actualCoreResidue R P C μ hμ N) (RestrictedTensorSimple.stageInclusion _ (actualReference R P C μ hμ) (bad R.A P C) s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w, hw⟩
        (KPGlobalResidualConstruction.complexCoreSU2Action k (x ⟨Sum.inl w, hw⟩))))) g =
    (actualCoreResidue R P C μ hμ N) (RestrictedTensorSimple.stageInclusion _ (actualReference R P C μ hμ) (bad R.A P C) s (PiTensorProduct.tprod ℂ x))
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) := by
  intro w k t hw v g
  have hh := congrFun (actualCoreResidue_stage_generator R P C μ hμ N t
    (.compact w k) (PiTensorProduct.tprod ℂ v)) g
  change actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion _ _ _ t
    (HCGeneration.tensorSlot ⟨Sum.inl w,hw⟩
      (KPGlobalResidualConstruction.complexCoreCompactLinearMap k) (PiTensorProduct.tprod ℂ v))) g = _ at hh
  rw [HCGeneration.tensorSlot_tprod] at hh
  exact hh
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.UpperRootTensorAction
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives.CurrentFirstRoot
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion FourierContinuation.LiteralSource FourierContinuation.HCGeneration
open KPContActualSphericalRightFieldIdentification
open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def upperBasis (b : Bool) : Fin 6 := if b then 3 else 2

theorem upper_index (w : InfinitePlace F) (b : Bool) :
    actualLieIndexEquiv (F := F) (RootDerivatives.upperIndex w b) = (w,upperBasis b) := by
  cases b <;> simp [actualLieIndexEquiv,RootDerivatives.upperIndex,actualBasisReindex,
    upperBasis,finProdFinEquiv]

def rootLocal (i : ℤ) : Module.End ℂ KPGlobalResidualConstruction.complexCore :=
  (Complex.I * (4 * Real.pi : ℂ))⁻¹ •
    (complexGenerator (.inr (upperBasis false)) +
      (if i=1 then -Complex.I else Complex.I) • complexGenerator (.inr (upperBasis true)))

end DedekindZetaZeroFree.RootDerivatives.CurrentFirstRoot

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.LieActionComparison
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources FourierContinuation.HCGeneration FourierContinuation.LiteralSource
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def NativeLieComparison (M : ∀ q, LocalImageData R q)
    (e : ∀ p, actualLocal R M p) (E : Finset (KPHilbert.Place F))
    (L : RestrictedTensorSimple.Core (actualLocal R M) e E →ₗ[ℂ] Functions R) : Prop :=
  ∀ (s : RestrictedTensorSimple.Level E) (w : InfinitePlace F)
    (hw : Sum.inl w ∈ s.val) (b : Fin 6)
    (x : RestrictedTensorSimple.Stage (actualLocal R M) s.val),
    L (RestrictedTensorSimple.stageInclusion _ e E s
      (tensorSlot ⟨Sum.inl w,hw⟩ (localOperation R M (Sum.inl w) [.inr b]) x)) =
    actualRight F R.A.zeta12 R.A.primitive_zeta12
      ((actualLieIndexEquiv (F := F)).symm (w,b))
      (L (RestrictedTensorSimple.stageInclusion _ e E s x))

def SourceNativeLie {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) : Prop :=
  NativeLieComparison R D.finiteData D.references D.bad D.coreMap

variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ

theorem actualCoreResidue_nativeLie (N : TraceHaarTransport R) :
    NativeLieComparison R H e E (actualCoreResidue R P C μ hμ N) := by
  intro s w hw b x
  let i := (actualLieIndexEquiv (F := F)).symm (w,b)
  have hh := actualCoreResidue_stage_generator R P C μ hμ N s (.lie i) x
  have hi : actualLieIndexEquiv (F := F) i = (w,b) := Equiv.apply_symm_apply _ _
  have hop := congrArg
    (fun a : KPSmoothActualFlowData.B F =>
      tensorSlot (V := fun j : s.val => W j.val)
        ⟨Sum.inl a.1,s.property (by simp [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad])⟩
        (localOperation R (imageData R P C H) (Sum.inl a.1) [.inr a.2])) hi
  change actualStageGenerator R P C μ hμ s (.lie i) =
    tensorSlot (V := fun j : s.val => W j.val) ⟨Sum.inl w,hw⟩
      (localOperation R (imageData R P C H) (Sum.inl w) [.inr b]) at hop
  rw [hop] at hh
  exact hh
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ArchimedeanFirstRootTensors
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources ThetaExpansion FourierContinuation.HCGeneration CurrentFirstRoot
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local notation "W" => actualLocal R D.finiteData

def nativeArchSlot (s : RestrictedTensorSimple.Level D.bad) (w : InfinitePlace F) : s.val :=
  ⟨Sum.inl w,s.property ((D.bad_exact _).mpr (Or.inl ⟨w,rfl⟩))⟩

theorem native_upper_pure (hNative : SourceNativeLie R D)
    (s : RestrictedTensorSimple.Level D.bad) (w : InfinitePlace F)
    (x : ∀ j : s.val, W j.val) (b : Bool) :
    tensorFunction R D s (Function.update x (nativeArchSlot R D s w)
      (complexGenerator (.inr (upperBasis b)) (x (nativeArchSlot R D s w)))) =
    upperLieDerivative R w b (tensorFunction R D s x) := by
  have hh := hNative s w (nativeArchSlot R D s w).property (upperBasis b)
    (PiTensorProduct.tprod ℂ x)
  rw [tensorSlot_tprod] at hh
  have hi : (actualLieIndexEquiv (F := F)).symm (w,upperBasis b) = upperIndex w b := by
    rw [← upper_index w b, Equiv.symm_apply_apply]
  rw [hi] at hh
  rw [upperLieDerivative_actualRight]
  exact hh

def nativeRootTuple (s : RestrictedTensorSimple.Level D.bad) (w : InfinitePlace F)
    (i : ℤ) (x : ∀ j : s.val, W j.val) : ∀ j : s.val, W j.val :=
  Function.update x (nativeArchSlot R D s w) (rootLocal i (x (nativeArchSlot R D s w)))

theorem native_firstRoot_pure (hNative : SourceNativeLie R D)
    (s : RestrictedTensorSimple.Level D.bad) (w : InfinitePlace F)
    (i : ℤ) (x : ∀ j : s.val, W j.val) :
    tensorFunction R D s (nativeRootTuple R D s w i x) =
      firstRootLocalDerivative R w i (tensorFunction R D s x) := by
  unfold nativeRootTuple rootLocal
  simp only [LinearMap.smul_apply,LinearMap.add_apply]
  unfold tensorFunction
  rw [(PiTensorProduct.tprod ℂ).map_update_smul,
    (PiTensorProduct.tprod ℂ).map_update_add,
    (PiTensorProduct.tprod ℂ).map_update_smul]
  simp only [RingHom.id_apply,map_add,map_smul]
  change _ = firstRootLocalDerivative R w i (tensorFunction R D s x)
  have h0 := native_upper_pure R D hNative s w x false
  have h1 := native_upper_pure R D hNative s w x true
  unfold tensorFunction at h0 h1
  rw [h0,h1]
  rfl

def nativeRootTupleList (s : RestrictedTensorSimple.Level D.bad) (B : FirstRootCutoffs R)
    (l : List (InfinitePlace F)) (x : ∀ j : s.val, W j.val) : ∀ j : s.val, W j.val :=
  l.foldr (fun w y => nativeRootTuple R D s w (B.exponent w) y) x

theorem native_firstRoots_list (hNative : SourceNativeLie R D)
    (s : RestrictedTensorSimple.Level D.bad) (B : FirstRootCutoffs R)
    (l : List (InfinitePlace F)) (x : ∀ j : s.val, W j.val) :
    tensorFunction R D s (nativeRootTupleList R D s B l x) =
    l.foldr (fun w f => firstRootLocalDerivative R w (B.exponent w) f)
      (tensorFunction R D s x) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change tensorFunction R D s
      (nativeRootTuple R D s w (B.exponent w) (nativeRootTupleList R D s B l x)) = _
    rw [native_firstRoot_pure R D hNative, ih]
    rfl

theorem native_firstRoots_pure (hNative : SourceNativeLie R D)
    (s : RestrictedTensorSimple.Level D.bad) (B : FirstRootCutoffs R)
    (x : ∀ j : s.val, W j.val) :
    tensorFunction R D s (nativeRootTupleList R D s B
      (Finset.univ : Finset (InfinitePlace F)).toList x) =
    firstRootDerivatives R B (tensorFunction R D s x) :=
  native_firstRoots_list R D hNative s B _ x
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.DifferentialWordCyclicSpan
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources NumberField
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.RawFiniteCompact renaming smooth_translate → smooth_translate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
local notation "ρ" => KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
local notation "W" => KPContActualSphericalRightFieldIdentification.actualRightWord F R.A.zeta12 R.A.primitive_zeta12
local notation "FinG" => KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12

private theorem actualRightWord_eq_adelic
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (f : Functions R) : W w f =
      AdelicRightLieWords.actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [KPContActualSphericalRightFieldIdentification.actualRightWord, AdelicRightLieWords.actualRightWord]
    rw [ih]
    rfl

def wordRecovery {Q : AdmissibleFlatSources R} (T : Realization R Q) :
    Submodule ℂ (Functions R) where
  carrier := {f | KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f ∧
    ∀ w a, ρ a (W w f) ∈ hcHeckeSpan T}
  zero_mem' := by
    have hz := ((FiniteWhittakerProjectors.FlatFiniteSum.zero F R.A.zeta12 R.A.primitive_zeta12 ⊥).property.1 0).1
    refine ⟨hz, ?_⟩
    intro w a
    have hw : W w (0 : Functions R) = 0 := by
      simpa using SharedSource.actualRightWord_smul (F := F) (ζ := R.A.zeta12)
        (hζ := R.A.primitive_zeta12) (0 : ℂ) (0 : Functions R) hz w
    rw [hw, map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro f g hf hg
    refine ⟨smooth_add F R.A.zeta12 R.A.primitive_zeta12 f g hf.1 hg.1, ?_⟩
    intro w a
    rw [SharedSource.actualRightWord_add f g hf.1 hg.1 w, map_add]
    exact Submodule.add_mem _ (hf.2 w a) (hg.2 w a)
  smul_mem' := by
    intro c f hf
    refine ⟨smooth_smul F R.A.zeta12 R.A.primitive_zeta12 c f hf.1, ?_⟩
    intro w a
    rw [SharedSource.actualRightWord_smul c f hf.1 w, map_smul]
    exact Submodule.smul_mem _ c (hf.2 w a)

theorem theta_mem_wordRecovery {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) : T.theta v ∈ wordRecovery R T := by
  refine ⟨(T.automorphic v).1, ?_⟩
  intro w a
  exact Submodule.subset_span ⟨v,a,w,by rw [actualRightWord_eq_adelic R]⟩

theorem actualWord_append
    (u w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (f : Functions R) : W (u ++ w) f = W u (W w f) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append, KPContActualSphericalRightFieldIdentification.actualRightWord, ih]

theorem wordRecovery_word {Q : AdmissibleFlatSources R} (T : Realization R Q)
    {f : Functions R} (hf : f ∈ wordRecovery R T)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    W w f ∈ wordRecovery R T := by
  refine ⟨SharedSource.actualRightWord_smooth f hf.1 w, ?_⟩
  intro u a
  rw [← actualWord_append]
  exact hf.2 (u ++ w) a

theorem wordRecovery_finite {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (a : FinG) {f : Functions R} (hf : f ∈ wordRecovery R T) :
    ρ a.val f ∈ wordRecovery R T := by
  refine ⟨smooth_translate F R.A.zeta12 R.A.primitive_zeta12 a f hf.1, ?_⟩
  intro w b
  have hcomm : W w (ρ a.val f) = ρ a.val (W w f) := by
    simpa only [actualRightWord_eq_adelic R] using
      (_root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.actualWord_finite_translate R w a f)
  rw [hcomm, ← Module.End.mul_apply, ← map_mul]
  exact hf.2 w (b * a.val)

theorem hcHeckeSpan_le_of_word_recovery {Q Q' : AdmissibleFlatSources R}
    (T : Realization R Q) (T' : Realization R Q')
    (h : ∀ v, T.theta v ∈ wordRecovery R T') : hcHeckeSpan T ≤ hcHeckeSpan T' := by
  apply Submodule.span_le.mpr
  rintro f ⟨v,a,w,rfl⟩
  change ρ a (AdelicRightLieWords.actualRightWord F R.A.zeta12 R.A.primitive_zeta12
    w (T.theta v)) ∈ hcHeckeSpan T'
  rw [← actualRightWord_eq_adelic R]
  exact (h v).2 w a
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.TensorDifferentialCyclicity
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources NumberField KPGlobalResidualConstruction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q Q' : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T) (T' : Realization R Q')

theorem tensor_finite_slot_word_recovery (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (hx : x ⟨Sum.inr q,hq⟩ ≠ 0)
    (hm : _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ∈ wordRecovery R T')
    (z : actualLocal R D.finiteData (Sum.inr q)) :
    _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inr q,hq⟩ z) ∈ wordRecovery R T' := by
  let m := (D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad s)).compMultilinearMap
    (PiTensorProduct.tprod ℂ)
  let j : s.val := ⟨Sum.inr q,hq⟩
  let L := m.toLinearMap x j
  have hz : z ∈ Submodule.span ℂ (Set.range (fun a => _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.actualFiniteAction R D q a (x j))) := by
    rw [_root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.actualFinite_orbit_span R D q (x j) hx]
    trivial
  change L z ∈ wordRecovery R T'
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective
      (KPPGLLocalCover.splitScalarSubgroup F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) a
    change KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) b = a at hb
    rw [← hb]
    change tensorFunction R D s (Function.update x j _) ∈ _
    have he : tensorFunction R D s (Function.update x j _) =
        KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
          (DedekindZetaZeroFree.FiniteWhittakerProjectors.finiteInjection R q b) (tensorFunction R D s x) :=
      funext (fun g => D.finite_intertwining q b s hq x g)
    rw [he]
    exact wordRecovery_finite R T' ⟨_,DedekindZetaZeroFree.FiniteWhittakerProjectors.finiteInjection_mem_finitePart R q b⟩ hm
  | zero => simpa using (Submodule.zero_mem (wordRecovery R T'))
  | add z w hz hw ihz ihw => simpa only [map_add] using Submodule.add_mem _ ihz ihw
  | smul c z hz ih => simpa only [map_smul] using Submodule.smul_mem _ c ih

theorem tensor_complex_slot_word_recovery
    (B : Fin 6 → Module.End ℂ complexCore)
    (hcyc : ∀ v : complexCore, v ≠ 0 →
      Submodule.span ℂ (Set.range (fun a : NativeComplexHCSource.algebra B => a.val v)) = ⊤)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (hcompact : ∀ k z,
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩ z) ∈ wordRecovery R T' →
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩
        (complexCoreCompactLinearMap k z)) ∈ wordRecovery R T')
    (hderiv : ∀ i z,
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩ z) ∈ wordRecovery R T' →
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩ (B i z)) ∈ wordRecovery R T')
    (hx : x ⟨Sum.inl w,hw⟩ ≠ 0)
    (hm : _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ∈ wordRecovery R T') (z : complexCore) :
    _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩ z) ∈ wordRecovery R T' := by
  let m := (D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad s)).compMultilinearMap
    (PiTensorProduct.tprod ℂ)
  let L : complexCore →ₗ[ℂ] Functions R := m.toLinearMap x ⟨Sum.inl w,hw⟩
  apply complexHC_recovery B hcyc L (wordRecovery R T') hcompact hderiv
    (x ⟨Sum.inl w,hw⟩) hx
  change _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩ (x ⟨Sum.inl w,hw⟩)) ∈ wordRecovery R T'
  simpa only [Function.update_eq_self] using hm

theorem tensor_slots_word_recovery
    (B : Fin 6 → Module.End ℂ complexCore)
    (hcyc : ∀ v : complexCore, v ≠ 0 →
      Submodule.span ℂ (Set.range (fun a : NativeComplexHCSource.algebra B => a.val v)) = ⊤)
    (s : RestrictedTensorSimple.Level D.bad)
    (hcompact : ∀ (x : ∀ p : s.val, actualLocal R D.finiteData p)
      (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) k,
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ∈ wordRecovery R T' →
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩
        (complexCoreCompactLinearMap k (x ⟨Sum.inl w,hw⟩))) ∈ wordRecovery R T')
    (hderiv : ∀ (x : ∀ p : s.val, actualLocal R D.finiteData p)
      (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) i,
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ∈ wordRecovery R T' →
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩
        (B i (x ⟨Sum.inl w,hw⟩))) ∈ wordRecovery R T')
    (x y : ∀ p : s.val, actualLocal R D.finiteData p)
    (C : Finset s.val) (hy : ∀ p ∈ C, y p ≠ 0)
    (hm : tensorFunction R D s y ∈ wordRecovery R T') :
    tensorFunction R D s (fun p => if p ∈ C then x p else y p) ∈ wordRecovery R T' := by
  induction C using Finset.induction_on with
  | empty => simpa using hm
  | @insert j C hj ih =>
    let u := fun p : s.val => if p ∈ C then x p else y p
    have hu := ih (fun p hp => hy p (Finset.mem_insert_of_mem hp))
    have hj0 : u j ≠ 0 := by
      simpa [u,hj] using hy j (Finset.mem_insert_self _ _)
    have he : (fun p : s.val => if p ∈ insert j C then x p else y p) =
        Function.update u j (x j) := by
      funext p
      by_cases hp : p = j
      · subst p; simp
      · simp [u,hp,Function.update_of_ne hp]
    rw [he]
    obtain ⟨j,hjmem⟩ := j
    cases j with
    | inr q =>
      exact tensor_finite_slot_word_recovery R D T' s u q hjmem hj0 hu _
    | inl w =>
      apply tensor_complex_slot_word_recovery R D T' B hcyc s u w hjmem
        (fun k z hz => ?_) (fun i z hz => ?_) hj0 hu
      · have h := hcompact (Function.update u ⟨Sum.inl w,hjmem⟩ z) w hjmem k hz
        simpa only [Function.update_self, Function.update_idem] using h
      · have h := hderiv (Function.update u ⟨Sum.inl w,hjmem⟩ z) w hjmem i hz
        simpa only [Function.update_self, Function.update_idem] using h

theorem tensor_stage_word_recovery
    (B : Fin 6 → Module.End ℂ complexCore)
    (hcyc : ∀ v : complexCore, v ≠ 0 →
      Submodule.span ℂ (Set.range (fun a : NativeComplexHCSource.algebra B => a.val v)) = ⊤)
    (s : RestrictedTensorSimple.Level D.bad)
    (hcompact : ∀ (x : ∀ p : s.val, actualLocal R D.finiteData p)
      (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) k,
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ∈ wordRecovery R T' →
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩
        (complexCoreCompactLinearMap k (x ⟨Sum.inl w,hw⟩))) ∈ wordRecovery R T')
    (hderiv : ∀ (x : ∀ p : s.val, actualLocal R D.finiteData p)
      (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) i,
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ∈ wordRecovery R T' →
      _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w,hw⟩
        (B i (x ⟨Sum.inl w,hw⟩))) ∈ wordRecovery R T')
    (y : ∀ p : s.val, actualLocal R D.finiteData p) (hy : ∀ p, y p ≠ 0)
    (hm : _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s y ∈ wordRecovery R T')
    (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ∈ wordRecovery R T' := by
  simpa [_root_.DedekindZetaZeroFree.RootDerivatives.tensorFunction,
    _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction] using
    tensor_slots_word_recovery R D T' B hcyc s hcompact hderiv x y
    Finset.univ (fun p _ => hy p) hm

end DedekindZetaZeroFree.RootDerivatives

end

end
