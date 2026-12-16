-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0338
public import DZ436.P0343
public import DZ436.P0270
public import DZ436.P0342

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ComplexWhittakerUniqueness
section






namespace DedekindZetaZeroFree.KPCplxWhittakerUnique

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage MeasureTheory

def whittakerSpace (β : ℂˣ) (ψ : AddChar ℂ Circle) :
    Submodule ℂ (Theta β →L[ℂ] ℂ) where
  carrier := {L | ∀ (t : ℂ) (h : Theta β),
    L (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) h) =
      (ψ t : ℂ) * L h}
  zero_mem' := by simp
  add_mem' := by
    intro L M hL hM t h
    simp only [ContinuousLinearMap.add_apply, hL t h, hM t h, mul_add]
  smul_mem' := by
    intro c L hL t h
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hL t h]
    ring

@[simp] theorem mem_whittakerSpace (β : ℂˣ) (ψ : AddChar ℂ Circle)
    (L : Theta β →L[ℂ] ℂ) :
    L ∈ whittakerSpace β ψ ↔ ∀ (t : ℂ) (h : Theta β),
      L (imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) h) =
        (ψ t : ℂ) * L h := Iff.rfl

noncomputable def jacquetIntegrand (ψ : AddChar ℂ Circle)
    (f : PrincipalSeries positiveParameter) (x : ℂ) : ℂ :=
  (ψ (-x) : ℂ) * openCoordinate f x

noncomputable def jacquetIntegral (β : ℂˣ) (ψ : AddChar ℂ Circle)
    (f : PrincipalSeries positiveParameter) : ℂ :=
  ∫ x : ℂ, jacquetIntegrand ψ f x ∂characterHaar β

private theorem source_whittaker_spanning (γ : ℂˣ) (hne : character (γ : ℂ) ≠ 1)
    (L : PrincipalSeries positiveParameter →L[ℂ] ℂ)
    (hL : KPCplxClosedCellJets.IsEigenDistribution positiveParameter (character (γ : ℂ)) L) :
    ∃ a : ℂ, L = a • KPCplxJacquetFunctional.jacquetFunctional γ := by
  obtain ⟨a, _, hs⟩ := KPCplxOpenCellDistributions.equivariant_functional_open_cell γ L hL
  have he : KPCplxClosedCellJets.IsEigenDistribution positiveParameter (character (γ : ℂ))
      (L - a • KPCplxJacquetFunctional.jacquetFunctional γ) := by
    intro t f
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hL t f, KPCplxJacquetFunctional.jacquetFunctional_covariance]
    ring
  exact ⟨a, sub_eq_zero.mp
    (KPCplxClosedCellJets.closed_cell_no_nontrivial_eigen_distribution _ hne _ hs he)⟩

private theorem jacquet_rescale (β γ : ℂˣ) (f : PrincipalSeries positiveParameter) :
    jacquetIntegral β (character (γ : ℂ)) f =
      ((characterScale β / characterScale γ : ℝ) : ℂ) *
        KPCplxJacquetFunctional.jacquetFunctional γ f := by
  have hdβ : 0 ≤ characterScale β / (2 * Real.pi) :=
    le_of_lt (div_pos (characterScale_pos β) (by positivity))
  have hdγ : 0 ≤ characterScale γ / (2 * Real.pi) :=
    le_of_lt (div_pos (characterScale_pos γ) (by positivity))
  change (∫ x : ℂ, (character (γ : ℂ) (-x) : ℂ) * f (weyl * upperUnipotent x)
    ∂(ENNReal.ofReal (characterScale β / (2 * Real.pi)) • euclideanArea)) = _
  rw [KPCplxJacquetFunctional.jacquetFunctional_apply]
  unfold characterHaar
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hdβ,
    ENNReal.toReal_ofReal hdγ]
  change ((characterScale β / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ x : ℂ, (character (γ : ℂ) (-x) : ℂ) * f (weyl * upperUnipotent x) ∂euclideanArea) =
    ((characterScale β / characterScale γ : ℝ) : ℂ) *
    (((characterScale γ / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ x : ℂ, f (weyl * upperUnipotent x) * (character (γ : ℂ) (-x) : ℂ) ∂euclideanArea)
  rw [show (fun x : ℂ => (character (γ : ℂ) (-x) : ℂ) * f (weyl * upperUnipotent x)) =
    (fun x : ℂ => f (weyl * upperUnipotent x) * (character (γ : ℂ) (-x) : ℂ)) by
      funext x; exact mul_comm _ _]
  push_cast
  have hg : (characterScale γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (characterScale_pos γ).ne'
  field_simp

theorem transported_jacquet_generator (β : ℂˣ) (ψ : AddChar ℂ Circle)
    (hψ : Continuous ψ) (hne : ψ ≠ 1) :
    ∃ lambdaTheta : Theta β →L[ℂ] ℂ,
      lambdaTheta ≠ 0 ∧
      lambdaTheta ∈ whittakerSpace β ψ ∧
      (∀ f : PrincipalSeries positiveParameter,
        lambdaTheta (intertwinerToImage β f) = jacquetIntegral β ψ f) ∧
      whittakerSpace β ψ = Submodule.span ℂ {lambdaTheta} := by
  obtain ⟨γ, hγ⟩ := character_classification ψ hψ hne
  have hchar : ψ = character (γ : ℂ) := by
    ext x
    exact congrArg (fun z : Circle => (z : ℂ)) (hγ x)
  subst ψ
  obtain ⟨e, he, _⟩ := standardIntertwiner_topological_image_isomorphism β
  let c : ℂ := ((characterScale β / characterScale γ : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos
    (characterScale_pos β) (characterScale_pos γ)).ne'
  let J := KPCplxJacquetFunctional.jacquetFunctional γ
  let L0 : Theta β →L[ℂ] ℂ := (c • J).comp e.symm.toContinuousLinearMap
  have hnorm (f : PrincipalSeries positiveParameter) : L0 (e f) = c * J f := by
    simp [L0, smul_eq_mul]
  have hequiv (t : ℂ) (f : PrincipalSeries positiveParameter) :
      imageAction β (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) (e f) =
        e (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) := by
    rw [he f, he]
    exact (intertwinerToImage_equivariant β _ f).symm
  have hmem : L0 ∈ whittakerSpace β (character (γ : ℂ)) := by
    intro t h
    obtain ⟨f, rfl⟩ := e.surjective h
    rw [hequiv, hnorm, hnorm]
    change c * KPCplxJacquetFunctional.jacquetFunctional γ
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) =
      (character (γ : ℂ) t : ℂ) * (c * KPCplxJacquetFunctional.jacquetFunctional γ f)
    rw [KPCplxJacquetFunctional.jacquetFunctional_covariance]
    ring
  have hnonzero : L0 ≠ 0 := by
    intro hz
    apply KPCplxJacquetFunctional.jacquetFunctional_ne_zero γ
    ext f
    have hh := hnorm f
    rw [hz, ContinuousLinearMap.zero_apply] at hh
    have hJ := (mul_eq_zero.mp hh.symm).resolve_left hc
    exact hJ
  refine ⟨L0, hnonzero, hmem, ?_, ?_⟩
  · intro f
    rw [← he f, hnorm]
    exact (jacquet_rescale β γ f).symm
  · apply le_antisymm
    · intro L hL
      let Ls : PrincipalSeries positiveParameter →L[ℂ] ℂ := L.comp e.toContinuousLinearMap
      have hs : KPCplxClosedCellJets.IsEigenDistribution positiveParameter (character (γ : ℂ)) Ls := by
        intro t f
        change L (e (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f)) =
          (character (γ : ℂ) t : ℂ) * L (e f)
        rw [← hequiv]
        exact hL t (e f)
      obtain ⟨a, ha⟩ := source_whittaker_spanning γ hne Ls hs
      have hLa : L = (a / c) • L0 := by
        ext h
        obtain ⟨f, rfl⟩ := e.surjective h
        have hh := congrArg (fun T : PrincipalSeries positiveParameter →L[ℂ] ℂ => T f) ha
        change L (e f) = a * J f at hh
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hnorm, hh]
        field_simp
      rw [hLa]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton L0))
    · exact Submodule.span_le.mpr (by
        intro L hL
        rw [Set.mem_singleton_iff] at hL
        subst L
        exact hmem)

private theorem dimension_span_singleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : V) (hv : v ≠ 0) :
    Module.rank ℂ (Submodule.span ℂ {v}) = 1 ∧
      Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := by
  have hf := finrank_span_singleton (K := ℂ) hv
  exact ⟨Module.rank_eq_one_iff_finrank_eq_one.mpr hf, hf⟩

theorem whittaker_dimension_one (β : ℂˣ) (ψ : AddChar ℂ Circle)
    (hψ : Continuous ψ) (hne : ψ ≠ 1) :
    Module.rank ℂ (whittakerSpace β ψ) = 1 ∧
      Module.finrank ℂ (whittakerSpace β ψ) = 1 := by
  obtain ⟨L, hL, _, _, hspan⟩ := transported_jacquet_generator β ψ hψ hne
  letI : AddCommGroup (Theta β →L[ℂ] ℂ) :=
    @ContinuousLinearMap.addCommGroup ℂ _ ℂ _ (Theta β) _ _ ℂ _ _ _ _ (RingHom.id ℂ) _
  rw [hspan]
  exact dimension_span_singleton L hL

end DedekindZetaZeroFree.KPCplxWhittakerUnique

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.InducedAmplitudeDerivativeBounds
section








section

noncomputable section

namespace DedekindZetaZeroFree.ThetaArchInducedMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPCplxRotatedKernelEstimates MeasureTheory Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

def rotatedAmplitude (β : ℂˣ) (κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (u : ℂˣ) (ρ : ℝ) (x : ℂ) : ℂ :=
  (κ : ℂ) * (characterScale β / (2 * Real.pi) : ℂ) *
    f (weyl * upperUnipotent ((characterRotation β : ℂ) * x) *
      diagonal (radialUnit ρ u) * weyl)

def radiusLogDerivative (A : ℝ → ℂ → ℂ) : ℝ → ℂ → ℂ :=
  fun ρ x => (ρ : ℂ) * deriv (fun r : ℝ => A r x) ρ

def amplitudeDerivative (β : ℂˣ) (κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (u : ℂˣ)
    (j h : ℕ) (ρ : ℝ) (x : ℂ) : ℂ :=
  ((horizontalRealDerivative^[h])
    ((radiusLogDerivative^[j]) (rotatedAmplitude β κ f u))) ρ x

def HasInducedAmplitudeEstimates (β : ℂˣ) (κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) : Prop :=
  (∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 →
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => rotatedAmplitude β κ f u p.1 p.2)
      {p | 0 < p.1}) ∧
  (∀ (j h : ℕ), j ≤ 2 → ∃ C : ℝ, 0 < C ∧
    ∀ (u : ℂˣ) (ρ : ℝ) (x : ℂ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
      ‖amplitudeDerivative β κ f u j h ρ x‖ ≤
        C * Real.rpow ρ (4 / 3 : ℝ) *
          Real.rpow (ρ ^ 2 + ‖x‖ ^ 2) (-(4 / 3 : ℝ) - (h : ℝ) / 2)) ∧
  (∀ (j h : ℕ), j ≤ 2 → ∀ (u : ℂˣ) (ρ : ℝ),
    ‖(u : ℂ)‖ = 1 → 0 < ρ →
      Integrable (amplitudeDerivative β κ f u j h ρ) euclideanArea ∧
      ∀ b : ℝ,
        Integrable (fun t : ℝ => amplitudeDerivative β κ f u j h ρ ⟨t, b⟩) ∧
        Tendsto (fun t : ℝ => amplitudeDerivative β κ f u j h ρ ⟨t, b⟩)
          atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ => amplitudeDerivative β κ f u j h ρ ⟨t, b⟩)
          atBot (𝓝 0))

theorem rotated_jacquet_integral (β κ : ℂˣ) (f : PrincipalSeries positiveParameter) (u : ℂˣ) (ρ : ℝ) :
    (κ : ℂ) * KPCplxJacquetFunctional.jacquetIntegral β
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk (diagonal (radialUnit ρ u) * weyl)) f) =
    ∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
      rotatedAmplitude β κ f u ρ x ∂euclideanArea := by
  let g := KPCplxPrincipalSeriesCharts.pi positiveParameter
    (Matrix.ProjGenLinGroup.mk (diagonal (radialUnit ρ u) * weyl)) f
  let F := fun x : ℂ => g (weyl * upperUnipotent x) *
    (character (β : ℂ) (-x) : ℂ)
  have hrot : (∫ x : ℂ, F x ∂characterHaar β) =
      ∫ x : ℂ, F ((characterRotation β : ℂ) * x) ∂characterHaar β := by
    have hi := (KPCplxJacquetFunctional.jacquetIntegral_integrable β g).aestronglyMeasurable
    have hm : Measure.map (fun x : ℂ => (characterRotation β : ℂ) * x)
      (characterHaar β) = characterHaar β := characterHaar_rotation β
    have hi' : AEStronglyMeasurable F (Measure.map
        (fun x : ℂ => (characterRotation β : ℂ) * x) (characterHaar β)) := by
      rw [hm]; exact hi
    have hh := integral_map (μ := characterHaar β)
      (φ := fun x : ℂ => (characterRotation β : ℂ) * x)
      (by fun_prop : Measurable (fun x : ℂ => (characterRotation β : ℂ) * x)).aemeasurable hi'
    rw [hm] at hh
    exact hh
  change (κ : ℂ) * (∫ x : ℂ, F x ∂characterHaar β) = _
  rw [hrot, characterHaar, integral_smul_measure, ENNReal.toReal_ofReal
    (le_of_lt (div_pos (characterScale_pos β) (by positivity)))]
  simp only [Complex.real_smul]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hc : (character (β : ℂ) (-((characterRotation β : ℂ) * x)) : ℂ) =
      Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) := by
    rw [show -((characterRotation β : ℂ) * x) = (characterRotation β : ℂ) * (-x) by ring,
      character_rotated, Circle.coe_exp]
    simp only [Complex.neg_re]
    congr 1
    push_cast
    ring
  dsimp [F, g, rotatedAmplitude]
  rw [hc]
  change (κ : ℂ) * (((characterScale β / (2 * Real.pi) : ℝ) : ℂ) *
    (f ((weyl * upperUnipotent ((characterRotation β : ℂ) * x)) *
      (diagonal (radialUnit ρ u) * weyl)) * _)) = _
  simp only [mul_assoc, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma sliceEnvelopeReal_integrable (h : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (fun t : ℝ => ρ ^ (4 / 3 : ℝ) *
      (ρ ^ 2 + t ^ 2) ^ (-(4 / 3 : ℝ) - (h : ℝ) / 2)) := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < (8 / 3 : ℝ) + (h : ℝ) := by
    simp only [Module.finrank_self, Nat.cast_one]
    have hn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖ ^ 2) ^
      (-(4 / 3 : ℝ) - (h : ℝ) / 2)) := by
    convert (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr) using 1 <;> ring
  have hj := (hi.comp_smul (inv_ne_zero hρ.ne')).const_mul
    (ρ ^ (-(4 / 3 : ℝ) - (h : ℝ)))
  apply hj.congr (Eventually.of_forall fun t => ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ),
    Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have he : ρ ^ 2 + t ^ 2 = ρ ^ 2 * (1 + (ρ⁻¹ * t) ^ 2) := by
    field_simp
  rw [he, Real.mul_rpow (sq_nonneg ρ) (by positivity)]
  rw [← Real.rpow_natCast_mul hρ.le, ← mul_assoc, ← Real.rpow_add hρ]
  congr 1
  ring

private lemma sliceEnvelope_integrable (h : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (b : ℝ) :
    Integrable (fun t : ℝ => rationalEnvelope h ρ ⟨t, b⟩) := by
  have hi := sliceEnvelopeReal_integrable h ρ hρ
  have hm : Continuous (fun t : ℝ => rationalEnvelope h ρ ⟨t, b⟩) := by
    unfold rationalEnvelope
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).comp
    simp only [Complex.sq_norm, Complex.normSq_mk]
    fun_prop
  apply hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  unfold rationalEnvelope
  have he : ρ ^ 2 + t ^ 2 ≤ ρ ^ 2 + ‖(⟨t, b⟩ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    nlinarith [sq_nonneg b]
  have hp := Real.rpow_le_rpow_of_nonpos
    (show 0 < ρ ^ 2 + t ^ 2 by positivity) he
    (show -(4 / 3 : ℝ) - (h : ℝ) / 2 ≤ 0 by
      have hn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
      linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hρ.le _)

private lemma sliceEnvelope_tendsto_atTop (h : ℕ) (ρ b : ℝ) :
    Tendsto (fun t : ℝ => rationalEnvelope h ρ ⟨t, b⟩) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => ρ ^ 2 + ‖(⟨t, b⟩ : ℂ)‖ ^ 2) atTop atTop := by
    simp only [Complex.sq_norm, Complex.normSq_mk]
    have hh : Tendsto (fun t : ℝ => t * t) atTop atTop := by
      simpa only [pow_two] using (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide) :
        Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
    exact (tendsto_const_nhds.add_atTop (hh.atTop_add tendsto_const_nhds))
  have hp := (tendsto_rpow_neg_atTop (show 0 < (4 / 3 : ℝ) + (h : ℝ) / 2 by
    have hn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith)).comp ht
  convert hp.const_mul (ρ ^ (4 / 3 : ℝ)) using 1 <;> simp [rationalEnvelope, neg_add_rev, sub_eq_add_neg, add_comm]

private lemma sliceEnvelope_tendsto_atBot (h : ℕ) (ρ b : ℝ) :
    Tendsto (fun t : ℝ => rationalEnvelope h ρ ⟨t, b⟩) atBot (𝓝 0) := by
  have hh := (sliceEnvelope_tendsto_atTop h ρ b).comp tendsto_neg_atBot_atTop
  convert hh using 1
  funext t
  unfold rationalEnvelope
  simp only [Function.comp_apply, Complex.sq_norm, Complex.normSq_mk, neg_mul_neg]

lemma regularity_of_bound (h : ℕ) (ρ C : ℝ) (hρ : 0 < ρ)
    (F : ℂ → ℂ) (hm : AEStronglyMeasurable F KPCplxCharacterHaar.euclideanArea)
    (hs : ∀ b : ℝ, AEStronglyMeasurable (fun t : ℝ => F ⟨t, b⟩) volume)
    (hb : ∀ x : ℂ, ‖F x‖ ≤ C * rationalEnvelope h ρ x) :
    Integrable F KPCplxCharacterHaar.euclideanArea ∧
    ∀ b : ℝ, Integrable (fun t : ℝ => F ⟨t, b⟩) ∧
      Tendsto (fun t : ℝ => F ⟨t, b⟩) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => F ⟨t, b⟩) atBot (𝓝 0) := by
  refine ⟨((rationalEnvelope_integrable h ρ hρ).const_mul C).mono' hm
    (Eventually.of_forall hb), ?_⟩
  intro b
  refine ⟨((sliceEnvelope_integrable h ρ hρ b).const_mul C).mono' (hs b)
    (Eventually.of_forall fun t => hb ⟨t, b⟩), ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => hb ⟨t, b⟩)
      (by simpa using (sliceEnvelope_tendsto_atTop h ρ b).const_mul C)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => hb ⟨t, b⟩)
      (by simpa using (sliceEnvelope_tendsto_atBot h ρ b).const_mul C)

private lemma matrixFunction_coe (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Matrix (Fin 2) (Fin 2) ℂ) = f g := by
  unfold matrixFunction
  have hd : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [dif_pos hd]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private lemma smoothEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (f : PrincipalSeries s) (q : E → ComplexGL2) (p : E)
    (hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (q x : Matrix (Fin 2) (Fin 2) ℂ)) p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => f (q x)) p := by
  have hf := ((principalSeries_mem_iff s f).mp f.property).2
  have hd : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by
    simp_rw [Matrix.det_fin_two]
    fun_prop
  have ho : IsOpen {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0} :=
    isOpen_ne.preimage hd
  have hs := hf.contDiffAt (ho.mem_nhds (Matrix.GeneralLinearGroup.det (q p)).ne_zero)
  simpa only [Function.comp_def, matrixFunction_coe] using hs.comp p hq

private lemma smoothMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q r : E → ComplexGL2) (p : E)
    (hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (q x : Matrix (Fin 2) (Fin 2) ℂ)) p)
    (hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (r x : Matrix (Fin 2) (Fin 2) ℂ)) p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (q x * r x : Matrix (Fin 2) (Fin 2) ℂ)) p := by
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (q x : Matrix (Fin 2) (Fin 2) ℂ) *
    (r x : Matrix (Fin 2) (Fin 2) ℂ)) p
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  intro l hl
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp hq i) l).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp hr l) j)

private lemma smoothUnip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E → ℂ) (p : E) (hz : ContDiffAt ℝ (⊤ : ℕ∞) z p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (upperUnipotent (z x) : Matrix (Fin 2) (Fin 2) ℂ)) p := by
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun x => !![1, z x; 0, 1]) p
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp <;> first | exact contDiffAt_const | exact hz

private lemma smoothRadialDiag (u : ℂˣ) (p : ℝ × ℂ) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℂ =>
      (diagonal (radialUnit z.1 u) : Matrix (Fin 2) (Fin 2) ℂ)) p := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℂ => !![(z.1 : ℂ) * (u : ℂ), 0; 0, 1]) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact contDiff_const | exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  apply hm.contDiffAt.congr_of_eventuallyEq
  have he : ∀ᶠ z : ℝ × ℂ in nhds p, 0 < z.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hp
  filter_upwards [he] with z hz
  change !![(radialUnit z.1 u : ℂ), 0; 0, 1] = _
  simp only [radialUnit, dif_pos hz, Units.val_mk0]

private lemma smoothRadial (F : ℝ → ℂ → ℂ)
    (hf : ∀ p : ℝ × ℂ, 0 < p.1 → ContDiffAt ℝ (⊤ : ℕ∞) F.uncurry p) :
    ∀ p : ℝ × ℂ, 0 < p.1 → ContDiffAt ℝ (⊤ : ℕ∞) (radiusLogDerivative F).uncurry p := by
  intro p hp
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℂ) × ℝ => F z.2 z.1.2) (p, p.1) := by
    exact (hf p hp).comp (p, p.1) (contDiffAt_snd.prodMk (contDiffAt_snd.comp (p, p.1) contDiffAt_fst))
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℂ => deriv (fun t : ℝ => F t z.2) z.1) p := by
    simpa only [fderiv_apply_one_eq_deriv] using
      ((ContDiffAt.fderiv (f := fun z : ℝ × ℂ => fun t : ℝ => F t z.2)
        (g := Prod.fst) (m := (⊤ : ℕ∞)) hs contDiffAt_fst (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℝ))))
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
    contDiffAt_fst).mul hd)

private lemma smoothHorizontal (F : ℝ → ℂ → ℂ)
    (hf : ∀ p : ℝ × ℂ, 0 < p.1 → ContDiffAt ℝ (⊤ : ℕ∞) F.uncurry p) :
    ∀ p : ℝ × ℂ, 0 < p.1 → ContDiffAt ℝ (⊤ : ℕ∞) (horizontalRealDerivative F).uncurry p := by
  intro p hp
  have hmk : ContDiff ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℂ) × ℝ => (z.1.1, (⟨z.2, z.1.2.im⟩ : ℂ))) := by
    exact (contDiff_fst.fst).prodMk (by
      have hm := (Complex.ofRealCLM.contDiff.comp (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℂ) × ℝ => z.2))).add
        ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_fst.snd)).mul (contDiff_const (c := Complex.I)))
      convert hm using 1
      funext z
      apply Complex.ext <;> simp)
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℂ) × ℝ => F z.1.1 ⟨z.2, z.1.2.im⟩) (p, p.2.re) := by
    exact (hf p hp).comp (p, p.2.re) hmk.contDiffAt
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℂ => z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℂ => deriv (fun t : ℝ => F z.1 ⟨t, z.2.im⟩) z.2.re) p
  simpa only [fderiv_apply_one_eq_deriv] using
    ((ContDiffAt.fderiv (f := fun z : ℝ × ℂ => fun t : ℝ => F z.1 ⟨t, z.2.im⟩)
      (g := fun z => z.2.re) (m := (⊤ : ℕ∞)) hs hg.contDiffAt (by simp)).clm_apply
      (contDiffAt_const (c := (1 : ℝ))))

lemma rotatedAmplitude_contDiffAt (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (u : ℂˣ)
    (p : ℝ × ℂ) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℂ => rotatedAmplitude β κ f u z.1 z.2) p := by
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℂ =>
      (weyl * upperUnipotent ((characterRotation β : ℂ) * z.2) *
        diagonal (radialUnit z.1 u) * weyl : Matrix (Fin 2) (Fin 2) ℂ)) p := by
    apply smoothMul
      (fun z : ℝ × ℂ => weyl * upperUnipotent ((characterRotation β : ℂ) * z.2) *
        diagonal (radialUnit z.1 u)) (fun _ => weyl) p
    · apply smoothMul
        (fun z : ℝ × ℂ => weyl * upperUnipotent ((characterRotation β : ℂ) * z.2))
        (fun z => diagonal (radialUnit z.1 u)) p
      · apply smoothMul (fun _ => weyl)
          (fun z : ℝ × ℂ => upperUnipotent ((characterRotation β : ℂ) * z.2)) p
        · exact contDiffAt_const
        · apply smoothUnip
          exact contDiffAt_const.mul contDiffAt_snd
      · exact smoothRadialDiag u p hp
    · exact contDiffAt_const
  exact contDiffAt_const.mul (smoothEval positiveParameter f _ p hq)

lemma amplitudeDerivative_contDiffAt (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (u : ℂˣ)
    (j h : ℕ) (p : ℝ × ℂ) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℂ => amplitudeDerivative β κ f u j h z.1 z.2) p := by
  have hr : ∀ j : ℕ, ∀ p : ℝ × ℂ, 0 < p.1 →
      ContDiffAt ℝ (⊤ : ℕ∞)
        ((radiusLogDerivative^[j]) (rotatedAmplitude β κ f u)).uncurry p := by
    intro j
    induction j with
    | zero => exact rotatedAmplitude_contDiffAt β κ f u
    | succ j hj =>
      simpa only [Function.iterate_succ_apply'] using smoothRadial _ hj
  have hh : ∀ h : ℕ, ∀ p : ℝ × ℂ, 0 < p.1 →
      ContDiffAt ℝ (⊤ : ℕ∞) ((horizontalRealDerivative^[h])
        ((radiusLogDerivative^[j]) (rotatedAmplitude β κ f u))).uncurry p := by
    intro h
    induction h with
    | zero => exact hr j
    | succ h hh =>
      simpa only [Function.iterate_succ_apply'] using smoothHorizontal _ hh
  exact hh h p hp

lemma amplitudeDerivative_continuous (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (u : ℂˣ)
    (j h : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (amplitudeDerivative β κ f u j h ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((amplitudeDerivative_contDiffAt β κ f u j h (ρ, x) hρ).continuousAt).comp
    (continuous_const.prodMk continuous_id).continuousAt

lemma hasInducedAmplitudeEstimates_of_bounds
    (β κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (hSmooth : ∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => rotatedAmplitude β κ f u p.1 p.2)
        {p | 0 < p.1})
    (hBound : ∀ (j h : ℕ), j ≤ 2 → ∃ C : ℝ, 0 < C ∧
      ∀ (u : ℂˣ) (ρ : ℝ) (x : ℂ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
        ‖amplitudeDerivative β κ f u j h ρ x‖ ≤
          C * Real.rpow ρ (4 / 3 : ℝ) *
            Real.rpow (ρ ^ 2 + ‖x‖ ^ 2) (-(4 / 3 : ℝ) - (h : ℝ) / 2))
    (hMeas : ∀ (j h : ℕ), j ≤ 2 → ∀ (u : ℂˣ) (ρ : ℝ),
      ‖(u : ℂ)‖ = 1 → 0 < ρ →
        AEStronglyMeasurable (amplitudeDerivative β κ f u j h ρ) euclideanArea ∧
        ∀ b : ℝ, AEStronglyMeasurable
          (fun t : ℝ => amplitudeDerivative β κ f u j h ρ ⟨t, b⟩) volume) :
    HasInducedAmplitudeEstimates β κ f := by
  refine ⟨hSmooth, hBound, ?_⟩
  intro j h hj u ρ hu hρ
  obtain ⟨C, _, hC⟩ := hBound j h hj
  obtain ⟨hm, hs⟩ := hMeas j h hj u ρ hu hρ
  apply regularity_of_bound h ρ C hρ _ hm hs
  intro x
  simpa only [rationalEnvelope, mul_assoc, Real.rpow_eq_pow] using hC u ρ x hu hρ

lemma hasInducedAmplitudeEstimates_of_pointwise_bounds
    (β κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (hBound : ∀ (j h : ℕ), j ≤ 2 → ∃ C : ℝ, 0 < C ∧
      ∀ (u : ℂˣ) (ρ : ℝ) (x : ℂ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
        ‖amplitudeDerivative β κ f u j h ρ x‖ ≤
          C * Real.rpow ρ (4 / 3 : ℝ) *
            Real.rpow (ρ ^ 2 + ‖x‖ ^ 2) (-(4 / 3 : ℝ) - (h : ℝ) / 2)) :
    HasInducedAmplitudeEstimates β κ f := by
  refine hasInducedAmplitudeEstimates_of_bounds β κ f ?_ hBound ?_
  · intro u hu p hp
    exact (rotatedAmplitude_contDiffAt β κ f u p hp).contDiffWithinAt
  · intro j h hj u ρ hu hρ
    have hc := amplitudeDerivative_continuous β κ f u j h ρ hρ
    refine ⟨hc.aestronglyMeasurable, fun b => ?_⟩
    have hslice : Continuous (fun t : ℝ => (⟨t, b⟩ : ℂ)) := by
      have hm := Complex.ofRealCLM.continuous.add
        (continuous_const (y := (b : ℂ) * Complex.I))
      convert hm using 1
      funext t
      apply Complex.ext <;> simp
    exact (hc.comp hslice).aestronglyMeasurable

end DedekindZetaZeroFree.ThetaArchInducedMajorant

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.AmplitudeIntegralBounds
section






noncomputable section

namespace DedekindZetaZeroFree.ThetaArchInducedMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxRotatedKernelEstimates
open MeasureTheory

lemma exists_integrable_norm_amplitudeDerivative_le
    (β κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (hf : HasInducedAmplitudeEstimates β κ f) (j h : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂˣ) (ρ : ℝ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
      Integrable (fun x : ℂ => ‖amplitudeDerivative β κ f u j h ρ x‖) euclideanArea ∧
      (∫ x : ℂ, ‖amplitudeDerivative β κ f u j h ρ x‖ ∂euclideanArea) ≤
        C * ρ ^ ((2 / 3 : ℝ) - (h : ℝ)) := by
  obtain ⟨C, _, hb⟩ := hf.2.1 j h hj
  let D := C * (∫ x : ℂ, (1 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ) - (h : ℝ) / 2) ∂euclideanArea)
  refine ⟨max 1 D, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u ρ hu hρ
  have hi := (hf.2.2 j h hj u ρ hu hρ).1
  have hi' := integral_bound_of_rationalEnvelope h ρ C hρ _ hi.aestronglyMeasurable
    (fun x => by simpa [rationalEnvelope, mul_assoc] using hb u ρ x hu hρ)
  refine ⟨hi'.1, hi'.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right 1 D) (Real.rpow_nonneg hρ.le _)

lemma exists_integrable_amplitudeDerivative_dominator
    (β κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (hf : HasInducedAmplitudeEstimates β κ f) (j : ℕ) (hj : j ≤ 2)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℂ → ℝ, Integrable B euclideanArea ∧
      ∀ (u : ℂˣ) (ρ : ℝ) (x : ℂ), ‖(u : ℂ)‖ = 1 → ρ ∈ Set.Icc a b →
        ‖amplitudeDerivative β κ f u j 0 ρ x‖ ≤ B x := by
  obtain ⟨C, hC, hb⟩ := hf.2.1 j 0 hj
  let D := C * b ^ (4 / 3 : ℝ) / a ^ (4 / 3 : ℝ)
  refine ⟨fun x => D * rationalEnvelope 0 a x,
    (rationalEnvelope_integrable 0 a ha).const_mul D, ?_⟩
  intro u ρ x hu hρ
  have hp : 0 < ρ := ha.trans_le hρ.1
  have hpow : ρ ^ (4 / 3 : ℝ) ≤ b ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow hp.le hρ.2 (by norm_num)
  have hs : a ^ 2 + ‖x‖ ^ 2 ≤ ρ ^ 2 + ‖x‖ ^ 2 := by
    nlinarith [hρ.1]
  have hs' : (ρ ^ 2 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) ≤
      (a ^ 2 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hs (by norm_num)
  calc
    _ ≤ C * ρ ^ (4 / 3 : ℝ) * (ρ ^ 2 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) := by
      simpa using hb u ρ x hu hp
    _ ≤ C * b ^ (4 / 3 : ℝ) * (a ^ 2 + ‖x‖ ^ 2) ^ (-(4 / 3 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hs'
        (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg hC.le (Real.rpow_nonneg (ha.trans_le hab).le _))
    _ = D * rationalEnvelope 0 a x := by
      simp only [D, rationalEnvelope, Nat.cast_zero, zero_div, sub_zero]
      field_simp [(Real.rpow_pos_of_pos ha (4 / 3 : ℝ)).ne']

lemma exists_norm_integral_exp_mul_amplitudeDerivative_le
    (β κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (hf : HasInducedAmplitudeEstimates β κ f) (j h : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂˣ) (ρ : ℝ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
      ‖∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          amplitudeDerivative β κ f u j h ρ x ∂euclideanArea‖ ≤
        C * ρ ^ ((2 / 3 : ℝ) - (h : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_integrable_norm_amplitudeDerivative_le β κ f hf j h hj
  refine ⟨C, hC, ?_⟩
  intro u ρ hu hρ
  calc
    _ ≤ ∫ x : ℂ, ‖Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
        amplitudeDerivative β κ f u j h ρ x‖ ∂euclideanArea := norm_integral_le_integral_norm _
    _ = ∫ x : ℂ, ‖amplitudeDerivative β κ f u j h ρ x‖ ∂euclideanArea := by
      congr 1
      ext x
      simp [Complex.norm_exp, Complex.mul_re]
    _ ≤ _ := (hb u ρ hu hρ).2

end DedekindZetaZeroFree.ThetaArchInducedMajorant

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.AmplitudeOscillatoryIntegrals
section






noncomputable section

namespace DedekindZetaZeroFree.ThetaArchInducedMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxRotatedKernelEstimates
open MeasureTheory

private lemma amplitude_diff (β κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (_hf : HasInducedAmplitudeEstimates β κ f) (u : ℂˣ) (_hu : ‖(u : ℂ)‖ = 1)
    (j h : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    Differentiable ℝ (amplitudeDerivative β κ f u j h ρ) := by
  intro x
  exact ((amplitudeDerivative_contDiffAt β κ f u j h (ρ, x) hρ).differentiableAt
    (by simp)).comp x (by fun_prop)

private lemma amplitude_next (β κ : ℂˣ) (f : PrincipalSeries positiveParameter)
    (hf : HasInducedAmplitudeEstimates β κ f) (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1)
    (j h : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) :
    amplitudeDerivative β κ f u j (h + 1) ρ x =
      fderiv ℝ (amplitudeDerivative β κ f u j h ρ) x 1 := by
  have hh : HasDerivAt (fun t : ℝ => (⟨t, x.im⟩ : ℂ)) 1 x.re := by
    convert (Complex.ofRealCLM.hasDerivAt (x := x.re)).add_const
      ((x.im : ℂ) * Complex.I) using 1
    · funext t
      apply Complex.ext <;> simp
    · simp
  have hd := ((amplitude_diff β κ f hf u hu j h ρ hρ x).hasFDerivAt.comp_hasDerivAt
    x.re hh).deriv
  simpa [amplitudeDerivative, Function.iterate_succ_apply', horizontalRealDerivative,
    Function.comp_def] using hd

private lemma phase_hasDerivAt (c : ℝ) (x : ℂ) :
    HasDerivAt
      (fun t : ℝ => Complex.exp (-Complex.I * ((c * (x + (t : ℂ)).re : ℝ) : ℂ)))
      (-Complex.I * (c : ℂ) * Complex.exp (-Complex.I * ((c * x.re : ℝ) : ℂ))) 0 := by
  convert
    ((((hasDerivAt_id (0 : ℝ)).const_add x.re).const_mul c).ofReal_comp.const_mul
      (-Complex.I)).cexp using 1
  · simp
  · simp
    ring

private lemma phase_deriv (c : ℝ) (x : ℂ) :
    fderiv ℝ (fun z : ℂ => Complex.exp (-Complex.I * ((c * z.re : ℝ) : ℂ))) x 1 =
      -Complex.I * (c : ℂ) * Complex.exp (-Complex.I * ((c * x.re : ℝ) : ℂ)) := by
  have hd : Differentiable ℝ
      (fun z : ℂ => Complex.exp (-Complex.I * ((c * z.re : ℝ) : ℂ))) := by
    fun_prop
  have ht : HasDerivAt (fun t : ℝ => x + (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add x
  have hx : HasFDerivAt
      (fun z : ℂ => Complex.exp (-Complex.I * ((c * z.re : ℝ) : ℂ)))
      (fderiv ℝ (fun z : ℂ => Complex.exp (-Complex.I * ((c * z.re : ℝ) : ℂ))) x)
      (x + (0 : ℝ)) := by
    simpa using (hd x).hasFDerivAt
  have ht' := hx.comp_hasDerivAt 0 ht
  have hh : HasDerivAt
      ((fun z : ℂ => Complex.exp (-Complex.I * ((c * z.re : ℝ) : ℂ))) ∘
        (fun t : ℝ => x + (t : ℂ)))
      (-Complex.I * (c : ℂ) * Complex.exp (-Complex.I * ((c * x.re : ℝ) : ℂ))) 0 :=
    phase_hasDerivAt c x
  simpa using ht'.unique hh

private lemma weighted_amplitude_integrable (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (hf : HasInducedAmplitudeEstimates β κ f)
    (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) (j h : ℕ) (hj : j ≤ 2)
    (ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (fun x : ℂ =>
      Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
        amplitudeDerivative β κ f u j h ρ x) euclideanArea := by
  have hc : Continuous (fun x : ℂ =>
      Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ))) := by
    fun_prop
  exact ((hf.2.2 j h hj u ρ hu hρ).1).bdd_mul hc.aestronglyMeasurable
    (c := 1) (by filter_upwards with x; simp [Complex.norm_exp, Complex.mul_re])

private lemma induced_amplitude_integration_by_parts (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (hf : HasInducedAmplitudeEstimates β κ f)
    (j h : ℕ) (hj : j ≤ 2) (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ‖∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
        amplitudeDerivative β κ f u j h ρ x ∂euclideanArea‖ =
      characterScale β ^ h *
        ‖∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          amplitudeDerivative β κ f u j 0 ρ x ∂euclideanArea‖ := by
  have step (h : ℕ) :
      (∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          amplitudeDerivative β κ f u j (h + 1) ρ x ∂euclideanArea) =
        Complex.I * (characterScale β : ℂ) *
          (∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
            amplitudeDerivative β κ f u j h ρ x ∂euclideanArea) := by
    have hi := weighted_amplitude_integrable β κ f hf u hu j h hj ρ hρ
    have hi' := weighted_amplitude_integrable β κ f hf u hu j (h + 1) hj ρ hρ
    have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := euclideanArea)
      (f := fun x : ℂ => Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)))
      (g := amplitudeDerivative β κ f u j h ρ) (v := (1 : ℂ))
      (by simpa only [phase_deriv, mul_assoc] using
        hi.const_mul (-Complex.I * (characterScale β : ℂ)))
      (by simpa only [← amplitude_next β κ f hf u hu j h ρ hρ] using hi') hi
      (fun x _ => by fun_prop) (fun x _ => amplitude_diff β κ f hf u hu j h ρ hρ x)
    simp_rw [phase_deriv (characterScale β)] at hb
    simpa only [← amplitude_next β κ f hf u hu j h ρ hρ, mul_assoc,
      neg_mul, integral_neg, integral_const_mul, neg_neg] using hb
  induction h with
  | zero => simp
  | succ h ih =>
    rw [step, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (characterScale_pos β), ih]
    simp only [pow_succ]
    ring

lemma exists_norm_integral_exp_mul_amplitudeDerivative_zero_le (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (hf : HasInducedAmplitudeEstimates β κ f)
    (j h : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂˣ) (ρ : ℝ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
      ‖∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          amplitudeDerivative β κ f u j 0 ρ x ∂euclideanArea‖ ≤
        C * ρ ^ ((2 / 3 : ℝ) - (h : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_integral_exp_mul_amplitudeDerivative_le β κ f hf j h hj
  refine ⟨(characterScale β ^ h)⁻¹ * C,
    mul_pos (inv_pos.mpr (pow_pos (characterScale_pos β) h)) hC, ?_⟩
  intro u ρ hu hρ
  have hh := hb u ρ hu hρ
  rw [induced_amplitude_integration_by_parts β κ f hf j h hj u hu ρ hρ] at hh
  have hp : 0 < characterScale β ^ h := pow_pos (characterScale_pos β) h
  have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] using hh'

private lemma amplitude_radius_hasDerivAt (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (_hf : HasInducedAmplitudeEstimates β κ f)
    (u : ℂˣ) (_hu : ‖(u : ℂ)‖ = 1) (j : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) :
    HasDerivAt (fun r : ℝ => amplitudeDerivative β κ f u j 0 r x)
      ((ρ : ℂ)⁻¹ * amplitudeDerivative β κ f u (j + 1) 0 ρ x) ρ := by
  have hd : DifferentiableAt ℝ (fun r : ℝ => amplitudeDerivative β κ f u j 0 r x) ρ :=
    ((amplitudeDerivative_contDiffAt β κ f u j 0 (ρ, x) hρ).comp ρ
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  convert hd.hasDerivAt using 1
  change (ρ : ℂ)⁻¹ * ((radiusLogDerivative^[j + 1]) (rotatedAmplitude β κ f u)) ρ x = _
  rw [Function.iterate_succ_apply']
  change (ρ : ℂ)⁻¹ * ((ρ : ℂ) * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'), one_mul]
  rfl

lemma hasDerivAt_integral_exp_mul_amplitudeDerivative (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter) (hf : HasInducedAmplitudeEstimates β κ f)
    (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) (j : ℕ) (hj : j + 1 ≤ 2)
    (ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ => ∫ x : ℂ,
      Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
        amplitudeDerivative β κ f u j 0 r x ∂euclideanArea)
      ((ρ : ℂ)⁻¹ * ∫ x : ℂ,
        Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          amplitudeDerivative β κ f u (j + 1) 0 ρ x ∂euclideanArea) ρ := by
  obtain ⟨B, hB, hb⟩ := exists_integrable_amplitudeDerivative_dominator β κ f hf (j + 1) hj
    (ρ / 2) (2 * ρ) (by positivity) (by linarith)
  have hs : Set.Ioo (ρ / 2) (2 * ρ) ∈ nhds ρ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hm : ∀ᶠ r in nhds ρ, AEStronglyMeasurable (fun x : ℂ =>
      Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
        amplitudeDerivative β κ f u j 0 r x) euclideanArea := by
    filter_upwards [hs] with r hr
    exact (weighted_amplitude_integrable β κ f hf u hu j 0 (by omega) r
      (by linarith [hr.1])).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm
    (weighted_amplitude_integrable β κ f hf u hu j 0 (by omega) ρ hρ)
    ((weighted_amplitude_integrable β κ f hf u hu (j + 1) 0 hj ρ hρ).const_mul
      (ρ : ℂ)⁻¹).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => fun r hr => show
      ‖(r : ℂ)⁻¹ * (Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
        amplitudeDerivative β κ f u (j + 1) 0 r x)‖ ≤ (ρ / 2)⁻¹ * B x from by
      have hrp : 0 < r := by linarith [hr.1]
      have hb' := hb u r x hu ⟨hr.1.le, hr.2.le⟩
      have hn : 0 ≤ B x := le_trans (norm_nonneg _) hb'
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp]
      simpa [Complex.norm_exp, Complex.mul_re] using
        mul_le_mul ((inv_le_inv₀ hrp (by positivity)).mpr hr.1.le) hb'
          (norm_nonneg _) (by positivity)))
    (hB.const_mul (ρ / 2)⁻¹)
    (Filter.Eventually.of_forall (fun x => fun r hr => by
      convert (amplitude_radius_hasDerivAt β κ f hf u hu j r
        (by linarith [hr.1]) x).const_mul
        (Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ))) using 1; ring))
  simpa only [integral_const_mul] using hd.2

end DedekindZetaZeroFree.ThetaArchInducedMajorant

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.InducedAmplitudePowerBounds
section







noncomputable section

namespace DedekindZetaZeroFree.ThetaArchInducedMajorant

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPCplxRotatedRapidDecay KPCplxRotatedKernelEstimates MeasureTheory

private lemma flow_radialUnit (t ρ : ℝ) (u : ℂˣ) (hρ : 0 < ρ) :
    logarithmicRadialFlow t (radialUnit ρ u) = radialUnit (Real.exp (t / 2) * ρ) u := by
  apply Units.ext
  simp only [logarithmicRadialFlow, radialUnit, dite_eq_left hρ,
    dite_eq_left (mul_pos (Real.exp_pos _) hρ), Units.val_mk0, Complex.ofReal_mul]
  ring

private lemma induced_amplitude_logarithmic_transport (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter)
    (hf : HasInducedAmplitudeEstimates β κ f) (F : ℂˣ → ℂ)
    (hF : ∀ (u : ℂˣ) (ρ : ℝ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
      F (radialUnit ρ u) = ∫ x : ℂ,
        Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          rotatedAmplitude β κ f u ρ x ∂euclideanArea)
    (j : ℕ) (hj : j ≤ 2) (u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) (ρ : ℝ) (hρ : 0 < ρ) :
    ((logarithmicDerivative^[j]) F) (radialUnit ρ u) = ((2 : ℂ)⁻¹) ^ j *
      ∫ x : ℂ, Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
        amplitudeDerivative β κ f u j 0 ρ x ∂euclideanArea := by
  revert ρ
  induction j with
  | zero => intro ρ hρ; simpa [amplitudeDerivative] using hF u ρ hu hρ
  | succ j ih =>
    intro ρ hρ
    rw [Function.iterate_succ_apply', logarithmicDerivative]
    have hscale : HasDerivAt (fun t : ℝ => Real.exp (t / 2) * ρ) (ρ / 2) 0 := by
      convert (((Real.hasDerivAt_exp (0 / 2)).comp 0
        ((hasDerivAt_id (0 : ℝ)).div_const 2)).mul_const ρ) using 1 <;> simp; ring
    have hi := hasDerivAt_integral_exp_mul_amplitudeDerivative β κ f hf u hu j hj ρ hρ
    have hi' : HasDerivAt (fun r : ℝ => ∫ x : ℂ,
        Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          amplitudeDerivative β κ f u j 0 r x ∂euclideanArea)
        ((ρ : ℂ)⁻¹ * ∫ x : ℂ,
          Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
            amplitudeDerivative β κ f u (j + 1) 0 ρ x ∂euclideanArea)
        (Real.exp (0 / 2) * ρ) := by simpa using hi
    have hd := (hi'.scomp 0 hscale).const_mul (((2 : ℂ)⁻¹) ^ j)
    have he : (fun t : ℝ =>
        (logarithmicDerivative^[j]) F (logarithmicRadialFlow t (radialUnit ρ u))) =
        fun t : ℝ => ((2 : ℂ)⁻¹) ^ j * ∫ x : ℂ,
          Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
            amplitudeDerivative β κ f u j 0 (Real.exp (t / 2) * ρ) x ∂euclideanArea := by
      funext t
      rw [flow_radialUnit t ρ u hρ, ih (by omega) _ (mul_pos (Real.exp_pos _) hρ)]
    rw [he]
    convert hd.deriv using 1
    · rfl
    · simp only [Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_ofNat, pow_succ]
      field_simp [Complex.ofReal_ne_zero.mpr hρ.ne']

lemma exists_norm_iterate_logarithmicDerivative_le (β κ : ℂˣ)
    (f : PrincipalSeries positiveParameter)
    (hf : HasInducedAmplitudeEstimates β κ f) (F : ℂˣ → ℂ)
    (hF : ∀ (u : ℂˣ) (ρ : ℝ), ‖(u : ℂ)‖ = 1 → 0 < ρ →
      F (radialUnit ρ u) = ∫ x : ℂ,
        Complex.exp (-Complex.I * ((characterScale β * x.re : ℝ) : ℂ)) *
          rotatedAmplitude β κ f u ρ x ∂euclideanArea)
    (j h : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℂˣ,
      ‖((logarithmicDerivative^[j]) F) y‖ ≤ C * ‖(y : ℂ)‖ ^ ((2 / 3 : ℝ) - (h : ℝ)) := by
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_integral_exp_mul_amplitudeDerivative_zero_le β κ f hf j h hj
  refine ⟨‖((2 : ℂ)⁻¹) ^ j‖ * C, mul_nonneg (norm_nonneg _) hC.le, ?_⟩
  intro y
  obtain ⟨u, hu, hy⟩ := exists_norm_eq_one_radialUnit_eq y
  have hρ : 0 < ‖(y : ℂ)‖ := norm_pos_iff.mpr y.ne_zero
  have he := induced_amplitude_logarithmic_transport β κ f hf F hF j hj u hu ‖(y : ℂ)‖ hρ
  rw [hy] at he
  rw [he, norm_mul]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hb u ‖(y : ℂ)‖ hu hρ) (norm_nonneg (((2 : ℂ)⁻¹) ^ j))

end DedekindZetaZeroFree.ThetaArchInducedMajorant

end

end
