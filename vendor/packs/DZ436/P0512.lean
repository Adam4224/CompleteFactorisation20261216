-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0505
public import DZ436.P0507
public import DZ436.P0534
public import DZ436.P0518
public import DZ436.P0395

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.CasimirParameterJets
section










noncomputable section
open scoped Classical NumberField BigOperators
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberCasimirJets

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev V : Set ℂ := KPContActualChamberNormalSeries.V
abbrev d : ℕ := Module.finrank ℚ F / 2
abbrev level := KPContActualChamberNormalSeries.atlasLevel F ζ hζ C R P H U
abbrev M := HyperbolicChart.Space (d F)

def lambda (s : ℂ) : ℂ := KPContinuation.spectralCoordinate (d F : ℤ) s

def lambdaJet (j : ℕ) (s : ℂ) : ℂ := iteratedDerivWithin j (lambda F) V s

theorem dimension_pos (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : 0 < d F := by
  have h := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
  show 0 < Module.finrank ℚ F / 2
  rw [← h.2.1]
  exact h.2.2

theorem spectral_jets (s : ℂ) (hs : s ∈ V) :
    lambda F s = (d F : ℂ) * (1 - (1 / 3 + 2 * s) ^ 2) ∧
    lambdaJet F 0 s = lambda F s ∧
    lambdaJet F 1 s = -4 * (d F : ℂ) * (1 / 3 + 2 * s) ∧
    lambdaJet F 2 s = -8 * (d F : ℂ) ∧
    (∀ j : ℕ, 2 < j → lambdaJet F j s = 0) := by
  have hU : UniqueDiffOn ℂ V := KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
  have key : ∀ j : ℕ, iteratedDerivWithin j (lambda F) V s = iteratedDeriv j (lambda F) s := by
    intro j
    refine iteratedDerivWithin_eq_iteratedDeriv hU ?_ hs
    show ContDiffAt ℂ (j : ℕ∞) (KPContinuation.spectralCoordinate (d F : ℤ)) s
    unfold KPContinuation.spectralCoordinate
    fun_prop
  have hderiv1 : deriv (lambda F) = fun z => -4 * (d F : ℂ) * (1 / 3 + 2 * z) := by
    funext z
    change deriv (KPContinuation.spectralCoordinate (d F : ℤ)) z =
      -4 * (d F : ℂ) * (1 / 3 + 2 * z)
    rw [(KPContinuation.spectralCoordinate_hasDerivAt (d F : ℤ) z).deriv]
    simp only [Int.cast_natCast]
  have hderiv2 : deriv (fun z : ℂ => -4 * (d F : ℂ) * (1 / 3 + 2 * z)) =
      fun _ => -8 * (d F : ℂ) := by
    funext z
    have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) / 3 + 2 * z) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_add ((1 : ℂ) / 3)
    have h2 : HasDerivAt (fun z : ℂ => -4 * (d F : ℂ) * (1 / 3 + 2 * z))
        (-8 * (d F : ℂ)) z := by
      have hh := h1.const_mul (-4 * (d F : ℂ))
      rw [show (-4 * (d F : ℂ)) * 2 = -8 * (d F : ℂ) by ring_nf] at hh
      exact hh
    exact h2.deriv
  have h1 : iteratedDeriv 1 (lambda F) = fun z => -4 * (d F : ℂ) * (1 / 3 + 2 * z) := by
    rw [iteratedDeriv_one]; exact hderiv1
  have h2 : iteratedDeriv 2 (lambda F) = fun _ => -8 * (d F : ℂ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, h1]; exact hderiv2
  have h3 : iteratedDeriv 3 (lambda F) = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]
    funext z; simp
  have hk : ∀ j : ℕ, 3 ≤ j → iteratedDeriv j (lambda F) = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact h3
    | succ n hn ih =>
        rw [iteratedDeriv_succ, ih]
        funext z; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show KPContinuation.spectralCoordinate (d F : ℤ) s =
      (d F : ℂ) * (1 - (1 / 3 + 2 * s) ^ 2)
    unfold KPContinuation.spectralCoordinate
    simp only [Int.cast_natCast]
  · show iteratedDerivWithin 0 (lambda F) V s = lambda F s
    simp only [key 0, iteratedDeriv_zero]
  · show iteratedDerivWithin 1 (lambda F) V s = -4 * (d F : ℂ) * (1 / 3 + 2 * s)
    simp only [key 1, h1]
  · show iteratedDerivWithin 2 (lambda F) V s = -8 * (d F : ℂ)
    simp only [key 2, h2]
  · intro j hj
    show iteratedDerivWithin j (lambda F) V s = 0
    rw [key j, hk j (by omega)]
    rfl

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S)

def jet (k : ℕ) (s : ℂ) (g : KPContActualChamberNormalSeries.G F ζ hζ) : ℂ :=
  iteratedDerivWithin k (fun z => KPContActualChamberNormalSeries.E F ζ hζ U ι f z g) V s

theorem jet_genuine (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) :
    (fun x => jet F ζ hζ U ι f k s
      (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x)) ∈
        KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ
          (level F ζ hζ C R P H U) := by
  obtain ⟨e, he, -, -⟩ :=
    KPContActualChamberNormalSeries.descent_series F ζ hζ C R P H U ι f hι hf
  have hval : ∀ w ∈ V, ∀ x,
      (e w).val x = KPContActualChamberNormalSeries.E F ζ hζ U ι f w
        (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x) := by
    intro w hw x
    rw [← he w hw (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x),
      KPContActualChamberNormalSeries.coveredRepresentative_projection]
  intro ε v
  have hB : iteratedDerivWithin k
        (fun w => KPContActualChamberNormalSeries.E F ζ hζ U ι f w
          (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
            (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε v))) V s =
      iteratedDerivWithin k
        (fun w => (e w).val
          (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε v)) V s :=
    ((iteratedDerivWithin_congr (fun w hw => hval w hw
      (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε v))) hs).symm
  have hgen : iteratedDerivWithin k
        (fun w => (e w).val
          (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε v)) V s =
      iteratedDerivWithin k
        (fun w => (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * (e w).val v) V s :=
    (iteratedDerivWithin_congr (fun w _ => (e w).property ε v)) hs
  have hcm : iteratedDerivWithin k
        (fun w => (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * (e w).val v) V s =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        iteratedDerivWithin k (fun w => (e w).val v) V s :=
    iteratedDerivWithin_const_mul_field _ _
  have hA : iteratedDerivWithin k (fun w => (e w).val v) V s =
      iteratedDerivWithin k
        (fun w => KPContActualChamberNormalSeries.E F ζ hζ U ι f w
          (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U v)) V s :=
    (iteratedDerivWithin_congr (fun w hw => hval w hw v)) hs
  show jet F ζ hζ U ι f k s
      (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
        (KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε v)) =
    (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
      jet F ζ hζ U ι f k s
        (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U v)
  unfold jet
  rw [hB, hgen, hcm, hA]

def coveredJet (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (k : ℕ) (s : ℂ) :
    KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ (level F ζ hζ C R P H U) :=
  if hs : s ∈ V then
    ⟨_, jet_genuine F ζ hζ C R P H U ι f hι hf k s hs⟩
  else 0

def lineJet (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (k : ℕ) (s : ℂ) :=
  KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H
    (coveredJet F ζ hζ C R P H U ι f hι hf k s)

theorem coveredJet_projection (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (g : KPContActualChamberNormalSeries.G F ζ hζ) :
    (coveredJet F ζ hζ C R P H U ι f hι hf k s).val
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U)
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
          jet F ζ hζ U ι f k s g := by
  obtain ⟨e, he, -, -⟩ :=
    KPContActualChamberNormalSeries.descent_series F ζ hζ C R P H U ι f hι hf
  have hval : ∀ w ∈ V, ∀ x,
      (e w).val x = KPContActualChamberNormalSeries.E F ζ hζ U ι f w
        (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x) := by
    intro w hw x
    rw [← he w hw (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x),
      KPContActualChamberNormalSeries.coveredRepresentative_projection]
  have hEq : iteratedDerivWithin k
        (fun w => KPContActualChamberNormalSeries.E F ζ hζ U ι f w
          (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
            (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U)
              (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)))) V s =
      iteratedDerivWithin k
        (fun w => KPContActualChamberNormalSeries.E F ζ hζ U ι f w g) V s :=
    (iteratedDerivWithin_congr (fun w hw =>
      (hval w hw (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
        (level F ζ hζ C R P H U) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))).symm.trans
        (he w hw g))) hs
  simp only [coveredJet, dif_pos hs]
  show jet F ζ hζ U ι f k s
      (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U)
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))) = jet F ζ hζ U ι f k s g
  unfold jet
  rw [hEq]

namespace FrameCalculus
open RightFrame.PullbackWords
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype B]
private theorem cauchy_identify (O : Set ℂ) (hO : IsOpen O)
    (h : ℂ → E → ℂ) (s : ℂ) (hs : s ∈ O)
    (r : ℝ) (hr : 0 < r) (hdisk : Metric.closedBall s r ⊆ O)
    (x : E) (hx : DifferentiableOn ℂ (fun z => h z x) O) (k : ℕ) :
    iteratedDerivWithin k (fun z => h z x) O s =
      (k.factorial : ℂ) * RightFrame.CauchyCoefficient.cauchyCoefficient h s r k x := by
  rw [iteratedDerivWithin_of_isOpen hO hs]
  have hi := (hx.mono hdisk).circleIntegral_one_div_sub_center_pow_smul hr k
  have hkernel : (fun z => (z-s) ^ (-((k : ℤ)+1)) * h z x) =
      (fun z => (1 / (z-s) ^ (k+1)) • h z x) := by
    funext z
    rw [show -((k : ℤ)+1) = -((k+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    simp only [one_div, smul_eq_mul]
  unfold RightFrame.CauchyCoefficient.cauchyCoefficient
  rw [hkernel, hi, smul_eq_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp

private theorem parameter_jet_smooth
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (O : Set ℂ) (hO : IsOpen O) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (O ×ˢ K))
    (hhol : ∀ w x, x ∈ U →
      DifferentiableOn ℂ (fun z => directionalWord fields w (h z) x) O)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => iteratedDerivWithin k (fun z => h z x) O s) U := by
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO s hs
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hdisk : Metric.closedBall s r ⊆ O := fun z hz =>
    hεO (lt_of_le_of_lt hz (by change ε / 2 < ε; linarith))
  have hc := RightFrame.CauchyCoefficient.coefficient_smooth U hU fields hf hframe
    O hO h s r hr hdisk hsp
    (fun w K hK hKU => (hj w K hK hKU).mono (Set.prod_mono hdisk (Set.Subset.refl K)))
    (fun x hx => hhol [] x hx) k
  exact (contDiffOn_const.mul hc).congr
    (fun x hx => cauchy_identify O hO h s hs r hr hdisk x (hhol [] x hx) k)

omit [FiniteDimensional ℝ E] [Fintype B] in
private theorem word_smooth (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (w : List B) :
    ContDiffOn ℝ (⊤ : ℕ∞) (directionalWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)
omit [FiniteDimensional ℝ E] [Fintype B] in
private theorem word_const_mul (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (c : ℂ) (w : List B) :
    ∀ x ∈ U, directionalWord fields w (fun y => c * u y) x =
      c * directionalWord fields w u x := by
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    change (fderiv ℝ (directionalWord fields w (fun y => c * u y)) x) (fields b x) = _
    have he : directionalWord fields w (fun y => c * u y) =ᶠ[𝓝 x]
        fun y => c * directionalWord fields w u y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih y hy)
    rw [he.fderiv_eq]
    have hd := ((word_smooth U hU fields hf u hu w) x hx).contDiffAt (hU.mem_nhds hx)
    have he' : (fun y => c * directionalWord fields w u y) =
        fun y => c • directionalWord fields w u y := rfl
    rw [he', fderiv_fun_const_smul (hd.differentiableAt (by simp))]
    rfl
private theorem parameter_word_commute
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (O : Set ℂ) (hO : IsOpen O) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (O ×ˢ K))
    (hhol : ∀ w x, x ∈ U →
      DifferentiableOn ℂ (fun z => directionalWord fields w (h z) x) O)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) (w : List B) (x : E) (hx : x ∈ U) :
    directionalWord fields w (fun y => iteratedDerivWithin k (fun z => h z y) O s) x =
      iteratedDerivWithin k (fun z => directionalWord fields w (h z) x) O s := by
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO s hs
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hdisk : Metric.closedBall s r ⊆ O := fun z hz =>
    hεO (lt_of_le_of_lt hz (by change ε / 2 < ε; linarith))
  have hj' := fun w K hK hKU => (hj w K hK hKU).mono (Set.prod_mono hdisk (Set.Subset.refl K))
  have hc := RightFrame.CauchyCoefficient.coefficient_smooth U hU fields hf hframe
    O hO h s r hr hdisk hsp hj' (fun x hx => hhol [] x hx) k
  have he : (fun y => iteratedDerivWithin k (fun z => h z y) O s) =ᶠ[𝓝 x]
      fun y => (k.factorial : ℂ) * RightFrame.CauchyCoefficient.cauchyCoefficient h s r k y :=
    Filter.eventually_of_mem (hU.mem_nhds hx)
      (fun y hy => cauchy_identify O hO h s hs r hr hdisk y (hhol [] y hy) k)
  have word_local {u v : E → ℂ} (heq : u =ᶠ[𝓝 x] v) :
      directionalWord fields w u x = directionalWord fields w v x := by
    have heq' : ∀ w, directionalWord fields w u =ᶠ[𝓝 x] directionalWord fields w v := by
      intro w
      induction w with
      | nil => exact heq
      | cons b w ih =>
        have hd := ih.fderiv (𝕜 := ℝ)
        filter_upwards [hd] with y hy
        change fderiv ℝ (directionalWord fields w u) y (fields b y) =
          fderiv ℝ (directionalWord fields w v) y (fields b y)
        rw [hy]
    exact (heq' w).self_of_nhds
  rw [word_local he, word_const_mul U hU fields hf _ hc _ w x hx,
    RightFrame.CauchyCoefficient.word_commute U hU fields hf hframe O hO h s r hr hdisk
      hsp hj' (fun y hy => hhol [] y hy) k w x hx]
  exact (cauchy_identify O hO (fun z => directionalWord fields w (h z)) s hs r hr hdisk
    x (hhol w x hx) k).symm

  private theorem pullback_parameter_word_commute
      {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      (U : Set E) (hU : IsOpen U) (fields : B → E → E)
      (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
      (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
      (O : Set ℂ) (hO : IsOpen O) (h : ℂ → E → ℂ)
      (hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
      (hj : ∀ w K, IsCompact K → K ⊆ U →
        ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (O ×ˢ K))
      (hhol : ∀ w x, x ∈ U → DifferentiableOn ℂ (fun z => directionalWord fields w (h z) x) O)
      (W : Set P) (hW : IsOpen W) (ψ : P → E)
      (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ W) (hψU : Set.MapsTo ψ W U)
      (k : ℕ) (s : ℂ) (hs : s ∈ O) (w : List P) (x : P) (hx : x ∈ W) :
      constantDirectionWord w (fun y => iteratedDerivWithin k (fun z => h z (ψ y)) O s) x =
        iteratedDerivWithin k (fun z => constantDirectionWord w (h z ∘ ψ) x) O s := by
    obtain ⟨N,c,r,hc,hr,he⟩ := transport U W hU hW fields hf hframe ψ hψ hψU w
    have hjet := parameter_jet_smooth U hU fields hf hframe O hO h hsp hj hhol k s hs
    change constantDirectionWord w ((fun y => iteratedDerivWithin k (fun z => h z y) O s) ∘ ψ) x = _
    rw [he _ hjet x hx]
    have hz : Set.EqOn (fun z => constantDirectionWord w (h z ∘ ψ) x)
        (fun z => ∑ i : Fin N, c i x • directionalWord fields (r i) (h z) (ψ x)) O :=
      fun z hz => he _ (hsp z hz) x hx
    rw [iteratedDerivWithin_congr hz hs]
    have hd (i : Fin N) : ContDiffWithinAt ℂ (k : ℕ∞)
        (fun z => c i x • directionalWord fields (r i) (h z) (ψ x)) O s :=
      ((hhol (r i) (ψ x) (hψU hx)).const_smul (c i x)).contDiffOn hO |>.contDiffWithinAt hs
    rw [show iteratedDerivWithin k
        (fun z => ∑ i : Fin N, c i x • directionalWord fields (r i) (h z) (ψ x)) O s =
        ∑ i : Fin N, iteratedDerivWithin k
          (fun z => c i x • directionalWord fields (r i) (h z) (ψ x)) O s by
      simpa only [Finset.sum_fn] using iteratedDerivWithin_sum (I := Finset.univ) hs hO.uniqueDiffOn (fun i _ => hd i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [parameter_word_commute U hU fields hf hframe O hO h hsp hj hhol k s hs (r i) (ψ x) (hψU hx)]
    exact (iteratedDerivWithin_const_smul hs hO.uniqueDiffOn _
      (((hhol (r i) (ψ x) (hψU hx)).contDiffOn hO).contDiffWithinAt hs)).symm

  private theorem pullback_word_holomorphic
      {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      (U : Set E) (hU : IsOpen U) (fields : B → E → E)
      (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
      (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
      (O : Set ℂ) (hO : IsOpen O) (h : ℂ → E → ℂ)
      (hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
      (hhol : ∀ w x, x ∈ U → DifferentiableOn ℂ (fun z => directionalWord fields w (h z) x) O)
      (W : Set P) (hW : IsOpen W) (ψ : P → E)
      (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ W) (hψU : Set.MapsTo ψ W U)
      (w : List P) (x : P) (hx : x ∈ W) :
      DifferentiableOn ℂ (fun z => constantDirectionWord w (h z ∘ ψ) x) O := by
    obtain ⟨N,c,r,hc,hr,he⟩ := transport U W hU hW fields hf hframe ψ hψ hψU w
    have hd : DifferentiableOn ℂ (fun z => ∑ i : Fin N, c i x • directionalWord fields (r i) (h z) (ψ x)) O := by
      simpa only [Finset.sum_fn, Pi.smul_apply] using
        (DifferentiableOn.sum (u := Finset.univ) (fun i _ => (hhol (r i) (ψ x) (hψU hx)).const_smul (c i x)))
    exact hd.congr (fun z hz => he _ (hsp z hz) x hx)

end FrameCalculus

private theorem compact_right_pullback (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {X : Type*} [TopologicalSpace X] (O : Set X)
    (ℓ : X → KPContActualChamberNormalSeries.G F ζ hζ) (hℓ : ContinuousOn ℓ O)
    (K : Set X) (hK : IsCompact K) (hKO : K ⊆ O)
    (w : KPContActualChamberNormalSeries.Word F) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j V ∧ ∀ z ∈ V, ∀ x : K,
      j z x = KPContActualChamberNormalSeries.rightWord F ζ hζ w
        (KPContActualChamberNormalSeries.E F ζ hζ U ι f z) (ℓ x.val) := by
  let A := ℓ '' K
  have hA : IsCompact A := hK.image_of_continuousOn (hℓ.mono hKO)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let c : C(K,A) := ⟨fun x => ⟨ℓ x.val, ⟨x.val,x.property,rfl⟩⟩,
    (continuousOn_iff_continuous_restrict.mp (hℓ.mono hKO)).subtype_mk _⟩
  let g := KPContActualChamberNormalSeries.compactMixedJet F ζ hζ U ι f hι hf 0 w A
  refine ⟨fun z => (g z).comp c,
    (ContinuousMap.compCLM ℂ ℂ c).differentiable.comp_differentiableOn
      (KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf 0 w A hA), ?_⟩
  intro z hz x
  simp [g, c, KPContActualChamberNormalSeries.compactMixedJet, hz,
    KPContActualChamberNormalSeries.mixedJet]
  rfl

open scoped Manifold in
private theorem actualTerm_smooth (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (r : KPContActualChamberNormalSeries.Q F) (s : ℂ) (hs : s ∈ V) :
    KPMsGreenFlux.Smooth F ζ hζ (KPContActualChamberNormalSeries.term F ζ hζ U ι f r s) := by
  refine ⟨?_, ?_⟩
  · simpa only [KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord,
      List.foldr_nil, iteratedDerivWithin_zero] using
      (KPContinuation.ChamberNormalTerm.actual_term_mixed_flow F ζ hζ U ι f hι hf r 0 [] s hs).1
  intro g
  obtain ⟨C, hC⟩ := KPSmoothActualFlowData.actual_archimedean_lie_data F
  letI := C
  obtain ⟨L, D, hD, hbasis, _⟩ := hC
  letI := L
  let q := fun (w : KPContActualChamberNormalSeries.Word F) (a : KPSmoothActualFlowData.GInfinity F) =>
    KPContActualChamberNormalSeries.mixedJet F ζ hζ (KPContActualChamberNormalSeries.term F ζ hζ U ι f r) 0 w s
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)
  have hflow (b : KPSmoothActualFlowData.B F) (t : ℝ) :
      D.exponential (t • D.basis b) = KPSmoothActualFlowData.flow F b t := by
    rw [hD]
    congr 1
    funext c
    simp only [Pi.smul_apply, hbasis, smul_eq_mul]
    split_ifs <;> simp
  have hder (w : KPContActualChamberNormalSeries.Word F) (b : KPSmoothActualFlowData.B F) (a : KPSmoothActualFlowData.GInfinity F) :
      HasDerivAt (fun t : ℝ => q w (a * D.exponential (t • D.basis b))) (q (b :: w) a) 0 := by
    have hh := (KPContinuation.ChamberNormalTerm.actual_term_mixed_flow F ζ hζ U ι f hι hf r 0 w s hs).2 b
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)
    have heq (t : ℝ) : q w (a * D.exponential (t • D.basis b)) =
        KPContActualChamberNormalSeries.mixedJet F ζ hζ (KPContActualChamberNormalSeries.term F ζ hζ U ι f r) 0 w s
          ((g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) *
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)) := by
      dsimp [q]
      rw [hflow, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1, ← mul_assoc]
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have hq (n : ℕ) : ∀ w, ContMDiff 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) 𝓘(ℝ, ℂ) n (q w) := by
    induction n with
    | zero =>
      intro w
      apply contMDiff_zero_iff.mpr
      exact ((KPContinuation.ChamberNormalTerm.actual_term_mixed_flow F ζ hζ U ι f hι hf r 0 w s hs).1).comp
        (show Continuous (fun a : KPSmoothActualFlowData.GInfinity F =>
          g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) from
          continuous_const.mul (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1)
    | succ n ih =>
      intro w
      exact SmoothWordOrbit.DomainToSmooth.contMDiff_succ_of_translated_basis_derivatives
        D.basis D.exponential D.exponential_zero D.exponential_add_ray D.exponential_smooth
        D.exponentialChart D.zero_mem_source D.chart_eq_exponential n (q w) (fun b => q (b::w))
        (((KPContinuation.ChamberNormalTerm.actual_term_mixed_flow F ζ hζ U ι f hι hf r 0 w s hs).1).comp
          (continuous_const.mul (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1))
        (fun b => ih (b::w)) (hder w)
  have htop : ContMDiff 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (q []) :=
    contMDiff_infty.mpr (fun n => hq n [])
  have he : ContMDiff 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)
      𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) (⊤ : ℕ∞) (KPSmoothActualFlowData.exponential F) :=
    hD ▸ D.exponential_smooth
  exact (htop.comp he).contDiff

private theorem group_chart_analytic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (O : Set (KPSmoothActualFlowData.B F → ℝ))
    (ℓ : (KPSmoothActualFlowData.B F → ℝ) → KPContActualChamberNormalSeries.G F ζ hζ)
    (fields : KPSmoothActualFlowData.B F → (KPSmoothActualFlowData.B F → ℝ) → (KPSmoothActualFlowData.B F → ℝ))
    (hℓ : ContinuousOn ℓ O)
    (hpull : ∀ u, KPMsGreenFlux.Smooth F ζ hζ u →
      ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ ℓ) O ∧ ∀ w x, x ∈ O →
        KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ x) =
          RightFrame.PullbackWords.directionalWord fields w (u ∘ ℓ) x) :
    let h := fun z x => KPContActualChamberNormalSeries.E F ζ hζ U ι f z (ℓ x)
    (∀ z ∈ V, ContDiffOn ℝ (⊤ : ℕ∞) (h z) O) ∧
    (∀ w K, IsCompact K → K ⊆ O → ContinuousOn
      (fun p => RightFrame.PullbackWords.directionalWord fields w (h p.1) p.2) (V ×ˢ K)) ∧
    (∀ w x, x ∈ O → DifferentiableOn ℂ
      (fun z => RightFrame.PullbackWords.directionalWord fields w (h z) x) V) := by
  let h := fun z x => KPContActualChamberNormalSeries.E F ζ hζ U ι f z (ℓ x)
  have hsp : ∀ z ∈ V, ContDiffOn ℝ (⊤ : ℕ∞) (h z) O := fun z hz =>
    (hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf z hz)).1
  have hj : ∀ w K, IsCompact K → K ⊆ O →
      ContinuousOn (fun p => RightFrame.PullbackWords.directionalWord fields w (h p.1) p.2) (V ×ˢ K) := by
    intro w K hK hKO
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨j,hj,heq⟩ := compact_right_pullback F ζ hζ U ι f hι hf O ℓ hℓ K hK hKO w
    have hcont : ContinuousOn (fun p : ℂ × K => j p.1 p.2) (V ×ˢ Set.univ) :=
      continuous_eval.comp_continuousOn ((hj.continuousOn.comp continuous_fst.continuousOn
        (fun p (hp : p ∈ V ×ˢ (Set.univ : Set K)) => hp.1)).prodMk continuous_snd.continuousOn)
    apply continuousOn_iff_continuous_restrict.mpr
    let a : (V ×ˢ K) → ℂ × K := fun p => (p.val.1, ⟨p.val.2,p.property.2⟩)
    have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine (hcont.comp_continuous ha (fun p => ⟨p.property.1, Set.mem_univ _⟩)).congr ?_
    intro p
    dsimp only [Function.comp_def, a, Set.domRestrict]
    rw [heq p.val.1 p.property.1 ⟨p.val.2,p.property.2⟩]
    exact (hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf
      p.val.1 p.property.1)).2 w p.val.2 (hKO p.property.2)
  have hhol : ∀ w x, x ∈ O → DifferentiableOn ℂ
      (fun z => RightFrame.PullbackWords.directionalWord fields w (h z) x) V := by
    intro w x hx
    let K := ({x} : Set (KPSmoothActualFlowData.B F → ℝ))
    letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
    obtain ⟨j,hj,heq⟩ := compact_right_pullback F ζ hζ U ι f hι hf O ℓ hℓ K
      isCompact_singleton (Set.singleton_subset_iff.mpr hx) w
    refine ((ContinuousMap.evalCLM ℂ (⟨x,Set.mem_singleton x⟩ : K)).differentiable.comp_differentiableOn hj).congr ?_
    intro z hz
    change RightFrame.PullbackWords.directionalWord fields w (h z) x = j z ⟨x,Set.mem_singleton x⟩
    rw [heq z hz]
    exact ((hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf z hz)).2 w x hx).symm
  exact ⟨hsp,hj,hhol⟩

private theorem iwasawa_jet_smooth_from_geometry (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)
    (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (z₀ : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F)
    (O : Set (KPSmoothActualFlowData.B F → ℝ))
    (W : Set (KPContSectorCoveredQuotientVocabulary.SymmetricSpace F))
    (ℓ : (KPSmoothActualFlowData.B F → ℝ) → KPContActualChamberNormalSeries.G F ζ hζ)
    (ψ : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F → (KPSmoothActualFlowData.B F → ℝ))
    (fields : KPSmoothActualFlowData.B F → (KPSmoothActualFlowData.B F → ℝ) → (KPSmoothActualFlowData.B F → ℝ))
    (hO : IsOpen O) (hW : IsOpen W) (hz₀ : z₀ ∈ W)
    (hℓ : ContinuousOn ℓ O) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ W) (hψO : Set.MapsTo ψ W O)
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O)
    (hframe : ∀ x ∈ O, ∃ e : Module.Basis (KPSmoothActualFlowData.B F) ℝ
      (KPSmoothActualFlowData.B F → ℝ), ∀ b, e b = fields b x)
    (hrec : ∀ z ∈ W, ℓ (ψ z) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val)
    (hpull : ∀ u, KPMsGreenFlux.Smooth F ζ hζ u →
      ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ ℓ) O ∧ ∀ w x, x ∈ O →
        KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ x) =
          RightFrame.PullbackWords.directionalWord fields w (u ∘ ℓ) x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => jet F ζ hζ U ι f k s
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val)) z₀ := by
  let h := fun z x => KPContActualChamberNormalSeries.E F ζ hζ U ι f z (ℓ x)
  have hsp : ∀ z ∈ V, ContDiffOn ℝ (⊤ : ℕ∞) (h z) O := fun z hz =>
    (hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf z hz)).1
  have hj : ∀ w K, IsCompact K → K ⊆ O →
      ContinuousOn (fun p => RightFrame.PullbackWords.directionalWord fields w (h p.1) p.2) (V ×ˢ K) := by
    intro w K hK hKO
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨j,hj,heq⟩ := compact_right_pullback F ζ hζ U ι f hι hf O ℓ hℓ K hK hKO w
    have hcont : ContinuousOn (fun p : ℂ × K => j p.1 p.2) (V ×ˢ Set.univ) :=
      continuous_eval.comp_continuousOn ((hj.continuousOn.comp continuous_fst.continuousOn
        (fun p (hp : p ∈ V ×ˢ (Set.univ : Set K)) => hp.1)).prodMk continuous_snd.continuousOn)
    apply continuousOn_iff_continuous_restrict.mpr
    let a : (V ×ˢ K) → ℂ × K := fun p => (p.val.1, ⟨p.val.2,p.property.2⟩)
    have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine (hcont.comp_continuous ha (fun p => ⟨p.property.1, Set.mem_univ _⟩)).congr ?_
    intro p
    dsimp only [Function.comp_def, a, Set.domRestrict]
    rw [heq p.val.1 p.property.1 ⟨p.val.2,p.property.2⟩]
    exact (hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf
      p.val.1 p.property.1)).2 w p.val.2 (hKO p.property.2)
  have hhol : ∀ w x, x ∈ O → DifferentiableOn ℂ
      (fun z => RightFrame.PullbackWords.directionalWord fields w (h z) x) V := by
    intro w x hx
    let K := ({x} : Set (KPSmoothActualFlowData.B F → ℝ))
    letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
    obtain ⟨j,hj,heq⟩ := compact_right_pullback F ζ hζ U ι f hι hf O ℓ hℓ K
      isCompact_singleton (Set.singleton_subset_iff.mpr hx) w
    refine ((ContinuousMap.evalCLM ℂ (⟨x,Set.mem_singleton x⟩ : K)).differentiable.comp_differentiableOn hj).congr ?_
    intro z hz
    change RightFrame.PullbackWords.directionalWord fields w (h z) x = j z ⟨x,Set.mem_singleton x⟩
    rw [heq z hz]
    exact ((hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf z hz)).2 w x hx).symm
  have hjet := FrameCalculus.parameter_jet_smooth O hO fields hfields hframe V
    KPChamberL2Defect.chamber_isOpen h hsp hj hhol k s hs
  have hcomp := hjet.comp hψ hψO
  apply (hcomp.contDiffAt (hW.mem_nhds hz₀)).congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hz₀] with z hz
  simp only [Function.comp_def, h, jet]
  rw [hrec z hz]

private theorem line_jet_smooth_from_iwasawa (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (hsmooth : ∀ c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ,
      ContDiff ℝ (⊤ : ℕ∞) (fun z => jet F ζ hζ U ι f k s
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val))) :
    KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ (level F ζ hζ C R P H U)
      R P H (lineJet F ζ hζ C R P H U ι f hι hf k s) := by
  intro i
  have he : (fun z => (lineJet F ζ hζ C R P H U ι f hι hf k s i).val z) =
      fun z => jet F ζ hζ U ι f k s
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) *
            ((H.atlas (level F ζ hζ C R P H U)).representative i).val) := by
    funext z
    rw [← coveredJet_projection F ζ hζ C R P H U ι f hι hf k s hs]
    rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
      KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
    exact KPContSectorScalarLineAlgebra.S_apply F ζ hζ (level F ζ hζ C R P H U) R P H _ i z
  change ContDiff ℝ (⊤ : ℕ∞) (fun z => (lineJet F ζ hζ C R P H U ι f hι hf k s i).val z)
  rw [he]
  exact hsmooth _

theorem lineJet_smooth (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) :
    KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ (level F ζ hζ C R P H U)
      R P H (lineJet F ζ hζ C R P H U ι f hι hf k s) := by
  apply line_jet_smooth_from_iwasawa F ζ hζ C R P H U ι f hι hf k s hs
  intro c
  apply contDiff_iff_contDiffAt.mpr
  intro z₀
  obtain ⟨O, W, ℓ, ψ, fields, hO, hW, hz₀, hℓ, hψ, hψO, hfields, hframe, hrec, hpull⟩ :=
    KPContinuation.ChamberJetGeometry.local_iwasawa_frame F ζ hζ c z₀
  exact iwasawa_jet_smooth_from_geometry F ζ hζ U ι f hι hf c k s hs z₀
    O W ℓ ψ fields hO hW hz₀ hℓ hψ hψO hfields hframe hrec hpull

abbrev Frame (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount) :=
  KPContCotangentActualOverlap.LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := level F ζ hζ C R P H U) (R := R) (P := P) (H := H) i

def frameJet (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (k : ℕ) (s : ℂ)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) : ℂ :=
  a.coefficient (lineJet F ζ hζ C R P H U ι f hι hf k s) x

namespace FlatCalculation

open KPContFlatCuspCasimirSpecialization
 def meanCLM (d : ℕ) : KPArch.Space d →L[ℝ] ℝ :=
  (d : ℝ)⁻¹ • ∑ k : Fin d, (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.proj k)
private theorem meanCLM_apply (d : ℕ) (z : KPArch.Space d) :
    meanCLM d z = KPCuspLogShape.meanHeight d z := by
  simp [meanCLM, KPCuspLogShape.meanHeight, div_eq_inv_mul]
private theorem meanCLM_dir (d : ℕ) (i : Fin d) (j : Fin 3) :
    meanCLM d (coordinateDirection d i j) = if j = 2 then (d : ℝ)⁻¹ else 0 := by
  simp only [meanCLM, ContinuousLinearMap.smul_apply, sum_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_eq_single i]
  · simp [coordinateDirection, Pi.single_eq_same]
    fin_cases j <;> norm_num
  · intro k _ hk
    simp [coordinateDirection, Pi.single_eq_of_ne hk]
  · simp
private theorem exp_mean_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (c : ℂ) (b : V) (z w : KPArch.Space d) :
    fderiv ℝ (fun y => Complex.exp (c * (meanCLM d y : ℂ)) • b) z w =
      (c * (meanCLM d w : ℂ) * Complex.exp (c * (meanCLM d z : ℂ))) • b := by
  have hm := (Complex.ofRealCLM.comp (meanCLM d)).hasFDerivAt (x := z)
  have he := (hm.const_smul c).cexp.smul_const b
  have he' : HasFDerivAt (fun y => Complex.exp (c * (meanCLM d y : ℂ)) • b)
      ((Complex.exp (c * (meanCLM d z : ℂ)) • c • (Complex.ofRealCLM.comp (meanCLM d))).smulRight b) z := by
    simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using he
  rw [he'.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  ring
private theorem exp_mean_second {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (c : ℂ) (b : V) (z w : KPArch.Space d) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => Complex.exp (c * (meanCLM d x : ℂ)) • b) y w) z w =
      ((c * (meanCLM d w : ℂ)) ^ 2 * Complex.exp (c * (meanCLM d z : ℂ))) • b := by
  have hfun : (fun y => fderiv ℝ (fun x => Complex.exp (c * (meanCLM d x : ℂ)) • b) y w) =
      fun y => Complex.exp (c * (meanCLM d y : ℂ)) • ((c * (meanCLM d w : ℂ)) • b) := by
    funext y
    rw [exp_mean_fderiv]
    simp only [smul_smul]
    congr 1
    ring
  rw [hfun, exp_mean_fderiv, smul_smul]
  congr 1
  ring
private theorem exp_mean_laplacian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (hd : 0 < d) (s : ℂ) (b : V) (z : KPArch.Space d) :
    Δloc d (fun y => KPIncomingCasimir.heightFactor d s (KPCuspLogShape.meanHeight d y) • b) z =
      KPContinuation.spectralCoordinate (d : ℤ) s •
        (KPIncomingCasimir.heightFactor d s (KPCuspLogShape.meanHeight d z) • b) := by
  have hf : ContDiff ℝ 2 (fun y : KPArch.Space d =>
      KPIncomingCasimir.heightFactor d s (KPCuspLogShape.meanHeight d y) • b) := by
    simp only [KPIncomingCasimir.heightFactor, ← meanCLM_apply]
    apply ContDiff.smul_const
    have hm : ContDiff ℝ 2 (fun y => (meanCLM d y : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (meanCLM d).contDiff
    exact ((contDiff_const.mul hm).cexp)
  rw [Δloc_coordinate_expression d _ hf]
  simp only [KPIncomingCasimir.heightFactor, ← meanCLM_apply]
  simp only [exp_mean_second]
  simp only [exp_mean_fderiv, meanCLM_dir]
  simp only [ite_true, show ¬ ((0 : Fin 3) = 2) from by decide,
    show ¬ ((1 : Fin 3) = 2) from by decide, ite_false,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_smul,
    add_zero, sub_zero]
  simp only [smul_zero, sub_zero, ← neg_smul, smul_smul, ← add_smul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  simp only [KPContinuation.spectralCoordinate, Int.cast_natCast]
  field_simp
  ring

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)

private theorem flat_height_formula (s : ℂ) (v : S)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (x : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.L F ζ hζ U ι s v
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x) * c.val) =
    KPIncomingCasimir.heightFactor (KPCuspLogShape.dimension F) s
      (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x) *
        KPContActualSphericalFlatStage.L F ζ hζ U ι s v c.val := by
  rw [KPContinuation.ChamberFlatCasimir.iwasawa_insertion]
  let v₀ := (KPContActualSphericalFlatStage.Stage F ζ hζ U).subtype (ι v)
  change (KPContFlatSourceRecipe.flatR F ζ hζ s v₀).val
    ((KPGlobalTorusFunctionData.N F ζ hζ _ * _) * c.val) = _
  rw [mul_assoc]
  have hn := (KPContFlatSourceRecipe.flatR F ζ hζ s v₀).property 1
    (KPContinuation.ChamberFlatCasimir.horizontalAdele F ζ hζ x, 0)
    ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ
      (KPContinuation.ChamberFlatCasimir.heights F ζ hζ x)).val * c.val)
  have hn' : (KPContFlatSourceRecipe.flatR F ζ hζ s v₀).val
      (KPGlobalTorusFunctionData.N F ζ hζ
        (KPContinuation.ChamberFlatCasimir.horizontalAdele F ζ hζ x, 0) *
        ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ
          (KPContinuation.ChamberFlatCasimir.heights F ζ hζ x)).val * c.val)) =
      (KPContFlatSourceRecipe.flatR F ζ hζ s v₀).val
        ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ
          (KPContinuation.ChamberFlatCasimir.heights F ζ hζ x)).val * c.val) := by
    simpa [KPGlobalTorusFunctionData.deltaHalf] using hn
  rw [hn', KPContFlatArchDiagonalMultiplier.flatR_covariance]
  change Complex.exp ((4 / 3 + 2 * s) *
    ((∑ w, KPContinuation.ChamberFlatCasimir.heights F ζ hζ x w : ℝ) : ℂ)) *
    _ = _
  congr 1
  have he := (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).sum_comp
    (fun i => (x i).2)
  unfold KPContinuation.ChamberFlatCasimir.heights
  rw [he, KPIncomingCasimir.heightFactor, KPCuspLogShape.meanHeight]
  have hnz : (KPCuspLogShape.dimension F : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (KPCuspLogShape.dimension_pos F
      (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).1))
  congr 1
  push_cast
  field_simp

end FlatCalculation

theorem flat_casimir (s : ℂ) (hs : s ∈ V) (v : S)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (fun x => KPContActualSphericalFlatStage.L F ζ hζ U ι s v
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x) * c.val)) z =
    lambda F s * KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val) := by
  have hfun : (fun x : KPArch.Space (KPCuspLogShape.dimension F) =>
      KPContActualSphericalFlatStage.L F ζ hζ U ι s v
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x) * c.val)) =
      fun x => KPIncomingCasimir.heightFactor (KPCuspLogShape.dimension F) s
        (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x) •
          KPContActualSphericalFlatStage.L F ζ hζ U ι s v c.val := by
    funext x
    exact FlatCalculation.flat_height_formula F ζ hζ U ι s v c x
  rw [hfun]
  have hΔ := FlatCalculation.exp_mean_laplacian (KPCuspLogShape.dimension F)
    (KPCuspLogShape.dimension_pos F
      (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).1) s
    (KPContActualSphericalFlatStage.L F ζ hζ U ι s v c.val) z
  change KPContFlatCuspCasimirSpecialization.Δloc _ _ _ = _
  rw [hΔ, FlatCalculation.flat_height_formula F ζ hζ U ι s v c z]
  have hd : d F = KPCuspLogShape.dimension F :=
    KPContFlatArchDiagonalMultiplier.complexDimension_eq F ζ hζ
  simp only [smul_eq_mul, lambda, hd]

private theorem frameJet_eq (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (k : ℕ) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) :
    frameJet F ζ hζ C R P H U ι f hι hf k s a x =
      (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ) *
        jet F ζ hζ U ι f k s
          (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
            (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (level F ζ hζ C R P H U))
              (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x,
                (H.atlas (level F ζ hζ C R P H U)).representative i))) := by
  simp only [frameJet, lineJet, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContSectorScalarLineAlgebra.S_apply, coveredJet, dif_pos hs]

theorem frameJet_eq_derivative (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) (hx : x ∈ a.omega) :
    iteratedDerivWithin k
      (fun z => frameJet F ζ hζ C R P H U ι f hι hf 0 z a x) V s =
        frameJet F ζ hζ C R P H U ι f hι hf k s a x := by
  have heq : Set.EqOn (fun z => frameJet F ζ hζ C R P H U ι f hι hf 0 z a x)
      (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ) *
        jet F ζ hζ U ι f 0 z
          (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
            (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (level F ζ hζ C R P H U))
              (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x,
                (H.atlas (level F ζ hζ C R P H U)).representative i)))) V :=
    fun z hz => frameJet_eq F ζ hζ C R P H U ι f hι hf 0 z hz a x
  have heq2 : Set.EqOn (fun z => jet F ζ hζ U ι f 0 z
        (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
          (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (level F ζ hζ C R P H U))
            (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x,
              (H.atlas (level F ζ hζ C R P H U)).representative i))))
      (fun z => KPContActualChamberNormalSeries.E F ζ hζ U ι f z
        (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
          (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
            (level F ζ hζ C R P H U))
            (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x,
              (H.atlas (level F ζ hζ C R P H U)).representative i)))) V :=
    fun z _ => by simp only [jet, iteratedDerivWithin_zero]
  rw [(iteratedDerivWithin_congr heq) hs, iteratedDerivWithin_const_mul_field,
    frameJet_eq F ζ hζ C R P H U ι f hι hf k s hs a x, (iteratedDerivWithin_congr heq2) hs]
  rfl

def coordinateWord (w : List (Fin (d F) × Fin 3)) (u : M F → ℂ) : M F → ℂ :=
  w.foldr (fun b v => HyperbolicChart.coordinateDerivative (d F) b.1 b.2 v) u

def spatialOperator (J : Finset (List (Fin (d F) × Fin 3)))
    (c : List (Fin (d F) × Fin 3) → M F → ℂ) (u : M F → ℂ) (x : M F) : ℂ :=
  ∑ w ∈ J, c w x * coordinateWord F w u x

 def frameGroup {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) : KPContActualChamberNormalSeries.G F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
      (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x)) *
        (H.atlas (level F ζ hζ C R P H U)).representative i
private theorem frameGroup_projection {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) :
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U)
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (frameGroup F ζ hζ C R P H U a x)) =
    Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ (level F ζ hζ C R P H U))
      (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x,
        (H.atlas (level F ζ hζ C R P H U)).representative i) := by
  unfold frameGroup
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap]
  rw [KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
private theorem frameJet_literal (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (k : ℕ) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) :
    frameJet F ζ hζ C R P H U ι f hι hf k s a x =
      (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ) *
        jet F ζ hζ U ι f k s (frameGroup F ζ hζ C R P H U a x) := by
  rw [← coveredJet_projection F ζ hζ C R P H U ι f hι hf k s hs,
    frameGroup_projection]
  simp [frameJet, lineJet, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContSectorScalarLineAlgebra.S_apply]

private theorem E_holo (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (g : KPContActualChamberNormalSeries.G F ζ hζ) :
    DifferentiableOn ℂ (fun s => KPContActualChamberNormalSeries.E F ζ hζ U ι f s g) V := by
  let A : Set (KPContActualChamberNormalSeries.G F ζ hζ) := {g}
  letI : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_singleton
  have hh := KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf 0 [] A isCompact_singleton
  have hd := (ContinuousMap.evalCLM ℂ (⟨g,Set.mem_singleton g⟩ : A)).differentiable.comp_differentiableOn hh
  apply hd.congr
  intro s hs
  simp [KPContActualChamberNormalSeries.compactMixedJet, hs,
    KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord]
private theorem frame_holo (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) (hx : x ∈ a.omega) :
    DifferentiableOn ℂ (fun s => frameJet F ζ hζ C R P H U ι f hι hf 0 s a x) V := by
  let g := KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U
    (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ (level F ζ hζ C R P H U))
      (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x,
        (H.atlas (level F ζ hζ C R P H U)).representative i))
  have hh := (E_holo F ζ hζ U ι f hι hf g).const_mul
    (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ)
  apply hh.congr
  intro s hs

  simp [frameJet, lineJet, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContSectorScalarLineAlgebra.S_apply, coveredJet, hs, jet, g]
private theorem coordinateWord_eq (w : List (Fin (d F) × Fin 3)) (u : M F → ℂ) :
    coordinateWord F w u = RightFrame.PullbackWords.constantDirectionWord
      (w.map (fun b => HyperbolicChart.coordinateVector (d F) b.1 b.2)) u := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (fun x => fderiv ℝ (coordinateWord F w u) x (HyperbolicChart.coordinateVector (d F) b.1 b.2)) =
      (fun x => fderiv ℝ (RightFrame.PullbackWords.constantDirectionWord
        (w.map (fun b => HyperbolicChart.coordinateVector (d F) b.1 b.2)) u) x
          (HyperbolicChart.coordinateVector (d F) b.1 b.2))
    rw [ih]

private theorem coordinateWord_local (w : List (Fin (d F) × Fin 3))
    {u v : M F → ℂ} {x : M F} (he : u =ᶠ[𝓝 x] v) :
    coordinateWord F w u x = coordinateWord F w v x := by
  have hh : ∀ w, coordinateWord F w u =ᶠ[𝓝 x] coordinateWord F w v := by
    intro w
    induction w with
    | nil => exact he
    | cons b w ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      change fderiv ℝ (coordinateWord F w u) y _ = fderiv ℝ (coordinateWord F w v) y _
      rw [hy]
  exact (hh w).self_of_nhds

private theorem rationalLift_eq_matrixRationalHom (γ : KPCuspArithmetic.PGL2 F) :
    KPMsClearedTruncationL2.rationalLift F ζ hζ γ =
      KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ γ := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with
  | mk m =>
    simp only [KPContFlatRationalCosetCovariance.matrixRationalHom,
      MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_mk,
      KPRationalAdelicSplitting.rationalPGLHom_mk, KPMsClearedTruncationL2.rationalLift_mk]
    rfl

private theorem arch_comm_finite (r : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ r) c.val := by
  apply RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ r
    ⟨c.val, RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ ?_⟩
  have hc := c.property
  rw [MonoidHom.mem_ker] at hc ⊢
  obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) c.val
  rw [← hd] at hc ⊢
  funext w
  have hw := congrFun hc w
  change Matrix.ProjGenLinGroup.mk
    (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ d)) = 1 at hw
  have hh := congrArg
    (Matrix.ProjGenLinGroup.map
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom) hw
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
    ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)))
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ d)) = 1
  simpa only [Matrix.ProjGenLinGroup.map_mk, map_one,
    Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
    KPAdelicCoverRestrictedProduct.matrixEval] using hh

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability in
set_option maxHeartbeats 1600000 in
private theorem flat_fiber_formula (s : ℂ) (v : S) (hs : s ∈ V)
    (g : KPSmoothActualFlowData.GInfinity F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ g * c.val) =
    KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
          (KPMsFixedHaarDisintegration.archBasepoint F g)) * c.val) := by
  have hz := KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection F ζ hζ
    (KPMsFixedHaarDisintegration.archBasepoint F g)
  obtain ⟨k,hk⟩ := (KPContSectorArchSphericalFibers.archBasepoint_eq_iff F _ g).mp hz
  conv_lhs => rw [hk, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  have hc := arch_comm_finite F ζ hζ k.val c
  rw [mul_assoc, hc.eq, ← mul_assoc]
  have hsΩ : s ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ)/6 < s.re
    change (1 : ℝ)/3 < s.re at hs
    linarith
  exact (KPContActualSphericalFlatStage.covariance F ζ hζ U ι s hsΩ).2.1 v _ k

set_option maxHeartbeats 1600000 in
private theorem term_arch_formula (s : ℂ) (hs : s ∈ V)
    (q : KPContActualChamberNormalSeries.Q F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    ∃ c' : KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
      KPContActualChamberNormalSeries.term F ζ hζ U ι f q s
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val) =
      KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ ((Quotient.out q) • z)) * c'.val) := by
  let σ : KPCuspArithmetic.PGL2 F := Quotient.out q
  obtain ⟨b,hb⟩ := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.rationalLift_split F ζ hζ σ
  refine ⟨b*c,?_⟩
  intro z
  unfold KPContActualChamberNormalSeries.term KPContActualChamberNormalSeries.lift
  rw [← rationalLift_eq_matrixRationalHom F ζ hζ σ,hb]
  have hc := arch_comm_finite F ζ hζ (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) b
  rw [mul_assoc, ← mul_assoc b.val, ← hc.eq, ← mul_assoc, ← mul_assoc,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  rw [mul_assoc]
  change KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archRational σ *
        KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * (b*c).val) = _
  rw [flat_fiber_formula F ζ hζ U ι s (f s) hs]
  rw [KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archBasepoint_mul,
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection,
    KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archRational_action σ z]
  rfl

private theorem frame_expansion
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (w : List (Fin (d F) × Fin 3))
    (x : M F) (hx : x ∈ a.omega) :
    ∃ N : ℕ, ∃ c : Fin N → ℂ, ∃ r : Fin N → KPContActualChamberNormalSeries.Word F,
      (∀ j, (r j).length ≤ w.length) ∧
      ∀ u : KPContActualChamberNormalSeries.G F ζ hζ → ℂ, KPMsGreenFlux.Smooth F ζ hζ u →
        coordinateWord F w (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
          u (frameGroup F ζ hζ C R P H U a y)) x =
          ∑ j : Fin N, c j * KPContActualChamberNormalSeries.rightWord F ζ hζ (r j) u
            (frameGroup F ζ hζ C R P H U a x) := by
  let Lmap : M F → KPContSectorCoveredQuotientVocabulary.SymmetricSpace F :=
    fun y => a.kind.representative • KPContCotangentActualOverlap.labeledA a.places y
  have hA : ContDiff ℝ (⊤ : ℕ∞) (KPContCotangentActualOverlap.labeledA a.places) := by
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_apply ℝ _ (a.places.symm j)).comp (CotangentLogCoframe.A (d F)).contDiff
  have hLmap : ContDiff ℝ (⊤ : ℕ∞) Lmap :=
    (CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff
      F a.kind.representative).comp hA
  obtain ⟨O,W,ℓ,ψ,fields,hO,hW,hxW,hℓ,hψ,hψO,hfields,hframe,hrec,hpull⟩ :=
    KPContinuation.ChamberJetGeometry.local_iwasawa_frame F ζ hζ
      ((H.atlas (level F ζ hζ C R P H U)).representative i) (Lmap x)
  let D : Set (M F) := a.omega ∩ Lmap ⁻¹' W
  have hD : IsOpen D := a.isOpen_omega.inter (hW.preimage hLmap.continuous)
  have hxD : x ∈ D := ⟨hx,hxW⟩
  let Ψ : M F → (KPSmoothActualFlowData.B F → ℝ) := ψ ∘ Lmap
  have hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ D := hψ.comp hLmap.contDiffOn (fun y hy => hy.2)
  have hΨO : Set.MapsTo Ψ D O := fun y hy => hψO hy.2
  let c₀ : ℂ := (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ)
  have hphase : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ)) =ᶠ[𝓝 x] (fun _ => c₀) := by
    have he := a.splitting_locallyConstant.comp (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ))
    have hh := he.eventually_eq (⟨x,hx⟩ : a.omega)
    have hw : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ)) =ᶠ[𝓝[a.omega] x] (fun _ => c₀) := by
      rw [nhdsWithin_eq_map_subtype_coe hx]
      exact hh
    rwa [a.isOpen_omega.nhdsWithin_eq hx] at hw
  let w' := w.map (fun b => HyperbolicChart.coordinateVector (d F) b.1 b.2)
  obtain ⟨N,c,r,hc,hr,he⟩ := RightFrame.PullbackWords.transport O D hO hD fields hfields hframe Ψ hΨ hΨO w'
  refine ⟨N,fun j => c₀ * (c j x : ℂ),r,fun j => by simpa [w'] using hr j,?_⟩
  intro u hu
  have hlocal : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
      u (frameGroup F ζ hζ C R P H U a y)) =ᶠ[𝓝 x] (fun y => c₀ * u (ℓ (Ψ y))) := by
    filter_upwards [hD.mem_nhds hxD,hphase] with y hy hp
    rw [hp]
    dsimp only [Ψ,Function.comp_def]
    rw [hrec (Lmap y) hy.2]
    rfl
  rw [coordinateWord_local F w hlocal, coordinateWord_eq]
  change RightFrame.PullbackWords.directionalWord (fun (v : M F) (_ : M F) => v) w'
    (fun y => c₀ * ((u ∘ ℓ) ∘ Ψ) y) x = _
  rw [FrameCalculus.word_const_mul D hD (fun (v : M F) (_ : M F) => v)
    (fun _ => contDiffOn_const) _ ((hpull u hu).1.comp hΨ hΨO) c₀ w' x hxD]
  change c₀ * RightFrame.PullbackWords.constantDirectionWord w' ((u ∘ ℓ) ∘ Ψ) x = _
  rw [he _ (hpull u hu).1 x hxD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← (hpull u hu).2 (r j) (Ψ x) (hΨO hxD)]
  have hrex : ℓ (Ψ x) = frameGroup F ζ hζ C R P H U a x := hrec (Lmap x) hxW
  rw [hrex]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

private theorem coordinateWord_frame_tsum (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (w : List (Fin (d F) × Fin 3))
    (x : M F) (hx : x ∈ a.omega) :
    coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf 0 s a) x =
      ∑' q : KPContActualChamberNormalSeries.Q F, coordinateWord F w
        (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
          KPContActualChamberNormalSeries.term F ζ hζ U ι f q s
            (frameGroup F ζ hζ C R P H U a y)) x := by
  have hfun : frameJet F ζ hζ C R P H U ι f hι hf 0 s a =
      fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s (frameGroup F ζ hζ C R P H U a y) := by
    funext y
    simpa only [jet,iteratedDerivWithin_zero] using frameJet_literal F ζ hζ C R P H U ι f hι hf 0 s hs a y
  obtain ⟨N,c,r,hr,he⟩ := frame_expansion F ζ hζ C R P H U a w x hx
  rw [hfun, he _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf s hs)]
  simp_rw [he _ (actualTerm_smooth F ζ hζ U ι f hι hf _ s hs)]
  have hj (j : Fin N) : Summable (fun q => c j * KPContActualChamberNormalSeries.rightWord F ζ hζ (r j)
      (KPContActualChamberNormalSeries.term F ζ hζ U ι f q s) (frameGroup F ζ hζ C R P H U a x)) := by
    have hh := (KPContActualChamberNormalSeries.mixed_summable F ζ hζ U ι f hι hf 0 (r j) s hs
      (frameGroup F ζ hζ C R P H U a x)).of_norm
    simpa only [KPContActualChamberNormalSeries.mixedJet,iteratedDerivWithin_zero] using hh.mul_left (c j)
  rw [Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hj j)]
  apply Finset.sum_congr rfl
  intro j hjmem
  rw [tsum_mul_left]
  congr 1
  simpa only [KPContActualChamberNormalSeries.mixedJet,iteratedDerivWithin_zero] using
    KPContActualChamberNormalSeries.mixedJet_eq_tsum F ζ hζ U ι f hι hf 0 (r j) s hs
      (frameGroup F ζ hζ C R P H U a x)

private theorem frameWord_data (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (w : List (Fin (d F) × Fin 3))
    (x : M F) (hx : x ∈ a.omega) :
    DifferentiableOn ℂ (fun z => coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V ∧
    ∀ k s, s ∈ V → coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf k s a) x =
      iteratedDerivWithin k
        (fun z => coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V s := by
  let Lmap : M F → KPContSectorCoveredQuotientVocabulary.SymmetricSpace F :=
    fun y => a.kind.representative • KPContCotangentActualOverlap.labeledA a.places y
  have hA : ContDiff ℝ (⊤ : ℕ∞) (KPContCotangentActualOverlap.labeledA a.places) := by
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_apply ℝ _ (a.places.symm j)).comp (CotangentLogCoframe.A (d F)).contDiff
  have hLmap : ContDiff ℝ (⊤ : ℕ∞) Lmap :=
    (CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff
      F a.kind.representative).comp hA
  obtain ⟨O,W,ℓ,ψ,fields,hO,hW,hxW,hℓ,hψ,hψO,hfields,hframe,hrec,hpull⟩ :=
    KPContinuation.ChamberJetGeometry.local_iwasawa_frame F ζ hζ
      ((H.atlas (level F ζ hζ C R P H U)).representative i) (Lmap x)
  let D : Set (M F) := a.omega ∩ Lmap ⁻¹' W
  have hD : IsOpen D := a.isOpen_omega.inter (hW.preimage hLmap.continuous)
  have hxD : x ∈ D := ⟨hx,hxW⟩
  let Ψ : M F → (KPSmoothActualFlowData.B F → ℝ) := ψ ∘ Lmap
  have hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ D := hψ.comp hLmap.contDiffOn (fun y hy => hy.2)
  have hΨO : Set.MapsTo Ψ D O := fun y hy => hψO hy.2
  let h := fun z y => KPContActualChamberNormalSeries.E F ζ hζ U ι f z (ℓ y)
  obtain ⟨hsp,hj,hhol⟩ := group_chart_analytic F ζ hζ U ι f hι hf O ℓ fields hℓ hpull
  let c : ℂ := (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ)
  have hphase : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ)) =ᶠ[𝓝 x] (fun _ => c) := by
    have he := a.splitting_locallyConstant.comp (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ))
    have hh := he.eventually_eq (⟨x,hx⟩ : a.omega)
    have hw : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ)) =ᶠ[𝓝[a.omega] x] (fun _ => c) := by
      rw [nhdsWithin_eq_map_subtype_coe hx]
      exact hh
    rwa [a.isOpen_omega.nhdsWithin_eq hx] at hw
  have he (k : ℕ) (s : ℂ) (hs : s ∈ V) :
      frameJet F ζ hζ C R P H U ι f hι hf k s a =ᶠ[𝓝 x]
        (fun y => c * iteratedDerivWithin k (fun z => h z (Ψ y)) V s) := by
    filter_upwards [hD.mem_nhds hxD,hphase] with y hy hp
    rw [frameJet_literal F ζ hζ C R P H U ι f hι hf k s hs a y, hp]
    simp only [jet,h,Ψ,Function.comp_def]
    rw [hrec (Lmap y) hy.2]
    rfl
  let w' := w.map (fun b => HyperbolicChart.coordinateVector (d F) b.1 b.2)
  have hw (k : ℕ) (s : ℂ) (hs : s ∈ V) :
      coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf k s a) x =
        c * RightFrame.PullbackWords.constantDirectionWord w'
          (fun y => iteratedDerivWithin k (fun z => h z (Ψ y)) V s) x := by
    rw [coordinateWord_local F w (he k s hs), coordinateWord_eq]
    exact FrameCalculus.word_const_mul D hD (fun (v : M F) (_ : M F) => v)
      (fun _ => contDiffOn_const) _
      ((FrameCalculus.parameter_jet_smooth O hO fields hfields hframe V
        KPChamberL2Defect.chamber_isOpen h hsp hj hhol k s hs).comp hΨ hΨO) c w' x hxD
  have hg := FrameCalculus.pullback_word_holomorphic O hO fields hfields hframe V
    KPChamberL2Defect.chamber_isOpen h hsp hhol D hD Ψ hΨ hΨO w' x hxD
  refine ⟨(hg.const_mul c).congr (fun z hz => by simpa only [iteratedDerivWithin_zero, Function.comp_def] using hw 0 z hz), ?_⟩
  intro k s hs
  rw [hw k s hs, FrameCalculus.pullback_parameter_word_commute O hO fields hfields hframe V
    KPChamberL2Defect.chamber_isOpen h hsp hj hhol D hD Ψ hΨ hΨO k s hs w' x hxD]
  have he0 : Set.EqOn
      (fun z => coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x)
      (fun z => c * RightFrame.PullbackWords.constantDirectionWord w' (h z ∘ Ψ) x) V :=
    fun z hz => by simpa only [iteratedDerivWithin_zero, Function.comp_def] using hw 0 z hz
  rw [iteratedDerivWithin_congr he0 hs, iteratedDerivWithin_const_mul_field]

theorem spatial_commute (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i)
    (J : Finset (List (Fin (d F) × Fin 3)))
    (c : List (Fin (d F) × Fin 3) → M F → ℂ)
    (hc : ∀ w ∈ J, ContDiffOn ℝ (⊤ : ℕ∞) (c w) a.omega)
    (x : M F) (hx : x ∈ a.omega) :
    iteratedDerivWithin k
      (fun z => spatialOperator F J c (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V s =
    spatialOperator F J c (frameJet F ζ hζ C R P H U ι f hι hf k s a) x := by
  unfold spatialOperator
  have hd : ∀ w ∈ J, ContDiffWithinAt ℂ (k : ℕ∞)
      (fun z => c w x * coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V s := by
    intro w hw
    exact (((frameWord_data F ζ hζ C R P H U ι f hι hf a w x hx).1.const_mul (c w x)).contDiffOn
      KPChamberL2Defect.chamber_isOpen).contDiffWithinAt hs
  rw [show iteratedDerivWithin k
      (fun z => ∑ w ∈ J, c w x * coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V s =
      ∑ w ∈ J, iteratedDerivWithin k
        (fun z => c w x * coordinateWord F w (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V s by
    simpa only [Finset.sum_fn] using iteratedDerivWithin_sum hs
      KPChamberL2Defect.chamber_isOpen.uniqueDiffOn hd]
  apply Finset.sum_congr rfl
  intro w hw
  rw [iteratedDerivWithin_const_mul_field,
    ← (frameWord_data F ζ hζ C R P H U ι f hι hf a w x hx).2 k s hs]

 def lapWords (d : ℕ) : Finset (List (Fin d × Fin 3)) :=
  Finset.univ.biUnion (fun i => {[(i,2),(i,2)], [(i,2)], [(i,0),(i,0)], [(i,1),(i,1)]})
 def lapCoeff (d : ℕ) (w : List (Fin d × Fin 3)) (x : HyperbolicChart.Space d) : ℂ :=
  ∑ i : Fin d, ((if w = [(i,2),(i,2)] then -1 else 0) +
    (if w = [(i,2)] then 2 else 0) +
    (if w = [(i,0),(i,0)] then -(Real.exp (2 * x (i,2)) : ℂ) else 0) +
    (if w = [(i,1),(i,1)] then -(Real.exp (2 * x (i,2)) : ℂ) else 0))
private theorem lapCoeff_smooth (w : List (Fin (d F) × Fin 3)) : ContDiff ℝ (⊤ : ℕ∞) (lapCoeff (d F) w) := by
  unfold lapCoeff
  apply ContDiff.sum; intro i hi
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x : M F => Real.exp (2 * x (i,2))) := by fun_prop
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun x : M F => (Real.exp (2 * x (i,2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hr
  split_ifs <;> fun_prop (disch := assumption)
private theorem lapOperator (u : M F → ℂ) (x : M F) :
    spatialOperator F (lapWords (d F)) (lapCoeff (d F)) u x = HyperbolicChart.laplacian (d F) u x := by
  have hm (i : Fin (d F)) (k : Fin 3) : [(i,k),(i,k)] ∈ lapWords (d F) := by
    fin_cases k <;> simp [lapWords]
  have hs (i : Fin (d F)) : [(i,2)] ∈ lapWords (d F) := by simp [lapWords]
  simp only [spatialOperator, lapCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', hm, hs, if_true, neg_one_mul, neg_mul,
    coordinateWord, List.foldr_cons, List.foldr_nil, HyperbolicChart.laplacian]
  ring
private theorem rational_pullback (γ : KPCuspArithmetic.PGL2 F)
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℂ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (fun y => u (γ • y)) z =
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) u (γ • z) := by
  obtain ⟨B,hB⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  have he : (fun y : KPArch.Space (KPCuspLogShape.dimension F) => γ • y) =
      KPArch.productAction (KPCuspLogShape.dimension F)
        (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B) := by
    funext y
    rw [← hB]
    exact KPCuspSiegel.action_mk F B y
  simp_rw [show ∀ y, γ • y = KPArch.productAction (KPCuspLogShape.dimension F)
    (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B) y from
      fun y => congrFun he y]
  exact KPContArchLaplacianNaturality.pullback _ _ _ hu z

private theorem flat_arch_smooth (s : ℂ) (v : S) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val)) := by
  have he := funext (FlatCalculation.flat_height_formula F ζ hζ U ι s v c)
  rw [he]
  simp only [KPIncomingCasimir.heightFactor, ← FlatCalculation.meanCLM_apply]
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun y => (FlatCalculation.meanCLM (KPCuspLogShape.dimension F) y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (FlatCalculation.meanCLM _).contDiff
  exact (contDiff_const.mul hm).cexp.mul contDiff_const

private theorem term_arch_casimir (s : ℂ) (hs : s ∈ V)
    (q : KPContActualChamberNormalSeries.Q F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (fun y => KPContActualChamberNormalSeries.term F ζ hζ U ι f q s
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ y) * c.val)) z =
    lambda F s * KPContActualChamberNormalSeries.term F ζ hζ U ι f q s
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) * c.val) := by
  obtain ⟨c',he⟩ := term_arch_formula F ζ hζ U ι f s hs q c
  simp_rw [he]
  rw [rational_pullback F (Quotient.out q) _ (flat_arch_smooth F ζ hζ U ι s (f s) c') z]
  exact flat_casimir F ζ hζ U ι s hs (f s) c' _

private theorem term_frame_casimir (s : ℂ) (hs : s ∈ V)
    (q : KPContActualChamberNormalSeries.Q F)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) (hx : x ∈ a.omega) :
    HyperbolicChart.laplacian (d F)
      (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
        KPContActualChamberNormalSeries.term F ζ hζ U ι f q s (frameGroup F ζ hζ C R P H U a y)) x =
    lambda F s * ((KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ) *
      KPContActualChamberNormalSeries.term F ζ hζ U ι f q s (frameGroup F ζ hζ C R P H U a x)) := by
  let u : KPArch.Space (KPCuspLogShape.dimension F) → ℂ := fun z =>
    KPContActualChamberNormalSeries.term F ζ hζ U ι f q s
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) *
          (H.atlas (level F ζ hζ C R P H U)).representative i)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    obtain ⟨c',he⟩ := term_arch_formula F ζ hζ U ι f s hs q ((H.atlas (level F ζ hζ C R P H U)).representative i)
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => _)
    simp_rw [he]
    exact (flat_arch_smooth F ζ hζ U ι s (f s) c').comp
      (CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff F (Quotient.out q))
  let v : KPArch.Space (KPCuspLogShape.dimension F) → ℂ := fun z => u (a.kind.representative • z)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hu.comp
    (CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff F a.kind.representative)
  let c₀ := (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ)
  have hp : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ)) =ᶠ[𝓝 x] (fun _ => c₀) := by
    have he := (a.splitting_locallyConstant.comp (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ))).eventually_eq (⟨x,hx⟩ : a.omega)
    have hw : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ)) =ᶠ[𝓝[a.omega] x] (fun _ => c₀) := by
      rw [nhdsWithin_eq_map_subtype_coe hx]; exact he
    rwa [a.isOpen_omega.nhdsWithin_eq hx] at hw
  have he : (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
        KPContActualChamberNormalSeries.term F ζ hζ U ι f q s (frameGroup F ζ hζ C R P H U a y)) =ᶠ[𝓝 x]
      (fun y => c₀ * v (KPContCotangentActualOverlap.labeledA a.places y)) := by
    filter_upwards [hp] with y hy
    rw [hy]; rfl
  rw [← lapOperator]
  unfold spatialOperator
  simp_rw [coordinateWord_local F _ he]
  change spatialOperator F (lapWords (d F)) (lapCoeff (d F))
    (fun y => c₀ * v (KPContCotangentActualOverlap.labeledA a.places y)) x = _
  rw [lapOperator]
  have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F) (KPCuspLogShape.dimension F) a.places
    (fun y => c₀ * v y) (contDiff_const.mul hv) x
  change KPContActualSphericalFlatStage.localLaplacian _ (fun y => c₀ * v y)
    (KPContCotangentActualOverlap.labeledA a.places x) =
    HyperbolicChart.laplacian _ (fun y => c₀ * v (KPContCotangentActualOverlap.labeledA a.places y)) x at hb
  rw [← hb, KPContArchLaplacianNaturality.localLaplacian_const_mul _ _ hv,
    rational_pullback F a.kind.representative u hu,
    term_arch_casimir F ζ hζ U ι f s hs q]
  change c₀ * (lambda F s * u (a.kind.representative • KPContCotangentActualOverlap.labeledA a.places x)) = _
  dsimp [c₀,u,frameGroup]
  ring

private theorem coordinateWord_term_summable (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (w : List (Fin (d F) × Fin 3))
    (x : M F) (hx : x ∈ a.omega) :
    Summable (fun q : KPContActualChamberNormalSeries.Q F => coordinateWord F w
      (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
        KPContActualChamberNormalSeries.term F ζ hζ U ι f q s (frameGroup F ζ hζ C R P H U a y)) x) := by
  obtain ⟨N,c,r,hr,he⟩ := frame_expansion F ζ hζ C R P H U a w x hx
  simp_rw [he _ (actualTerm_smooth F ζ hζ U ι f hι hf _ s hs)]
  apply summable_sum
  intro j hj
  have hh := (KPContActualChamberNormalSeries.mixed_summable F ζ hζ U ι f hι hf 0 (r j) s hs
    (frameGroup F ζ hζ C R P H U a x)).of_norm
  simpa only [KPContActualChamberNormalSeries.mixedJet,iteratedDerivWithin_zero] using hh.mul_left (c j)

theorem casimir (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) (hx : x ∈ a.omega) :
    HyperbolicChart.laplacian (d F)
      (frameJet F ζ hζ C R P H U ι f hι hf 0 s a) x =
    lambda F s * frameJet F ζ hζ C R P H U ι f hι hf 0 s a x := by
  rw [← lapOperator]
  unfold spatialOperator
  simp_rw [coordinateWord_frame_tsum F ζ hζ C R P H U ι f hι hf s hs a _ x hx, ← tsum_mul_left]
  have hj : ∀ w ∈ lapWords (d F), Summable (fun q : KPContActualChamberNormalSeries.Q F =>
      lapCoeff (d F) w x * coordinateWord F w
        (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting y) : ℂ) *
          KPContActualChamberNormalSeries.term F ζ hζ U ι f q s (frameGroup F ζ hζ C R P H U a y)) x) := by
    intro w hw
    exact (coordinateWord_term_summable F ζ hζ C R P H U ι f hι hf s hs a w x hx).mul_left _
  rw [← Summable.tsum_finsetSum hj]
  conv_lhs => arg 1; ext q; change spatialOperator F (lapWords (d F)) (lapCoeff (d F)) _ x
  simp_rw [lapOperator, term_frame_casimir F ζ hζ C R P H U ι f s hs _ a x hx]
  rw [tsum_mul_left, tsum_mul_left]
  rw [frameJet_literal F ζ hζ C R P H U ι f hι hf 0 s hs a x]
  simp only [jet,iteratedDerivWithin_zero, KPContActualChamberNormalSeries.E]

private theorem laplacian_commute (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) (hx : x ∈ a.omega) :
    iteratedDerivWithin k
      (fun z => HyperbolicChart.laplacian (d F) (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V s =
    HyperbolicChart.laplacian (d F) (frameJet F ζ hζ C R P H U ι f hι hf k s a) x := by
  simp_rw [← lapOperator F]
  exact spatial_commute F ζ hζ C R P H U ι f hι hf k s hs a _ _
    (fun w hw => (lapCoeff_smooth F w).contDiffOn) x hx

theorem casimir_jets (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V)
    {i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount}
    (a : Frame F ζ hζ C R P H U i) (x : M F) (hx : x ∈ a.omega) :
    HyperbolicChart.laplacian (d F)
      (frameJet F ζ hζ C R P H U ι f hι hf k s a) x =
    lambda F s * frameJet F ζ hζ C R P H U ι f hι hf k s a x +
      ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) * lambdaJet F j s *
        frameJet F ζ hζ C R P H U ι f hι hf (k - j) s a x := by
  have hV : UniqueDiffOn ℂ V := KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
  rw [← laplacian_commute F ζ hζ C R P H U ι f hι hf k s hs a x hx]
  have he : Set.EqOn
      (fun z => HyperbolicChart.laplacian (d F) (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x)
      (fun z => lambda F z * frameJet F ζ hζ C R P H U ι f hι hf 0 z a x) V :=
    fun z hz => casimir F ζ hζ C R P H U ι f hι hf z hz a x hx
  rw [(iteratedDerivWithin_congr he) hs]
  have hl : ContDiffWithinAt ℂ k (lambda F) V s := by
    unfold lambda KPContinuation.spectralCoordinate; fun_prop
  have ht : ContDiffWithinAt ℂ k (fun z => frameJet F ζ hζ C R P H U ι f hι hf 0 z a x) V s :=
    ((frame_holo F ζ hζ C R P H U ι f hι hf a x hx).contDiffOn KPChamberL2Defect.chamber_isOpen).contDiffWithinAt hs
  rw [show iteratedDerivWithin k (fun z => lambda F z * frameJet F ζ hζ C R P H U ι f hι hf 0 z a x) V s =
      ∑ j ∈ Finset.range (k+1), (Nat.choose k j : ℂ) * iteratedDerivWithin j (lambda F) V s *
        iteratedDerivWithin (k-j) (fun z => frameJet F ζ hζ C R P H U ι f hι hf 0 z a x) V s by
    exact iteratedDerivWithin_mul hs hV hl ht]
  simp_rw [frameJet_eq_derivative F ζ hζ C R P H U ι f hι hf _ s hs a x hx]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, iteratedDerivWithin_zero, Nat.cast_one, one_mul]
  rw [add_comm]
  apply congrArg (fun z => lambda F s * frameJet F ζ hζ C R P H U ι f hι hf k s a x + z)
  have hb (j : ℕ) : iteratedDerivWithin j (lambda F) V s = lambdaJet F j s := rfl
  simp_rw [hb]
  let T := fun j => (Nat.choose k j : ℂ) * lambdaJet F j s *
    frameJet F ζ hζ C R P H U ι f hι hf (k-j) s a x
  change (∑ j ∈ Finset.range k, T (j+1)) = ∑ j ∈ Finset.Icc 1 (min k 2), T j
  have hshift : (∑ j ∈ Finset.range k, T (j+1)) = ∑ j ∈ Finset.Icc 1 k, T j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hshift]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (min_le_left _ _)⟩
  · intro j hj hn
    have hlarge : 2 < j := by
      simp only [Finset.mem_Icc] at hj hn
      omega
    dsimp [T]
    rw [(spectral_jets F s hs).2.2.2.2 j hlarge]
    simp

theorem rightWord_commute (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : KPContActualChamberNormalSeries.Word F) (s : ℂ) (hs : s ∈ V)
    (g : KPContActualChamberNormalSeries.G F ζ hζ) :
    iteratedDerivWithin k
      (fun z => KPContActualChamberNormalSeries.rightWord F ζ hζ w
        (KPContActualChamberNormalSeries.E F ζ hζ U ι f z) g) V s =
      KPContActualChamberNormalSeries.rightWord F ζ hζ w (jet F ζ hζ U ι f k s) g := by
  show iteratedDerivWithin k
      (fun z => KPContActualChamberNormalSeries.rightWord F ζ hζ w
        (KPContActualChamberNormalSeries.E F ζ hζ U ι f z) g) V s =
    KPContActualChamberNormalSeries.rightWord F ζ hζ w
      (fun g' => iteratedDerivWithin k
        (fun z => KPContActualChamberNormalSeries.E F ζ hζ U ι f z g') V s) g
  exact KPContActualChamberNormalSeries.mixedJet_commute F ζ hζ U ι f hι hf k w s hs g

abbrev Cusps := KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U

def cuspSheet (a : Cusps F ζ hζ C R P H U) (k : ℕ) (s : ℂ)
    (t : ℝ) (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) : ℂ :=
  jet F ζ hζ U ι f k s
    (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε)

theorem cusp_restriction_commute (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (a : Cusps F ζ hζ C R P H U) (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (t : ℝ) (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) :
    iteratedDerivWithin k (fun z => cuspSheet F ζ hζ C R P H U ι f a 0 z t x b ε) V s =
      cuspSheet F ζ hζ C R P H U ι f a k s t x b ε := by
  simp only [cuspSheet, jet, iteratedDerivWithin_zero]

def cuspProjection (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a))
    (k : ℕ) (s : ℂ) (t : ℝ) (b : KPCuspCharts.Shape F) :
    KPContFlatCuspIncomingEvaluation.ZeroFiber F ζ hζ C R P H U a :=
  KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
    (fun ε => ∫ z : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
      cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out z) b ε ∂μ)

namespace CuspAnalytic
set_option maxHeartbeats 1200000
open KPContFlatCuspIncomingEvaluation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (a : Cusps F ζ hζ C R P H U) (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)

 theorem scalar_cusp_frame
    (e : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ
      (atlasLevel F ζ hζ C R P H U))
    (z : KPArch.Space (KPCuspLogShape.dimension F)) (ε : rootsOfUnity 3 F) :
    (KPContSectorScalarLineAlgebra.J F ζ hζ (atlasLevel F ζ hζ C R P H U) e).val
      (z, finiteRepresentative F ζ hζ C R P H U a ε) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (KPContSectorScalarLineAlgebra.S F ζ hζ (atlasLevel F ζ hζ C R P H U)
        R P H e a.1).val ((sigma F ζ hζ C R P H U a) • z) := by
  let j := KPContSectorScalarLineAlgebra.J F ζ hζ (atlasLevel F ζ hζ C R P H U) e
  have hr := j.property.1 z (finiteRepresentative F ζ hζ C R P H U a ε)
    (sigma F ζ hζ C R P H U a)
  have hc : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
      (sigma F ζ hζ C R P H U a) * finiteRepresentative F ζ hζ C R P H U a ε =
      KPCuspGenuineMonodromy.central F ζ hζ ε * (atlas F ζ hζ C R P H U).representative a.1 := by
    have hcomm : ∀ c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ,
        c * KPCuspGenuineMonodromy.central F ζ hζ ε =
          KPCuspGenuineMonodromy.central F ζ hζ ε * c := by
      intro c
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp
        (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
          (show (KPCuspGenuineMonodromy.central F ζ hζ ε :
            KPCuspGenuineMonodromy.Cover F ζ hζ) ∈
            (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range from ⟨ε, rfl⟩)) c
    rw [finiteRepresentative, ← mul_assoc, ← mul_assoc, hcomm]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
  rw [hc, j.property.2.1] at hr
  rw [KPContSectorScalarLineAlgebra.S_apply]
  exact hr.symm

include hι hf hs in
private theorem sheet_frame
    (e : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ
      (atlasLevel F ζ hζ C R P H U))
    (he : ∀ g, e.val (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
      (atlasLevel F ζ hζ C R P H U) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s g)
    (t : ℝ) (p : KPCuspCharts.Cross F) (ε : rootsOfUnity 3 F) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t p.1 p.2 ε =
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (KPContSectorScalarLineAlgebra.S F ζ hζ (atlasLevel F ζ hζ C R P H U)
        R P H e a.1).val ((sigma F ζ hζ C R P H U a) • KPCuspCharts.toArch F (p,t)) := by
  simp only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
    iteratedDerivWithin_zero, cuspGroup]
  rw [(KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).1, ← he]
  rw [localGroup, KPContSectorScalarLineAlgebra.group_lift_formula,
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  exact scalar_cusp_frame F ζ hζ C R P H U a e _ ε

include hι hf hs

private theorem actualCuspSheet_crossAction
    (h : stabilizer F ζ hζ C R P H U a) (t : ℝ)
    (p : KPCuspCharts.Cross F) (ε : rootsOfUnity 3 F) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
      ((geometry F ζ hζ C R P H U a).crossAction h p).1
      ((geometry F ζ hζ C R P H U a).crossAction h p).2 ε =
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a h) : ℂ) *
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t p.1 p.2 ε := by
  obtain ⟨e, he, _, _⟩ := KPContActualChamberNormalSeries.descent_series F ζ hζ C R P H U ι f hι hf
  rw [sheet_frame F ζ hζ C R P H U ι hι f hf a s hs (e s) (he s hs),
    sheet_frame F ζ hζ C R P H U ι hι f hf a s hs (e s) (he s hs)]
  obtain ⟨A, hA, hc⟩ := (parabolic F ζ hζ C R P H U a).upper h h.property
  have hact : (h : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F (p,t) =
      KPCuspCharts.toArch F ((geometry F ζ hζ C R P H U a).crossAction h p,t) := by
    change KPCuspSiegel.action F _ _ = _
    rw [(geometry F ζ hζ C R P H U a).actual_action h A hA hc,
      (geometry F ζ hζ C R P H U a).crossAction_formula h A hA hc]
    rfl
  rw [← hact]
  let γ := KPCuspGenuineMonodromy.cuspInclusion F (component F ζ hζ C R P H U a)
    (((atlas F ζ hζ C R P H U).cuspAtlas a.1).cusp a.2) (sigma F ζ hζ C R P H U a) h
  have heq : (sigma F ζ hζ C R P H U a) • ((h : KPCuspArithmetic.PGL2 F) •
      KPCuspCharts.toArch F (p,t)) = (γ : KPCuspArithmetic.PGL2 F) •
      ((sigma F ζ hζ C R P H U a) • KPCuspCharts.toArch F (p,t)) := by
    simp only [γ, KPCuspGenuineMonodromy.cuspInclusion_formula, mul_smul, inv_smul_smul]
  rw [heq, KPContSectorScalarLineAlgebra.S_equivariance]
  change _ = (KPCuspGenuineMonodromy.chi F ζ hζ
    (((atlas F ζ hζ C R P H U).line a.1).rho γ) : ℂ) * _
  change (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
    ((KPCuspGenuineMonodromy.chi F ζ hζ (((atlas F ζ hζ C R P H U).line a.1).rho γ) : ℂ) * _) = _
  ring

private theorem actualCuspSheet_translation
    (l : (parabolic F ζ hζ C R P H U a).L) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
      (x + KPCuspCharts.embedding F l.val) b ε =
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
      ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd l))) : ℂ) *
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b ε := by
  let D := parabolic F ζ hζ C R P H U a
  let G := geometry F ζ hζ C R P H U a
  let h := D.inclusion (Multiplicative.ofAdd l)
  obtain ⟨A, hA, hc⟩ := D.upper h.val h.property
  have ha := G.actual_action h A hA hc ((x,b),0)
  rw [G.unipotent_action l ((x,b),0)] at ha
  have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective ha
  have he : G.crossAction h (x,b) = (x + KPCuspCharts.embedding F l.val,b) := by
    rw [G.crossAction_formula h A hA hc]
    exact (congrArg Prod.fst hp).symm
  have hh := actualCuspSheet_crossAction F ζ hζ C R P H U ι hι f hf a s hs h t (x,b) ε
  change G.crossAction h (x,b) = _ at he
  change KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
    (G.crossAction h (x,b)).1 (G.crossAction h (x,b)).2 ε = _ at hh
  rw [he] at hh
  exact hh

private theorem actualCuspSheet_kernel_representative
    (t : ℝ) (x y : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F)
    (hxy : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b ε =
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t y b ε := by
  have hx : -x + y ∈ KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice (stabilizer F ζ hζ C R P H U a)
        (parabolic F ζ hζ C R P H U a) (rho F ζ hζ C R P H U a)) := by
    simpa [sub_eq_add_neg, add_comm] using (QuotientAddGroup.eq_iff_sub_mem).mp hxy.symm
  obtain ⟨l, hl, he⟩ := hx
  have hy : y = x + KPCuspCharts.embedding F l := by rw [he]; abel
  rw [hy, actualCuspSheet_translation F ζ hζ C R P H U ι hι f hf a s hs
    ⟨l, hl.1⟩, hl.2 hl.1, map_one, Units.val_one, one_mul]

omit ι hι f hf s hs in
private theorem kernel_borel : BorelSpace (KernelTorus F ζ hζ C R P H U a) := by
  obtain ⟨hd, -⟩ := (geometry F ζ hζ C R P H U a).lattice
  let N : AddSubgroup (KPCuspCharts.Horizontal F) :=
    KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice
        (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a))
  have hle : N ≤ KPCuspCharts.translationLattice F
      (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).L :=
    AddSubgroup.map_mono
      (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).kernel_le
  letI : DiscreteTopology (N : Set (KPCuspCharts.Horizontal F)) :=
    DiscreteTopology.of_subset hd hle
  haveI : IsClosed (N : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  haveI : N.Normal := AddSubgroup.normal_of_isAddCommutative N
  haveI : T3Space (KPCuspCharts.Horizontal F ⧸ N) := QuotientAddGroup.instT3Space N
  exact AddCosetSpace.borelSpace

omit s hs in
private theorem jet_representative (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (t : ℝ) (x y : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F)
    (hxy : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y) :
    cuspSheet F ζ hζ C R P H U ι f a k s t x b ε =
      cuspSheet F ζ hζ C R P H U ι f a k s t y b ε := by
  rw [← cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs t x b ε,
    ← cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs t y b ε]
  exact iteratedDerivWithin_congr (fun z hz =>
    actualCuspSheet_kernel_representative F ζ hζ C R P H U ι hι f hf a z hz
      t x y b ε hxy) hs

omit s hs in
private theorem jet_continuous (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    Continuous (fun z : KernelTorus F ζ hζ C R P H U a =>
      cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out z) b ε) := by
  let u : KPCuspCharts.Horizontal F → ℂ := fun x =>
    cuspSheet F ζ hζ C R P H U ι f a k s t x b ε
  have hu : Continuous u := by
    have hh := KPContActualChamberNormalSeries.mixedJet_continuous F ζ hζ U ι f hι hf k [] s hs
    have harch : Continuous (fun x : KPCuspCharts.Horizontal F => KPCuspCharts.toArch F ((x,b),t)) :=
      (KPCuspCharts.toArch_contDiff F).continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hsec := (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp harch
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp hsec
    simpa only [u, cuspSheet, jet, KPContActualChamberNormalSeries.mixedJet,
      KPContActualChamberNormalSeries.rightWord, List.foldr_nil,
      cuspGroup, localGroup, Function.comp_def, Pi.mul_apply] using
      hh.comp (continuous_const.mul (hins.mul continuous_const))
  have hrel : ∀ x y, (QuotientAddGroup.leftRel
      (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice
        (stabilizer F ζ hζ C R P H U a) (parabolic F ζ hζ C R P H U a)
        (rho F ζ hζ C R P H U a)))).r x y → u x = u y := by
    intro x y h
    exact jet_representative F ζ hζ C R P H U ι hι f hf a k s hs t x y b ε (Quotient.sound h)
  have heq : (fun z : KernelTorus F ζ hζ C R P H U a => u (Quotient.out z)) =
      Quotient.lift u hrel := by
    funext z
    conv_rhs => rw [← Quotient.out_eq z]
    rfl
  change Continuous (fun z : KernelTorus F ζ hζ C R P H U a => u (Quotient.out z))
  rw [heq]
  exact hu.quotient_lift hrel

omit ι hι f hf a s hs in
private theorem integral_extension {B T : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ]
    (π : C(B,T)) (hπ : Function.Surjective π) :
    ∃ I : C(B,ℂ) →L[ℂ] ℂ, ∀ u : C(T,ℂ), I (u.comp π) = ∫ q, u q ∂μ := by
  let J : C(T,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun u => ∫ q, u q ∂μ
      map_add' := fun u v => integral_add
        (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c u => integral_smul c u }
    1 (by
      intro u
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall (u.norm_coe_le_norm)))
  let i : C(T,ℂ) →ₗᵢ[ℂ] C(B,ℂ) :=
    { toLinearMap := (ContinuousMap.compCLM ℂ ℂ π).toLinearMap
      norm_map' := by
        intro u
        apply le_antisymm
        · exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
            (fun x => u.norm_coe_le_norm (π x))
        · exact (ContinuousMap.norm_le _ (norm_nonneg (u.comp π))).mpr (fun q => by
            obtain ⟨x, rfl⟩ := hπ q
            exact (u.comp π).norm_coe_le_norm x) }
  obtain ⟨I,hI,_⟩ := exists_extension_norm_eq i.toLinearMap.range
    (J.comp i.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨I, fun u => ?_⟩
  have h := hI (i.equivRange u)
  have hi : (i.equivRange u).val = u.comp π := by
    rw [LinearIsometry.equivRange_apply_coe]; rfl
  have hj : (J.comp i.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (i.equivRange u) = J u := by
    change J (i.equivRange.symm (i.equivRange u)) = J u
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hi, hj] at h
  exact h

omit ι hι f hf a s hs in
private theorem clm_jet {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (I : E →L[ℂ] G) (g : ℂ → E) (W : Set ℂ) (hW : IsOpen W)
    (hg : DifferentiableOn ℂ g W) (k : ℕ) (s : ℂ) (hs : s ∈ W) :
    iteratedDerivWithin k (fun z => I (g z)) W s = I (iteratedDerivWithin k g W s) := by
  have hc := (hg.contDiffOn (n := (k : ℕ∞)) hW).contDiffWithinAt hs
  have h := congrArg (fun p => p (fun _ => (1 : ℂ)))
    (I.iteratedFDerivWithin_comp_left hc hW.uniqueDiffOn hs (i := k) le_rfl)
  simpa [iteratedDerivWithin, Function.comp_def] using h

omit s hs in
private theorem integral_model
    (μ : Measure (KernelTorus F ζ hζ C R P H U a)) [IsProbabilityMeasure μ]
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    ∃ (B : Set (KPCuspCharts.Horizontal F)) (hB : IsCompact B),
      letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
      ∃ (g : ℂ → C(B,ℂ)) (I : C(B,ℂ) →L[ℂ] ℂ),
        DifferentiableOn ℂ g V ∧ ∀ k s, s ∈ V →
          I (iteratedDerivWithin k g V s) =
            ∫ q : KernelTorus F ζ hζ C R P H U a,
              cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b ε ∂μ := by
  letI := (monodromy F ζ hζ C R P H U a).compact
  letI := kernel_borel F ζ hζ C R P H U a
  obtain ⟨B,hB,hrep⟩ := KPContinuation.ChamberModerateGrowth.compact_kernel_representatives
    F ζ hζ C R P H U a
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let π : C(B, KernelTorus F ζ hζ C R P H U a) :=
    ⟨fun x => QuotientAddGroup.mk x.val, QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hπ : Function.Surjective π := fun q => by
    obtain ⟨x,hx,he⟩ := hrep q
    exact ⟨⟨x,hx⟩,he⟩
  obtain ⟨I,hI⟩ := integral_extension μ π hπ
  let c : KPCuspCharts.Horizontal F → KPContActualChamberNormalSeries.G F ζ hζ :=
    fun x => cuspGroup F ζ hζ C R P H U a t x b ε
  have hc : Continuous c := by
    have harch : Continuous (fun x : KPCuspCharts.Horizontal F => KPCuspCharts.toArch F ((x,b),t)) :=
      (KPCuspCharts.toArch_contDiff F).continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hsec := (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp harch
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp hsec
    exact continuous_const.mul (hins.mul continuous_const)
  let A := c '' B
  have hA : IsCompact A := hB.image hc
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let cB : C(B,A) := ⟨fun x => ⟨c x.val, ⟨x.val,x.property,rfl⟩⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩
  let g : ℂ → C(B,ℂ) := fun z =>
    (KPContActualChamberNormalSeries.compactMixedJet F ζ hζ U ι f hι hf 0 [] A z).comp cB
  have hg : DifferentiableOn ℂ g V :=
    (ContinuousMap.compCLM ℂ ℂ cB).differentiable.comp_differentiableOn
      (KPContActualChamberNormalSeries.compactMixedJet_holomorphic
        F ζ hζ U ι f hι hf 0 [] A hA)
  have hval (z : ℂ) (hz : z ∈ V) (x : B) :
      g z x = cuspSheet F ζ hζ C R P H U ι f a 0 z t x.val b ε := by
    simp [g, KPContActualChamberNormalSeries.compactMixedJet, hz, cB, c,
      KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord,
      cuspSheet, jet]
  refine ⟨B,hB,g,I,hg,?_⟩
  intro k s hs
  let u : C(KernelTorus F ζ hζ C R P H U a,ℂ) :=
    ⟨fun q => cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b ε,
      jet_continuous F ζ hζ C R P H U ι hι f hf a k s hs t b ε⟩
  have he : iteratedDerivWithin k g V s = u.comp π := by
    ext x
    have hx := clm_jet (ContinuousMap.evalCLM ℂ x) g V
      KPChamberL2Defect.chamber_isOpen hg k s hs
    simp only [ContinuousMap.evalCLM_apply] at hx
    rw [← hx]
    rw [iteratedDerivWithin_congr (fun z hz => hval z hz x) hs,
      cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs]
    exact jet_representative F ζ hζ C R P H U ι hι f hf a k s hs t x.val
      (Quotient.out (π x)) b ε (Quotient.out_eq (π x)).symm
  rw [he]
  exact hI u

end CuspAnalytic

theorem cusp_fiber_integrable (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) :
    Integrable (fun z : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a =>
      cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out z) b ε) μ := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := CuspAnalytic.kernel_borel F ζ hζ C R P H U a
  exact (CuspAnalytic.jet_continuous F ζ hζ C R P H U ι hι f hf a k s hs t b ε).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem cusp_integral_commute (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) :
    iteratedDerivWithin k
      (fun z => ∫ q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
        cuspSheet F ζ hζ C R P H U ι f a 0 z t (Quotient.out q) b ε ∂μ) V s =
    ∫ q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
      cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b ε ∂μ := by
  obtain ⟨B,hB,g,I,hg,hI⟩ := CuspAnalytic.integral_model F ζ hζ C R P H U ι hι f hf a μ t b ε
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  calc
    _ = iteratedDerivWithin k (fun z => I (g z)) V s :=
      iteratedDerivWithin_congr (fun z hz => (hI 0 z hz).symm) hs
    _ = I (iteratedDerivWithin k g V s) :=
      CuspAnalytic.clm_jet I g V KPChamberL2Defect.chamber_isOpen hg k s hs
    _ = _ := hI k s hs

private theorem cusp_integral_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a))
    [IsProbabilityMeasure μ] (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    DifferentiableOn ℂ (fun z =>
      ∫ q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
        cuspSheet F ζ hζ C R P H U ι f a 0 z t (Quotient.out q) b ε ∂μ) V := by
  obtain ⟨B,hB,g,I,hg,hI⟩ := CuspAnalytic.integral_model F ζ hζ C R P H U ι hι f hf a μ t b ε
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  exact (I.differentiable.comp_differentiableOn hg).congr (fun z hz => (hI 0 z hz).symm)

 def projectionFunctional (a : Cusps F ζ hζ C R P H U)
    (q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a) :
    (rootsOfUnity 3 F → ℂ) →L[ℂ] ℂ := by
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  let l : (rootsOfUnity 3 F → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun e => (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a e).val q
      map_add' := fun x y => by
        rw [map_add]; rfl
      map_smul' := fun c x => by
        rw [map_smul]; rfl }
  exact l.toContinuousLinearMap

theorem cusp_projection_commute (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F)
    (q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a) :
    iteratedDerivWithin k
      (fun z => (cuspProjection F ζ hζ C R P H U ι f a μ 0 z t b).val q) V s =
        (cuspProjection F ζ hζ C R P H U ι f a μ k s t b).val q := by
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  let e : ℂ → rootsOfUnity 3 F → ℂ := fun z ε =>
    ∫ r : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
      cuspSheet F ζ hζ C R P H U ι f a 0 z t (Quotient.out r) b ε ∂μ
  have he : DifferentiableOn ℂ e V := by
    exact differentiableOn_pi.mpr (fun ε => cusp_integral_holomorphic F ζ hζ C R P H U ι f hι hf a μ t b ε)
  let L := projectionFunctional F ζ hζ C R P H U a q
  change iteratedDerivWithin k (fun z => L (e z)) V s = _
  rw [CuspAnalytic.clm_jet L e V KPChamberL2Defect.chamber_isOpen he k s hs]
  have hj : iteratedDerivWithin k e V s = fun ε =>
      ∫ r : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
        cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out r) b ε ∂μ := by
    funext ε
    have h := CuspAnalytic.clm_jet (ContinuousLinearMap.proj ε) e V
      KPChamberL2Defect.chamber_isOpen he k s hs
    simp only [ContinuousLinearMap.proj_apply] at h
    rw [← h]
    exact cusp_integral_commute F ζ hζ C R P H U ι f hι hf a μ k s hs t b ε
  rw [hj]
  rfl

structure Properties (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) : Prop where
  dimension_pos : 0 < d F
  spectral_polynomial : ∀ s ∈ V,
    lambda F s = (d F : ℂ) * (1 - (1 / 3 + 2 * s) ^ 2)
  spectral_derivatives : ∀ s ∈ V,
    lambdaJet F 0 s = lambda F s ∧
    lambdaJet F 1 s = -4 * (d F : ℂ) * (1 / 3 + 2 * s) ∧
    lambdaJet F 2 s = -8 * (d F : ℂ) ∧
    (∀ j : ℕ, 2 < j → lambdaJet F j s = 0)
  descent : ∀ k s, s ∈ V → ∀ g,
    (coveredJet F ζ hζ C R P H U ι f hι hf k s).val
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ (level F ζ hζ C R P H U)
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = jet F ζ hζ U ι f k s g
  smooth : ∀ k s, s ∈ V →
    KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ (level F ζ hζ C R P H U)
      R P H (lineJet F ζ hζ C R P H U ι f hι hf k s)
  frame_derivatives : ∀ k s, s ∈ V →
    ∀ (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
      (a : Frame F ζ hζ C R P H U i) (x : M F), x ∈ a.omega →
    iteratedDerivWithin k
      (fun z => frameJet F ζ hζ C R P H U ι f hι hf 0 z a x) V s =
        frameJet F ζ hζ C R P H U ι f hι hf k s a x
  casimir : ∀ k s, s ∈ V →
    ∀ (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
      (a : Frame F ζ hζ C R P H U i) (x : M F), x ∈ a.omega →
    HyperbolicChart.laplacian (d F)
      (frameJet F ζ hζ C R P H U ι f hι hf k s a) x =
    lambda F s * frameJet F ζ hζ C R P H U ι f hι hf k s a x +
      ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) * lambdaJet F j s *
        frameJet F ζ hζ C R P H U ι f hι hf (k - j) s a x
  spatial_commute : ∀ k s, s ∈ V →
    ∀ (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
      (a : Frame F ζ hζ C R P H U i)
      (J : Finset (List (Fin (d F) × Fin 3)))
      (c : List (Fin (d F) × Fin 3) → M F → ℂ),
      (∀ w ∈ J, ContDiffOn ℝ (⊤ : ℕ∞) (c w) a.omega) →
      ∀ x ∈ a.omega,
    iteratedDerivWithin k
      (fun z => spatialOperator F J c (frameJet F ζ hζ C R P H U ι f hι hf 0 z a) x) V s =
    spatialOperator F J c (frameJet F ζ hζ C R P H U ι f hι hf k s a) x
  right_commute : ∀ k (w : KPContActualChamberNormalSeries.Word F) s, s ∈ V → ∀ g,
    iteratedDerivWithin k
      (fun z => KPContActualChamberNormalSeries.rightWord F ζ hζ w
        (KPContActualChamberNormalSeries.E F ζ hζ U ι f z) g) V s =
      KPContActualChamberNormalSeries.rightWord F ζ hζ w (jet F ζ hζ U ι f k s) g
  cusp_restriction : ∀ (a : Cusps F ζ hζ C R P H U) k s, s ∈ V → ∀ t x b ε,
    iteratedDerivWithin k (fun z => cuspSheet F ζ hζ C R P H U ι f a 0 z t x b ε) V s =
      cuspSheet F ζ hζ C R P H U ι f a k s t x b ε
  cusp_integrable : ∀ (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a)),
    μ.IsAddHaarMeasure → IsProbabilityMeasure μ → ∀ k s, s ∈ V → ∀ t b ε,
    Integrable (fun z : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a =>
      cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out z) b ε) μ
  cusp_integral : ∀ (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a)),
    μ.IsAddHaarMeasure → IsProbabilityMeasure μ → ∀ k s, s ∈ V → ∀ t b ε,
    iteratedDerivWithin k
      (fun z => ∫ q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
        cuspSheet F ζ hζ C R P H U ι f a 0 z t (Quotient.out q) b ε ∂μ) V s =
    ∫ q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
      cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b ε ∂μ
  cusp_projection : ∀ (a : Cusps F ζ hζ C R P H U)
    (μ : Measure (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a)),
    μ.IsAddHaarMeasure → IsProbabilityMeasure μ → ∀ k s, s ∈ V → ∀ t b q,
    iteratedDerivWithin k
      (fun z => (cuspProjection F ζ hζ C R P H U ι f a μ 0 z t b).val q) V s =
        (cuspProjection F ζ hζ C R P H U ι f a μ k s t b).val q

end DedekindZetaZeroFree.KPContActualChamberCasimirJets

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_casimir_jets
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) :
    KPContActualChamberCasimirJets.Properties F ζ hζ C R P H U ι f hι hf := by
  refine ⟨KPContActualChamberCasimirJets.dimension_pos F ζ hζ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (KPContActualChamberCasimirJets.spectral_jets F s hs).1
  · intro s hs
    exact (KPContActualChamberCasimirJets.spectral_jets F s hs).2
  · intro k s hs g
    exact KPContActualChamberCasimirJets.coveredJet_projection F ζ hζ C R P H U ι f hι hf k s hs g
  · intro k s hs
    exact KPContActualChamberCasimirJets.lineJet_smooth F ζ hζ C R P H U ι f hι hf k s hs
  · intro k s hs i a x hx
    exact KPContActualChamberCasimirJets.frameJet_eq_derivative F ζ hζ C R P H U ι f hι hf k s hs a x hx
  · intro k s hs i a x hx
    exact KPContActualChamberCasimirJets.casimir_jets F ζ hζ C R P H U ι f hι hf k s hs a x hx
  · intro k s hs i a J c hc x hx
    exact KPContActualChamberCasimirJets.spatial_commute F ζ hζ C R P H U ι f hι hf k s hs a J c hc x hx
  · intro k w s hs g
    exact KPContActualChamberCasimirJets.rightWord_commute F ζ hζ U ι f hι hf k w s hs g
  · intro a k s hs t x b ε
    exact KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs t x b ε
  · intro a μ hHaar hProb k s hs t b ε
    letI := hHaar
    letI := hProb
    exact KPContActualChamberCasimirJets.cusp_fiber_integrable F ζ hζ C R P H U ι f hι hf a μ k s hs t b ε
  · intro a μ hHaar hProb k s hs t b ε
    letI := hHaar
    letI := hProb
    exact KPContActualChamberCasimirJets.cusp_integral_commute F ζ hζ C R P H U ι f hι hf a μ k s hs t b ε
  · intro a μ hHaar hProb k s hs t b q
    letI := hHaar
    letI := hProb
    exact KPContActualChamberCasimirJets.cusp_projection_commute F ζ hζ C R P H U ι f hι hf a μ k s hs t b q

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Convolution.GaussChartBumps
section






noncomputable section

namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

open MeasureTheory Filter Set Topology
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

variable (F : Type) [Field F] [NumberField F]

abbrev L := PGLComplex.AdelicSlicesRaw.ArchGroup F
abbrev X := KPGlobalTorusBorelTwistCompatibility.GroupArch F
abbrev D0 := KPGlobalTorusBorelTwistCompatibility.groupArchDomain F
abbrev G (ζ : F) (hζ : IsPrimitiveRoot ζ 12) := KPGlobalTorusFunctionData.G F ζ hζ
abbrev Y := NumberField.InfinitePlace F → PGLComplex.Coordinates

def e0 : X F := fun _ => ![0, 1, 0]

def ell (z : X F) : L F := fun w =>
  Matrix.ProjGenLinGroup.mk (KPLiteralChamber.leftMatrix (z w))

def affineDomain : Set (Y F) := {x | ∀ w, x w ∈ PGLComplex.affineSource}

def affineEll (x : Y F) : L F := fun w => PGLComplex.affinePoint (x w)

def gaussTarget : Set (L F) := {a | ∀ w, a w ∈ PGLComplex.affineTarget}

def toAffine (z : X F) : Y F := fun w =>
  PGLComplex.AffineHaarFrame.coordinatesCLE.symm
    ![(z w 1)⁻¹ + z w 0 * z w 2 - 1, z w 2, z w 0]

def fromAffine (x : Y F) : X F := fun w =>
  let t := PGLComplex.complexCoordinates (x w)
  ![t 2, (1 + t 0 - t 1 * t 2)⁻¹, t 1]

def gaussInverse (a : L F) : X F :=
  fromAffine F (fun w => PGLComplex.affineInverse (a w))

def KernelSmooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : L F → V) : Prop :=
  ∀ a : L F, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => f (ell F z * a)) (D0 F)

def AffineSmooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : L F → V) : Prop :=
  ∀ a : L F, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => f (a * affineEll F x)) (affineDomain F)

def rawBump (b : ContDiffBump (e0 F)) (a : L F) : ℝ :=
  if a ∈ gaussTarget F then b (gaussInverse F a) else 0

def eta (μ : Measure (L F)) (b : ContDiffBump (e0 F)) (a : L F) : ℝ :=
  rawBump F b a / ∫ y, rawBump F b y ∂μ

def BumpSequence (μ : Measure (L F))
    (b : ℕ → ContDiffBump (e0 F)) : Prop :=
  (∀ m, Metric.closedBall (e0 F) (b m).rOut ⊆ D0 F) ∧
  Tendsto (fun m => (b m).rOut) atTop (𝓝 0) ∧
  (∀ m, 0 < ∫ a, rawBump F (b m) a ∂μ) ∧
  (∀ m, Continuous (eta F μ (b m)) ∧ KernelSmooth F (eta F μ (b m)) ∧
    HasCompactSupport (eta F μ (b m)) ∧
    (∀ a, 0 ≤ eta F μ (b m) a) ∧ (∫ a, eta F μ (b m) a ∂μ) = 1) ∧
  (∀ O ∈ 𝓝 (1 : L F), ∀ᶠ m in atTop,
    tsupport (eta F μ (b m)) ⊆ O)

private theorem complex_coordinates_cle (x : PGLComplex.Coordinates) :
    PGLComplex.complexCoordinates x = PGLComplex.AffineHaarFrame.coordinatesCLE x := rfl

private theorem complex_toAffine (z : X F) (w : NumberField.InfinitePlace F) :
    PGLComplex.complexCoordinates (toAffine F z w) =
      ![(z w 1)⁻¹ + z w 0 * z w 2 - 1, z w 2, z w 0] := by
  rw [complex_coordinates_cle]
  exact PGLComplex.AffineHaarFrame.coordinatesCLE.apply_symm_apply _

private theorem delta_toAffine (z : X F) (w : NumberField.InfinitePlace F) :
    PGLComplex.delta (toAffine F z w) = (z w 1)⁻¹ := by
  rw [PGLComplex.delta, complex_toAffine]
  simp
  ring

theorem toAffine_mapsTo : MapsTo (toAffine F) (D0 F) (affineDomain F) := by
  intro z hz w
  change PGLComplex.delta (toAffine F z w) ≠ 0
  rw [delta_toAffine]
  exact inv_ne_zero (hz w)

private theorem fromAffine_mapsTo : MapsTo (fromAffine F) (affineDomain F) (D0 F) := by
  intro x hx w
  change (PGLComplex.delta (x w))⁻¹ ≠ 0
  exact inv_ne_zero (hx w)

private theorem fromAffine_toAffine (z : X F) : fromAffine F (toAffine F z) = z := by
  ext w i
  unfold fromAffine
  rw [complex_toAffine]
  fin_cases i <;> simp
  ring_nf
  simp

private theorem toAffine_fromAffine (x : Y F) : toAffine F (fromAffine F x) = x := by
  funext w
  apply PGLComplex.AffineHaarFrame.coordinatesCLE.injective
  rw [← complex_coordinates_cle, complex_toAffine, ← complex_coordinates_cle]
  unfold fromAffine
  ext i
  fin_cases i <;> simp
  ring

private theorem affinePoint_toAffine (z : X F) (hz : z ∈ D0 F)
    (w : NumberField.InfinitePlace F) :
    PGLComplex.affinePoint (toAffine F z w) =
      Matrix.ProjGenLinGroup.mk (KPLiteralChamber.leftMatrix (z w)) := by
  have hw : z w 1 ≠ 0 := hz w
  unfold PGLComplex.affinePoint
  rw [dif_pos (show PGLComplex.delta (toAffine F z w) ≠ 0 from toAffine_mapsTo F hz w)]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (z w 1) hw, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  rw [KPLiteralChamber.leftMatrix_val _ hw]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, PGLComplex.affineMatrix,
      complex_toAffine, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar]
  all_goals first | ring | skip
  all_goals rw [mul_inv_cancel₀ hw]

theorem affineEll_toAffine (z : X F) (hz : z ∈ D0 F) :
    affineEll F (toAffine F z) = ell F z := by
  funext w
  exact affinePoint_toAffine F z hz w

private theorem ell_mem_gaussTarget (z : X F) (hz : z ∈ D0 F) :
    ell F z ∈ gaussTarget F := by
  rw [← affineEll_toAffine F z hz]
  intro w
  rw [affineEll, ← PGLComplex.affineChart_apply _ (toAffine_mapsTo F hz w)]
  rw [← PGLComplex.affineChart_target]
  exact PGLComplex.affineChart.map_source (by rw [PGLComplex.affineChart_source]; exact toAffine_mapsTo F hz w)

private theorem gaussInverse_mapsTo : MapsTo (gaussInverse F) (gaussTarget F) (D0 F) := by
  intro a ha
  apply fromAffine_mapsTo F
  intro w
  change PGLComplex.affineInverse (a w) ∈ PGLComplex.affineSource
  rw [← PGLComplex.affineChart_symm_apply _ (ha w), ← PGLComplex.affineChart_source]
  apply PGLComplex.affineChart.symm.map_source
  change a w ∈ PGLComplex.affineChart.target
  rw [PGLComplex.affineChart_target]
  exact ha w

private theorem ell_gaussInverse (a : L F) (ha : a ∈ gaussTarget F) :
    ell F (gaussInverse F a) = a := by
  rw [← affineEll_toAffine F _ (gaussInverse_mapsTo F ha)]
  change affineEll F (toAffine F (fromAffine F _)) = a
  rw [toAffine_fromAffine]
  funext w
  change PGLComplex.affinePoint (PGLComplex.affineInverse (a w)) = a w
  have hs : PGLComplex.affineInverse (a w) ∈ PGLComplex.affineSource := by
    rw [← PGLComplex.affineChart_symm_apply _ (ha w), ← PGLComplex.affineChart_source]
    apply PGLComplex.affineChart.symm.map_source
    change a w ∈ PGLComplex.affineChart.target
    rw [PGLComplex.affineChart_target]
    exact ha w
  rw [← PGLComplex.affineChart_apply _ hs,
    ← PGLComplex.affineChart_symm_apply _ (ha w)]
  exact PGLComplex.affineChart.right_inv (by rw [PGLComplex.affineChart_target]; exact ha w)

private theorem e0_mem : e0 F ∈ D0 F := by
  intro w
  simp [e0]

private theorem ell_e0 : ell F (e0 F) = 1 := by
  funext w
  change Matrix.ProjGenLinGroup.mk (KPLiteralChamber.leftMatrix (e0 F w)) = 1
  have he : KPLiteralChamber.leftMatrix (e0 F w) = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    rw [KPLiteralChamber.leftMatrix_val _ (e0_mem F w)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e0]
  rw [he, map_one]

private theorem ell_insertion (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (z : X F) :
    KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (ell F z) := by
  exact KPLiteralChamber.left_insertion F ζ hζ z

theorem gauss_domain_open : IsOpen (D0 F) :=
  KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F

theorem toAffine_contDiff : ContDiffOn ℝ (⊤ : ℕ∞) (toAffine F) (D0 F) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro w
  unfold toAffine
  apply PGLComplex.AffineHaarFrame.coordinatesCLE.symm.contDiff.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp
  all_goals fun_prop (disch := exact hz w)

theorem fromAffine_contDiff :
    ContDiffOn ℝ (⊤ : ℕ∞) (fromAffine F) (affineDomain F) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro w
  unfold fromAffine
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp
  all_goals
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Y F => PGLComplex.complexCoordinates (x w)) :=
      PGLComplex.contDiff_complexCoordinates.comp (contDiff_apply ℝ (fun _ => PGLComplex.Coordinates) w)
    have hci (j : Fin 3) : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : Y F => PGLComplex.complexCoordinates (x w) j) x :=
      (contDiff_pi.mp hc j).contDiffAt
    fun_prop (disch := first | exact hx w | exact hci _)

def affineProductChart : OpenPartialHomeomorph (Y F) (L F) :=
  OpenPartialHomeomorph.pi (fun _ : NumberField.InfinitePlace F => PGLComplex.affineChart)

theorem affineProductChart_source :
    (affineProductChart F).source = affineDomain F := by
  ext x
  simp [affineProductChart, OpenPartialHomeomorph.pi, PartialEquiv.pi,
    affineDomain, Set.pi]

theorem affineProductChart_target :
    (affineProductChart F).target = gaussTarget F := by
  ext a
  simp [affineProductChart, OpenPartialHomeomorph.pi, PartialEquiv.pi,
    gaussTarget, Set.pi]

theorem affineProductChart_apply (x : Y F) (hx : x ∈ affineDomain F) :
    affineProductChart F x = affineEll F x := by
  funext w
  exact PGLComplex.affineChart_apply _ (hx w)

theorem affineProductChart_symm_apply (a : L F) (ha : a ∈ gaussTarget F) :
    (affineProductChart F).symm a = fun w => PGLComplex.affineInverse (a w) := by
  funext w
  exact PGLComplex.affineChart_symm_apply _ (ha w)

theorem affineDomain_open : IsOpen (affineDomain F) := by
  rw [← affineProductChart_source F]
  exact (affineProductChart F).open_source

theorem gaussTarget_open : IsOpen (gaussTarget F) := by
  rw [← affineProductChart_target F]
  exact (affineProductChart F).open_target

theorem affineTarget_one : (1 : L F) ∈ gaussTarget F := by
  intro w
  have h := PGLComplex.affineChart.map_source (show (0 : PGLComplex.Coordinates) ∈
    PGLComplex.affineChart.source by simp)
  simpa using h

 def affineTransition (l r : L F) (x : Y F) : Y F := fun w =>
  PGLComplex.affineTranslate (l w).out (r w).out (x w)

private theorem affineTransition_eq (l r : L F) (x : Y F) (hx : x ∈ affineDomain F) :
    affineTransition F l r x = fun w => PGLComplex.affineInverse ((l * affineEll F x * r) w) := by
  funext w
  rw [affineTransition, PGLComplex.affineTranslate_eq_inverse_translate _ _ _ (hx w)]
  change PGLComplex.affineInverse
    (Matrix.ProjGenLinGroup.mk (l w).out * PGLComplex.affinePoint (x w) *
      Matrix.ProjGenLinGroup.mk (r w).out) = _
  rw [show Matrix.ProjGenLinGroup.mk (l w).out = l w from Quotient.out_eq _,
    show Matrix.ProjGenLinGroup.mk (r w).out = r w from Quotient.out_eq _]
  rfl

private theorem affineTransition_contDiffAt (l r : L F) (x : Y F)
    (hx : x ∈ affineDomain F) (ht : l * affineEll F x * r ∈ gaussTarget F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (affineTransition F l r) x := by
  apply contDiffAt_pi.mpr
  intro w
  apply (PGLComplex.contDiffAt_affineTranslate (l w).out (r w).out (x w) ?_).comp
    x (contDiff_apply ℝ (fun _ => PGLComplex.Coordinates) w).contDiffAt
  rw [PGLComplex.affineTranslate_denominator _ _ _ (hx w)]
  rw [show Matrix.ProjGenLinGroup.mk (l w).out = l w from Quotient.out_eq _,
    show Matrix.ProjGenLinGroup.mk (r w).out = r w from Quotient.out_eq _]
  exact ht w

private theorem affineTransition_reconstruct (l r : L F) (x : Y F)
    (hx : x ∈ affineDomain F) (ht : l * affineEll F x * r ∈ gaussTarget F) :
    affineTransition F l r x ∈ affineDomain F ∧
      affineEll F (affineTransition F l r x) = l * affineEll F x * r := by
  rw [affineTransition_eq F l r x hx]
  have h := (affineProductChart F).map_target (show l * affineEll F x * r ∈
    (affineProductChart F).target by rwa [affineProductChart_target F])
  rw [affineProductChart_symm_apply F _ ht, affineProductChart_source F] at h
  refine ⟨h, ?_⟩
  rw [← affineProductChart_apply F _ h, ← affineProductChart_symm_apply F _ ht]
  exact (affineProductChart F).right_inv (by rwa [affineProductChart_target F])

theorem affineEll_continuousAt (x : Y F) (hx : x ∈ affineDomain F) :
    ContinuousAt (affineEll F) x := by
  have h : (affineProductChart F : Y F → L F) =ᶠ[𝓝 x] affineEll F := by
    filter_upwards [(affineDomain_open F).mem_nhds hx] with y hy
    exact affineProductChart_apply F y hy
  apply ContinuousAt.congr_of_eventuallyEq _ h.symm
  exact (affineProductChart F).continuousAt (by rwa [affineProductChart_source F])

private theorem affine_transition_near (l r : L F) (x : Y F)
    (hx : x ∈ affineDomain F) (ht : l * affineEll F x * r ∈ gaussTarget F) :
    ∀ᶠ y in 𝓝 x, y ∈ affineDomain F ∧
      affineTransition F l r y ∈ affineDomain F ∧
      affineEll F (affineTransition F l r y) = l * affineEll F y * r := by
  have hc : ContinuousAt (fun y => l * affineEll F y * r) x := by
    exact (continuousAt_const.mul (affineEll_continuousAt F x hx)).mul continuousAt_const
  have hn := hc.preimage_mem_nhds ((gaussTarget_open F).mem_nhds ht)
  filter_upwards [(affineDomain_open F).mem_nhds hx, hn] with y hy ht'
  exact ⟨hy, affineTransition_reconstruct F l r y hy ht'⟩

private theorem affine_left_right_smooth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : L F → V) :
    AffineSmooth F f ↔ ∀ a : L F, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => f (affineEll F x * a)) (affineDomain F) := by
  constructor
  · intro hf a x hx
    let k := affineEll F x * a
    let l := k⁻¹
    have ht : l * affineEll F x * a ∈ gaussTarget F := by
      convert affineTarget_one F using 1
      dsimp [l, k]
      group
    have htr := affineTransition_contDiffAt F l a x hx ht
    have hr := affineTransition_reconstruct F l a x hx ht
    have hs : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => f (k * affineEll F y)) (affineTransition F l a x) :=
      (hf k _ hr.1).contDiffAt ((affineDomain_open F).mem_nhds hr.1)
    apply ContDiffAt.contDiffWithinAt
    apply (hs.comp x htr).congr_of_eventuallyEq
    filter_upwards [affine_transition_near F l a x hx ht] with y hy
    change f (affineEll F y * a) = f (k * affineEll F (affineTransition F l a y))
    rw [hy.2.2]
    congr 1
    dsimp [l]
    group
  · intro hf a x hx
    let k := a * affineEll F x
    let r := k⁻¹
    have ht : a * affineEll F x * r ∈ gaussTarget F := by
      convert affineTarget_one F using 1
      dsimp [r, k]
      group
    have htr := affineTransition_contDiffAt F a r x hx ht
    have hr := affineTransition_reconstruct F a r x hx ht
    have hs : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => f (affineEll F y * k)) (affineTransition F a r x) :=
      (hf k _ hr.1).contDiffAt ((affineDomain_open F).mem_nhds hr.1)
    apply ContDiffAt.contDiffWithinAt
    apply (hs.comp x htr).congr_of_eventuallyEq
    filter_upwards [affine_transition_near F a r x hx ht] with y hy
    change f (a * affineEll F y) = f (affineEll F (affineTransition F a r y) * k)
    rw [hy.2.2]
    congr 1
    dsimp [r]
    group

 def coordinateHomeomorph
    (hmap : MapsTo (toAffine F) (D0 F) (affineDomain F))
    (hback : MapsTo (fromAffine F) (affineDomain F) (D0 F))
    (hleft : ∀ z ∈ D0 F, fromAffine F (toAffine F z) = z)
    (hright : ∀ x ∈ affineDomain F, toAffine F (fromAffine F x) = x) :
    OpenPartialHomeomorph (X F) (Y F) where
  toFun := toAffine F
  invFun := fromAffine F
  source := D0 F
  target := affineDomain F
  map_source' := hmap
  map_target' := hback
  left_inv' := hleft
  right_inv' := hright
  open_source := gauss_domain_open F
  open_target := affineDomain_open F
  continuousOn_toFun := (toAffine_contDiff F).continuousOn
  continuousOn_invFun := (fromAffine_contDiff F).continuousOn

private theorem gauss_homeomorph_of_coordinate_algebra
    (hmap : MapsTo (toAffine F) (D0 F) (affineDomain F))
    (hback : MapsTo (fromAffine F) (affineDomain F) (D0 F))
    (hleft : ∀ z ∈ D0 F, fromAffine F (toAffine F z) = z)
    (hright : ∀ x ∈ affineDomain F, toAffine F (fromAffine F x) = x)
    (hell : ∀ z ∈ D0 F, affineEll F (toAffine F z) = ell F z) :
    ∃ C : OpenPartialHomeomorph (X F) (L F),
      C.source = D0 F ∧ C.target = gaussTarget F ∧
      (∀ z ∈ D0 F, C z = ell F z) ∧
      (∀ a ∈ gaussTarget F, C.symm a = gaussInverse F a) := by
  let c := coordinateHomeomorph F hmap hback hleft hright
  let C := c.trans (affineProductChart F)
  have hsrc : C.source = D0 F := by
    ext z
    change (z ∈ D0 F ∧ toAffine F z ∈ (affineProductChart F).source) ↔ z ∈ D0 F
    rw [affineProductChart_source F]
    exact ⟨And.left, fun hz => ⟨hz, hmap hz⟩⟩
  have htar : C.target = gaussTarget F := by
    ext a
    change (a ∈ (affineProductChart F).target ∧
      (affineProductChart F).symm a ∈ affineDomain F) ↔ a ∈ gaussTarget F
    rw [affineProductChart_target F]
    exact ⟨And.left, fun ha => ⟨ha, by
      simpa only [affineProductChart_source F] using
        (affineProductChart F).map_target (by rwa [affineProductChart_target F])⟩⟩
  refine ⟨C, hsrc, htar, ?_, ?_⟩
  · intro z hz
    change affineProductChart F (toAffine F z) = ell F z
    rw [affineProductChart_apply F _ (hmap hz), hell z hz]
  · intro a ha
    change fromAffine F ((affineProductChart F).symm a) = gaussInverse F a
    rw [affineProductChart_symm_apply F a ha]
    rfl

private theorem smooth_bridge_of_coordinate_algebra
    (hmap : MapsTo (toAffine F) (D0 F) (affineDomain F))
    (hback : MapsTo (fromAffine F) (affineDomain F) (D0 F))
    (hright : ∀ x ∈ affineDomain F, toAffine F (fromAffine F x) = x)
    (hell : ∀ z ∈ D0 F, affineEll F (toAffine F z) = ell F z)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : L F → V) :
    KernelSmooth F f ↔ AffineSmooth F f := by
  rw [affine_left_right_smooth F f]
  constructor
  · intro hf a
    have hs := (hf a).comp (fromAffine_contDiff F) hback
    apply hs.congr
    intro x hx
    change f (affineEll F x * a) = f (ell F (fromAffine F x) * a)
    rw [← hell _ (hback hx), hright x hx]
  · intro hf a
    have hs := (hf a).comp (toAffine_contDiff F) hmap
    apply hs.congr
    intro z hz
    change f (ell F z * a) = f (affineEll F (toAffine F z) * a)
    rw [hell z hz]

private theorem gaussInverse_affine_contDiffAt (a : L F) (x : Y F)
    (hx : x ∈ affineDomain F) (ht : a * affineEll F x ∈ gaussTarget F) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => gaussInverse F (a * affineEll F y)) x := by
  have ht' : a * affineEll F x * 1 ∈ gaussTarget F := by simpa using ht
  have htr := affineTransition_contDiffAt F a 1 x hx ht'
  have hr := affineTransition_reconstruct F a 1 x hx ht'
  have hs := (fromAffine_contDiff F _ hr.1).contDiffAt
    ((affineDomain_open F).mem_nhds hr.1)
  apply (hs.comp x htr).congr_of_eventuallyEq
  filter_upwards [(affineDomain_open F).mem_nhds hx] with y hy
  change gaussInverse F (a * affineEll F y) = fromAffine F (affineTransition F a 1 y)
  rw [affineTransition_eq F a 1 y hy]
  simp only [mul_one, gaussInverse]

private theorem ell_continuousAt_of_coordinate_algebra
    (hmap : MapsTo (toAffine F) (D0 F) (affineDomain F))
    (hell : ∀ z ∈ D0 F, affineEll F (toAffine F z) = ell F z)
    (z : X F) (hz : z ∈ D0 F) : ContinuousAt (ell F) z := by
  have hc := (affineEll_continuousAt F _ (hmap hz)).comp
    ((toAffine_contDiff F z hz).contDiffAt ((gauss_domain_open F).mem_nhds hz)).continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(gauss_domain_open F).mem_nhds hz] with y hy
  exact (hell y hy).symm

theorem actualSmoothBridge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : L F → V) : KernelSmooth F f ↔ AffineSmooth F f :=
  smooth_bridge_of_coordinate_algebra F (toAffine_mapsTo F) (fromAffine_mapsTo F)
    (fun x _ => toAffine_fromAffine F x) (affineEll_toAffine F) f

private theorem actualEll_continuousAt (z : X F) (hz : z ∈ D0 F) :
    ContinuousAt (ell F) z :=
  ell_continuousAt_of_coordinate_algebra F (toAffine_mapsTo F) (affineEll_toAffine F) z hz

 instance arch_t2 : T2Space (L F) := by
  letI : ChartedSpace PGLComplex.Coordinates PGLComplex.Group := PGLComplex.affineChartedSpace
  letI : T1Space PGLComplex.Group := ChartedSpace.t1Space PGLComplex.Coordinates PGLComplex.Group
  letI : T2Space PGLComplex.Group := inferInstance
  change T2Space (NumberField.InfinitePlace F → PGLComplex.Group)
  exact @Pi.t2Space (NumberField.InfinitePlace F) (fun _ => PGLComplex.Group)
    (fun _ => inferInstance) (fun _ => inferInstance)

private theorem ell_continuousOn : ContinuousOn (ell F) (D0 F) := by
  intro z hz
  exact (ell_continuousAt_of_coordinate_algebra F (toAffine_mapsTo F)
    (affineEll_toAffine F) z hz).continuousWithinAt

private theorem rawBump_support_subset (b : ContDiffBump (e0 F)) :
    Function.support (rawBump F b) ⊆ ell F '' Metric.closedBall (e0 F) b.rOut := by
  intro a ha
  have ht : a ∈ gaussTarget F := by
    by_contra h
    exact ha (by simp [rawBump, h])
  have hb : b (gaussInverse F a) ≠ 0 := by simpa [rawBump, ht] using ha
  have hball : gaussInverse F a ∈ Metric.closedBall (e0 F) b.rOut := by
    apply Metric.ball_subset_closedBall
    rw [← b.support_eq]
    exact hb
  exact ⟨gaussInverse F a, hball, ell_gaussInverse F a ht⟩

private theorem rawBump_image_compact (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) :
    IsCompact (ell F '' Metric.closedBall (e0 F) b.rOut) :=
  (isCompact_closedBall (e0 F) b.rOut).image_of_continuousOn ((ell_continuousOn F).mono hb)

private theorem rawBump_tsupport_subset (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) :
    tsupport (rawBump F b) ⊆ ell F '' Metric.closedBall (e0 F) b.rOut :=
  (rawBump_image_compact F b hb).isClosed.closure_subset_iff.mpr
    (rawBump_support_subset F b)

private theorem rawBump_compact (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) :
    HasCompactSupport (rawBump F b) :=
  (rawBump_image_compact F b hb).of_isClosed_subset (isClosed_tsupport _)
    (rawBump_tsupport_subset F b hb)

private theorem rawBump_zero_near (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) (a : L F)
    (ha : a ∉ ell F '' Metric.closedBall (e0 F) b.rOut) :
    rawBump F b =ᶠ[𝓝 a] 0 := by
  filter_upwards [(rawBump_image_compact F b hb).isClosed.compl_mem_nhds ha] with y hy
  exact Function.notMem_support.mp (fun hs => hy (rawBump_support_subset F b hs))

private theorem rawBump_affine_smooth (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) : AffineSmooth F (rawBump F b) := by
  intro a x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases ht : a * affineEll F x ∈ gaussTarget F
  · have hd := b.contDiff.contDiffAt.comp x (gaussInverse_affine_contDiffAt F a x hx ht)
    apply hd.congr_of_eventuallyEq
    have hc : ContinuousAt (fun y => a * affineEll F y) x :=
      continuousAt_const.mul (affineEll_continuousAt F x hx)
    filter_upwards [hc.preimage_mem_nhds ((gaussTarget_open F).mem_nhds ht)] with y hy
    change (if a * affineEll F y ∈ gaussTarget F then b (gaussInverse F (a * affineEll F y)) else 0) = _
    change a * affineEll F y ∈ gaussTarget F at hy
    rw [if_pos hy]
    rfl
  · have hn : a * affineEll F x ∉ ell F '' Metric.closedBall (e0 F) b.rOut := by
      rintro ⟨z, hz, he⟩
      exact ht (he ▸ ell_mem_gaussTarget F z (hb hz))
    have hc : ContinuousAt (fun y => a * affineEll F y) x :=
      continuousAt_const.mul (affineEll_continuousAt F x hx)
    exact contDiffAt_const.congr_of_eventuallyEq
      ((rawBump_zero_near F b hb _ hn).comp_tendsto hc)

private theorem rawBump_continuous (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) : Continuous (rawBump F b) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : a ∈ gaussTarget F
  · have hc : ContinuousAt (gaussInverse F) a := by
      have ht : a ∈ (affineProductChart F).target := by rwa [affineProductChart_target F]
      have hs := (affineProductChart F).map_target ht
      rw [affineProductChart_source F] at hs
      have hd := ((fromAffine_contDiff F _ hs).contDiffAt
        ((affineDomain_open F).mem_nhds hs)).continuousAt
      have hi := (affineProductChart F).symm.continuousAt ht
      apply (hd.comp hi).congr_of_eventuallyEq
      filter_upwards [(gaussTarget_open F).mem_nhds ha] with y hy
      change gaussInverse F y = fromAffine F ((affineProductChart F).symm y)
      rw [affineProductChart_symm_apply F y hy]
      rfl
    apply (b.continuous.continuousAt.comp hc).congr_of_eventuallyEq
    filter_upwards [(gaussTarget_open F).mem_nhds ha] with y hy
    simp [rawBump, hy]
  · have hn : a ∉ ell F '' Metric.closedBall (e0 F) b.rOut := by
      rintro ⟨z, hz, he⟩
      exact ha (he ▸ ell_mem_gaussTarget F z (hb hz))
    exact continuousAt_const.congr (rawBump_zero_near F b hb a hn).symm

private theorem rawBump_kernel_smooth (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) : KernelSmooth F (rawBump F b) :=
  (smooth_bridge_of_coordinate_algebra F (toAffine_mapsTo F) (fromAffine_mapsTo F)
    (fun x _ => toAffine_fromAffine F x) (affineEll_toAffine F) _).mpr
    (rawBump_affine_smooth F b hb)

private theorem closedBall_subset_D0 (r : ℝ) (hr : r < 1) :
    Metric.closedBall (e0 F) r ⊆ D0 F := by
  intro z hz w
  have hz' : dist z (e0 F) ≤ r := by simpa [Metric.mem_closedBall] using hz
  have h1 : dist (z w) ((e0 F) w) ≤ r := le_trans (dist_le_pi_dist z (e0 F) w) hz'
  have h2 : dist ((z w) 1) (((e0 F) w) 1) ≤ r :=
    le_trans (dist_le_pi_dist (z w) ((e0 F) w) 1) h1
  have h3 : ((e0 F) w) 1 = (1 : ℂ) := by simp [e0]
  rw [h3] at h2
  intro hzero
  rw [hzero] at h2
  simp [dist_eq_norm] at h2
  linarith

 def bumpB (m : ℕ) : ContDiffBump (e0 F) :=
  { rIn := 1/(2*((m:ℝ)+2))
    rOut := 1/((m:ℝ)+2)
    rIn_pos := by positivity
    rIn_lt_rOut := by
      have h : (0:ℝ) < (m:ℝ)+2 := by positivity
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith) }

private theorem bumpB_support (m : ℕ) :
    Metric.closedBall (e0 F) (bumpB F m).rOut ⊆ D0 F := by
  apply closedBall_subset_D0
  simp only [bumpB]
  have hpos : (0:ℝ) < (m:ℝ)+2 := by positivity
  rw [div_lt_one hpos]
  linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))]

private theorem bumpB_tendsto :
    Tendsto (fun m => (bumpB F m).rOut) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h2 : Tendsto (fun n : ℕ => ((n:ℕ)+2 : ℕ)) atTop atTop :=
    tendsto_add_atTop_nat 2
  have := h.comp h2
  simp only [bumpB]
  simpa [Function.comp_def, Nat.cast_add] using this

private theorem rawBump_nonneg (b : ContDiffBump (e0 F)) (a : L F) :
    0 ≤ rawBump F b a := by
  unfold rawBump
  split
  · exact b.nonneg
  · exact le_refl 0

private theorem eta_nonneg (μ : Measure (L F)) (b : ContDiffBump (e0 F))
    (hpos : 0 < ∫ y, rawBump F b y ∂μ) (a : L F) : 0 ≤ eta F μ b a := by
  have hden : 0 ≤ (∫ y, rawBump F b y ∂μ)⁻¹ := inv_nonneg.mpr hpos.le
  simp only [eta, div_eq_mul_inv]
  exact mul_nonneg (rawBump_nonneg F b a) hden

private theorem eta_integral_eq_one (μ : Measure (L F)) (b : ContDiffBump (e0 F))
    (hne : ∫ y, rawBump F b y ∂μ ≠ 0) : ∫ a, eta F μ b a ∂μ = 1 := by
  have h1 : ∫ a, eta F μ b a ∂μ =
      (∫ a, rawBump F b a ∂μ) / (∫ a, rawBump F b a ∂μ) := by
    simp only [eta]
    exact MeasureTheory.integral_div _ _
  rw [h1, div_self hne]

private theorem eta_eq (μ : Measure (L F)) (b : ContDiffBump (e0 F)) :
    eta F μ b = fun a => rawBump F b a * (∫ y, rawBump F b y ∂μ)⁻¹ := by
  funext a
  simp only [eta, div_eq_mul_inv]

private theorem continuous_eta (μ : Measure (L F)) (b : ContDiffBump (e0 F))
    (hc : Continuous (rawBump F b)) : Continuous (eta F μ b) := by
  rw [eta_eq F μ b]
  exact hc.mul continuous_const

private theorem hasCompactSupport_eta (μ : Measure (L F)) (b : ContDiffBump (e0 F))
    (hc : HasCompactSupport (rawBump F b)) : HasCompactSupport (eta F μ b) := by
  rw [eta_eq F μ b]
  exact hc.mul_right

private theorem kernelSmooth_eta (μ : Measure (L F)) (b : ContDiffBump (e0 F))
    (hc : KernelSmooth F (rawBump F b)) : KernelSmooth F (eta F μ b) := by
  rw [eta_eq F μ b]
  intro a
  exact (hc a).smul_const _

private theorem one_mem_gaussTarget : (1 : L F) ∈ gaussTarget F := by
  intro w
  have h := PGLComplex.affineChart.map_source
    (show (0 : PGLComplex.Coordinates) ∈ PGLComplex.affineChart.source by simp)
  simpa [gaussTarget] using h

private theorem affineInverse_one : PGLComplex.affineInverse (1 : PGLComplex.Group) = 0 := by
  have h1 : (1 : PGLComplex.Group) ∈ PGLComplex.affineTarget := by
    have h := PGLComplex.affineChart.map_source
      (show (0 : PGLComplex.Coordinates) ∈ PGLComplex.affineChart.source by simp)
    simpa using h
  rw [← PGLComplex.affineChart_symm_apply 1 h1, ← PGLComplex.affineChart_zero]
  exact PGLComplex.affineChart.left_inv (x := 0) (by simp)

private theorem fromAffine_zero : fromAffine F (0 : Y F) = e0 F := by
  funext w i
  fin_cases i <;> simp [fromAffine, e0, PGLComplex.complexCoordinates, Complex.ext_iff]

private theorem rawBump_one (b : ContDiffBump (e0 F)) : rawBump F b 1 = 1 := by
  rw [rawBump, if_pos (one_mem_gaussTarget F)]
  have hg : gaussInverse F (1 : L F) = e0 F := by
    simp only [gaussInverse]
    rw [show (fun w : NumberField.InfinitePlace F => PGLComplex.affineInverse ((1 : L F) w)) =
        (0 : Y F) from by funext w; exact affineInverse_one]
    exact fromAffine_zero F
  rw [hg]
  exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)

private theorem rawBump_integral_pos (μ : Measure (L F)) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ]
    (b : ContDiffBump (e0 F)) (hc : Continuous (rawBump F b))
    (hcomp : HasCompactSupport (rawBump F b)) : 0 < ∫ a, rawBump F b a ∂μ :=
  hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp
    (fun a => rawBump_nonneg F b a) (by rw [rawBump_one F b]; norm_num)

private theorem eta_tsupport_subset (μ : Measure (L F)) (b : ContDiffBump (e0 F))
    (hb : Metric.closedBall (e0 F) b.rOut ⊆ D0 F) :
    tsupport (eta F μ b) ⊆ ell F '' Metric.closedBall (e0 F) b.rOut := by
  rw [eta_eq F μ b]
  exact tsupport_mul_subset_left.trans (rawBump_tsupport_subset F b hb)

private theorem bumpB_shrinking (μ : Measure (L F)) :
    ∀ O ∈ 𝓝 (1 : L F), ∀ᶠ m in atTop, tsupport (eta F μ (bumpB F m)) ⊆ O := by
  intro O hO
  have hc := actualEll_continuousAt F (e0 F) (e0_mem F)
  have hn : ell F ⁻¹' O ∈ 𝓝 (e0 F) :=
    hc.preimage_mem_nhds (by simpa only [ell_e0 F] using hO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hr : ∀ᶠ m in atTop, (bumpB F m).rOut < ε :=
    (bumpB_tendsto F).eventually (gt_mem_nhds hε)
  filter_upwards [hr] with m hm
  intro a ha
  obtain ⟨z, hz, rfl⟩ := eta_tsupport_subset F μ (bumpB F m) (bumpB_support F m) ha
  apply hball
  exact lt_of_le_of_lt hz hm

theorem actual_chart_bridge_and_normalized_bumps
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μL : Measure (L F)) [μL.IsHaarMeasure] :
  IsOpen (D0 F) ∧ e0 F ∈ D0 F ∧ ell F (e0 F) = 1 ∧
  (∀ z : X F, KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z =
    PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (ell F z)) ∧
  (∃ C : OpenPartialHomeomorph (X F) (L F),
    C.source = D0 F ∧ C.target = gaussTarget F ∧
    (∀ z ∈ D0 F, C z = ell F z) ∧
    (∀ a ∈ gaussTarget F, C.symm a = gaussInverse F a)) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) (toAffine F) (D0 F) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) (fromAffine F) (affineDomain F) ∧
  Set.MapsTo (toAffine F) (D0 F) (affineDomain F) ∧
  Set.MapsTo (fromAffine F) (affineDomain F) (D0 F) ∧
  (∀ z ∈ D0 F, fromAffine F (toAffine F z) = z ∧
    affineEll F (toAffine F z) = ell F z) ∧
  (∀ x ∈ affineDomain F, toAffine F (fromAffine F x) = x) ∧
  (∀ f : L F → ℝ, KernelSmooth F f ↔ AffineSmooth F f) ∧
  (∀ f : L F → ℂ, KernelSmooth F f ↔ AffineSmooth F f) ∧
  ∃ b : ℕ → ContDiffBump (e0 F), BumpSequence F μL b := by
  refine ⟨gauss_domain_open F, e0_mem F, ell_e0 F, ell_insertion F ζ hζ, ?_,
    toAffine_contDiff F, fromAffine_contDiff F, toAffine_mapsTo F, fromAffine_mapsTo F,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact gauss_homeomorph_of_coordinate_algebra F (toAffine_mapsTo F)
      (fromAffine_mapsTo F) (fun z _ => fromAffine_toAffine F z)
      (fun x _ => toAffine_fromAffine F x) (affineEll_toAffine F)
  · exact fun z hz => ⟨fromAffine_toAffine F z, affineEll_toAffine F z hz⟩
  · exact fun x _ => toAffine_fromAffine F x
  · exact fun f => smooth_bridge_of_coordinate_algebra F (toAffine_mapsTo F)
      (fromAffine_mapsTo F) (fun x _ => toAffine_fromAffine F x) (affineEll_toAffine F) f
  · exact fun f => smooth_bridge_of_coordinate_algebra F (toAffine_mapsTo F)
      (fromAffine_mapsTo F) (fun x _ => toAffine_fromAffine F x) (affineEll_toAffine F) f
  · refine ⟨bumpB F, bumpB_support F, bumpB_tendsto F, ?_, ?_, bumpB_shrinking F μL⟩
    · intro m
      exact rawBump_integral_pos F μL (bumpB F m)
        (rawBump_continuous F _ (bumpB_support F m))
        (rawBump_compact F _ (bumpB_support F m))
    · intro m
      have hc := rawBump_continuous F (bumpB F m) (bumpB_support F m)
      have hs := rawBump_kernel_smooth F (bumpB F m) (bumpB_support F m)
      have hk := rawBump_compact F (bumpB F m) (bumpB_support F m)
      have hp := rawBump_integral_pos F μL (bumpB F m) hc hk
      exact ⟨continuous_eta F μL _ hc, kernelSmooth_eta F μL _ hs,
        hasCompactSupport_eta F μL _ hk, eta_nonneg F μL _ hp,
        eta_integral_eq_one F μL _ hp.ne'⟩

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactAverages.TaylorJets
section






section

noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.CompactJets
open MeasureTheory Set Filter Topology

 theorem hasFDerivAt_average_general
    {H E K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (s : Set H) (hs : IsOpen s)
    (f : H → K → E) (f' : H → K → H →L[ℝ] E)
    (hf : ContinuousOn f.uncurry (s ×ˢ univ))
    (hf' : ContinuousOn f'.uncurry (s ×ˢ univ))
    (hd : ∀ x ∈ s, ∀ k, HasFDerivAt (fun y => f y k) (f' x k) x)
    (x : H) (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ k, f y k ∂μ) (∫ k, f' x k ∂μ) x := by
  obtain ⟨t, ht, htn, hts⟩ := exists_compact_subset hs hx
  obtain ⟨M, hM⟩ := (ht.prod isCompact_univ).bddAbove_image
    ((hf'.mono (prod_mono hts Subset.rfl)).norm)
  have hslice (y : H) (hy : y ∈ s) : Continuous (f y) := by
    rw [← continuousOn_univ]
    exact hf.comp (show ContinuousOn (fun k : K => (y, k)) univ from
      (continuous_const.prodMk continuous_id).continuousOn) (by intro k hk; exact ⟨hy, hk⟩)
  have hslice' : Continuous (f' x) := by
    rw [← continuousOn_univ]
    exact hf'.comp (show ContinuousOn (fun k : K => (x, k)) univ from
      (continuous_const.prodMk continuous_id).continuousOn) (by intro k hk; exact ⟨hx, hk⟩)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := f) (F' := f') (bound := fun _ => M) (mem_interior_iff_mem_nhds.mp htn)
  · filter_upwards [hs.mem_nhds hx] with y hy
    exact ((hslice y hy).stronglyMeasurable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  · exact (hslice x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (hslice'.stronglyMeasurable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  · filter_upwards with k
    intro y hy
    exact hM (mem_image_of_mem _ (show (y, k) ∈ t ×ˢ univ from ⟨hy, mem_univ k⟩))
  · exact integrable_const M
  · filter_upwards with k
    intro y hy
    exact hd y (hts hy) k

set_option backward.isDefEq.respectTransparency false in

theorem contDiffOn_average_of_taylor
    {H E K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (s : Set H) (hs : IsOpen s) (f : H → K → E)
    (p : H → K → FormalMultilinearSeries ℝ H E)
    (hp : ∀ k, HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x => f x k) (fun x => p x k) s)
    (hc : ∀ m, ContinuousOn (fun q : H × K => p q.1 q.2 m) (s ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ k, f x k ∂μ) s := by
  let q : H → FormalMultilinearSeries ℝ H E := fun x m => ∫ k, p x k m ∂μ
  apply HasFTaylorSeriesUpToOn.contDiffOn (f' := q)
  constructor
  · intro x hx
    have hc0 : Continuous (fun k => p x k 0) := by
      rw [← continuousOn_univ]
      exact (hc 0).comp (show ContinuousOn (fun k : K => (x, k)) univ from
        (continuous_const.prodMk continuous_id).continuousOn) (by intro k hk; exact ⟨hx, hk⟩)
    have hi := hc0.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    change (∫ k, p x k 0 ∂μ) 0 = _
    rw [ContinuousMultilinearMap.integral_apply hi]
    apply integral_congr_ae
    filter_upwards with k
    exact (hp k).zero_eq x hx
  · intro m hm x hx
    letI : NormedAddCommGroup (H [×m]→L[ℝ] E) := ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedAddCommGroup (H [×m+1]→L[ℝ] E) := ContinuousMultilinearMap.normedAddCommGroup
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => H) E
    have hd : ∀ y ∈ s, ∀ k, HasFDerivAt (fun z => p z k m)
        (p y k (m + 1)).curryLeft y := by
      intro y hy k
      exact ((hp k).fderivWithin m hm y hy).hasFDerivAt (hs.mem_nhds hy)
    have hc' : ContinuousOn (fun z : H × K => (p z.1 z.2 (m + 1)).curryLeft)
        (s ×ˢ univ) := L.continuous.comp_continuousOn (hc (m + 1))
    have h := hasFDerivAt_average_general μ s hs (fun y k => p y k m)
      (fun y k => (p y k (m + 1)).curryLeft) (hc m) hc' hd x hx
    have he : (∫ k, (p x k (m + 1)).curryLeft ∂μ) =
        (∫ k, p x k (m + 1) ∂μ).curryLeft := by
      have hcp : Continuous (fun k => p x k (m + 1)) := by
        rw [← continuousOn_univ]
        exact (hc (m + 1)).comp (show ContinuousOn (fun k : K => (x, k)) univ from
          (continuous_const.prodMk continuous_id).continuousOn)
          (by intro k hk; exact ⟨hx, hk⟩)
      have hi := hcp.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
      let L' : (H [×m+1]→L[ℝ] E) ≃L[ℝ] (H →L[ℝ] H [×m]→L[ℝ] E) :=
        L.toContinuousLinearEquiv
      exact ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (E := H [×m+1]→L[ℝ] E) (F := H →L[ℝ] H [×m]→L[ℝ] E)
        L' (φ := fun k => p x k (m + 1))
    rw [he] at h
    exact h.hasFDerivWithinAt
  · intro m _
    exact continuousOn_integral_of_compact_support isCompact_univ (hc m) (by simp)

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.CompactJets

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel
open MeasureTheory Set Filter Topology
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

theorem joint_spatial_jets_on
    {P E V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Set (P × E)) (hW : IsOpen W) (f : P × E → V)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : P × E => iteratedFDeriv ℝ n (fun x => f (p.1, x)) p.2) W := by
  induction n with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  | succ n ih =>
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    have hi : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : P × E => iteratedFDeriv ℝ n (fun x => f (q.1, x)) q.2) p :=
      ih.contDiffAt (hW.mem_nhds hp)
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : P × E =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun x => f (q.1, x))) q.2) p := by
      exact (hi.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
        contDiffAt_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    convert (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p hd using 1
    rfl

open _root_.DedekindZetaZeroFree.PGLComplex renaming target_mk → target_mk

variable (F : Type) [Field F] [NumberField F]

abbrev Mat := NumberField.InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ

local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

local instance : SeminormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SeminormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℂ))

local instance : @NormedSpace ℝ (Mat F) _
    (inferInstance : NormedAddCommGroup (Mat F)).toSeminormedAddCommGroup :=
  inferInstanceAs (NormedSpace ℝ (NumberField.InfinitePlace F → Fin 2 → Fin 2 → ℂ))

def matrixClass (M : Mat F) : L F := fun w =>
  Matrix.ProjGenLinGroup.mk (if h : (M w).det ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero (M w) h else 1)

def matrixDomain : Set (Mat F) := {M | ∀ w, (M w).det ≠ 0}

theorem matrixDomain_open : IsOpen (matrixDomain F) := by
  have he : matrixDomain F = ⋂ w, {M : Mat F | (M w).det ≠ 0} := by
    ext M
    simp [matrixDomain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro w
  exact isOpen_ne_fun ((continuous_apply w).matrix_det) continuous_const

open scoped Matrix.Norms.Operator in
private theorem matrixClass_continuousAt (M : Mat F) (hM : M ∈ matrixDomain F) :
    ContinuousAt (matrixClass F) M := by
  apply continuousAt_pi.mpr
  intro w
  apply (QuotientGroup.continuous_mk).continuousAt.comp
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ)
      (inferInstance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ)).toUniformSpace := by
    change CompleteSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  apply (Units.isOpenEmbedding_val (R := Matrix (Fin 2) (Fin 2) ℂ)).isEmbedding.isInducing.continuousAt_iff.mpr
  apply ContinuousAt.congr_of_eventuallyEq (continuous_apply w).continuousAt
  filter_upwards [(matrixDomain_open F).mem_nhds hM] with N hN
  simp [matrixClass, hN w, Matrix.GeneralLinearGroup.mkOfDetNeZero, Function.comp_def]

 def translatedMatrix (p : (Mat F × Mat F) × Y F) : Mat F := fun w =>
  p.1.1 w * PGLComplex.affineMatrix (p.2 w) * p.1.2 w

private theorem translatedMatrix_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (translatedMatrix F) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have hc (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Mat F × Mat F) × Y F => PGLComplex.affineMatrix (p.2 w) i j) :=
    ((contDiff_pi.mp (contDiff_pi.mp PGLComplex.contDiff_affineMatrix i) j).comp
      ((contDiff_apply ℝ (fun _ => PGLComplex.Coordinates) w).comp contDiff_snd))
  simp only [translatedMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop (disch := exact hc _ _)

private theorem translatedMatrix_class (l r : Mat F) (hl : l ∈ matrixDomain F)
    (hr : r ∈ matrixDomain F) (x : Y F) (hx : x ∈ affineDomain F) :
    matrixClass F (translatedMatrix F ((l,r),x)) =
      matrixClass F l * affineEll F x * matrixClass F r := by
  change (∀ w, (l w).det ≠ 0) at hl
  change (∀ w, (r w).det ≠ 0) at hr
  change (∀ w, PGLComplex.delta (x w) ≠ 0) at hx
  funext w
  have hd : (translatedMatrix F ((l,r),x) w).det ≠ 0 := by
    simp only [translatedMatrix, Matrix.det_mul, PGLComplex.affineMatrix_det]
    exact mul_ne_zero (mul_ne_zero (hl w) (hx w)) (hr w)
  simp only [Pi.mul_apply, matrixClass, dif_pos (hl w), dif_pos (hr w), dif_pos hd,
    affineEll, PGLComplex.affinePoint, dif_pos (hx w)]
  rw [← map_mul, ← map_mul]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

 def matrixCoordinates (M : Mat F) : Y F := fun w => PGLComplex.matrixRatios (M w)

private theorem matrixCoordinates_smoothAt (M : Mat F) (hM : ∀ w, M w 0 0 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (matrixCoordinates F) M := by
  apply contDiffAt_pi.mpr
  intro w
  exact (PGLComplex.contDiffAt_matrixRatios (M w) (hM w)).comp M
    (contDiff_apply ℝ (fun _ => Matrix (Fin 2) (Fin 2) ℂ) w).contDiffAt

private theorem matrixCoordinates_eq (M : Mat F) (hM : M ∈ matrixDomain F) :
    matrixCoordinates F M = fun w => PGLComplex.affineInverse (matrixClass F M w) := by
  funext w
  simp only [matrixCoordinates, matrixClass, dif_pos (hM w)]
  exact (PGLComplex.matrixRatios_mk (Matrix.GeneralLinearGroup.mkOfDetNeZero (M w) (hM w))).symm

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineProductChart → affineProductChart
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineProductChart_source → affineProductChart_source
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineProductChart_target → affineProductChart_target
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineProductChart_apply → affineProductChart_apply
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineProductChart_symm_apply → affineProductChart_symm_apply
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineDomain_open → affineDomain_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming gaussTarget_open → gaussTarget_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineTarget_one → affineTarget_one
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming fromAffine_contDiff → fromAffine_contDiff
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actualSmoothBridge → actualSmoothBridge

private theorem matrixCoordinates_reconstruct (M : Mat F) (hM : M ∈ matrixDomain F)
    (ht : matrixClass F M ∈ gaussTarget F) :
    matrixCoordinates F M ∈ affineDomain F ∧
      affineEll F (matrixCoordinates F M) = matrixClass F M := by
  rw [matrixCoordinates_eq F M hM]
  have hs := (affineProductChart F).map_target (show matrixClass F M ∈
    (affineProductChart F).target by rwa [affineProductChart_target F])
  rw [affineProductChart_symm_apply F _ ht, affineProductChart_source F] at hs
  refine ⟨hs, ?_⟩
  rw [← affineProductChart_apply F _ hs, ← affineProductChart_symm_apply F _ ht]
  exact (affineProductChart F).right_inv (by rwa [affineProductChart_target F])

theorem matrixClass_out (a : L F) :
    matrixClass F (fun w => (a w).out.val) = a := by
  funext w
  simp only [matrixClass, dite_eq_left (Matrix.GeneralLinearGroup.det_ne_zero _)]
  have he : Matrix.GeneralLinearGroup.mkOfDetNeZero (a w).out.val
      (Matrix.GeneralLinearGroup.det_ne_zero (a w).out) = (a w).out := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  rw [he]
  exact Quotient.out_eq _

theorem matrixClass_mul (l r : Mat F) (hl : l ∈ matrixDomain F)
    (hr : r ∈ matrixDomain F) :
    matrixClass F (fun w => l w * r w) = matrixClass F l * matrixClass F r := by
  change (∀ w, (l w).det ≠ 0) at hl
  change (∀ w, (r w).det ≠ 0) at hr
  funext w
  simp only [Pi.mul_apply, matrixClass, Matrix.det_mul,
    dite_eq_left (mul_ne_zero (hl w) (hr w)), dite_eq_left (hl w), dite_eq_left (hr w)]
  rw [← map_mul]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem matrix_pullback_smooth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : L F → V) (hf : AffineSmooth F f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun M => f (matrixClass F M)) (matrixDomain F) := by
  intro M hM
  apply ContDiffAt.contDiffWithinAt
  let a := matrixClass F M
  let C : Mat F := fun w => ((a⁻¹) w).out.val
  have hC : C ∈ matrixDomain F := fun w => Matrix.GeneralLinearGroup.det_ne_zero _
  let T : Mat F → Mat F := fun N w => C w * N w
  have hTs : ContDiff ℝ (⊤ : ℕ∞) T := by
    apply contDiff_pi.mpr
    intro w
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [T, Matrix.mul_apply, Fin.sum_univ_two]
    fun_prop
  have hTM : T M ∈ matrixDomain F := fun w => by
    change (C w * M w).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hC w) (hM w)
  have he (N : Mat F) (hN : N ∈ matrixDomain F) :
      matrixClass F (T N) = a⁻¹ * matrixClass F N := by
    rw [matrixClass_mul F C N hC hN, matrixClass_out F]
  have htarget : matrixClass F (T M) ∈ gaussTarget F := by
    rw [he M hM]
    simpa [a] using affineTarget_one F
  have hden : ∀ w, T M w 0 0 ≠ 0 := by
    intro w
    have ht := htarget w
    change (Matrix.ProjGenLinGroup.mk (if h : (T M w).det ≠ 0 then
      Matrix.GeneralLinearGroup.mkOfDetNeZero (T M w) h else 1)) ∈ PGLComplex.affineTarget at ht
    rw [dite_eq_left (hTM w)] at ht
    exact (target_mk _).mp ht
  have hcoord := (matrixCoordinates_smoothAt F (T M) hden).comp M hTs.contDiffAt
  have hre := matrixCoordinates_reconstruct F (T M) hTM htarget
  have hfs := (hf a).contDiffAt ((affineDomain_open F).mem_nhds hre.1)
  apply (hfs.comp M hcoord).congr_of_eventuallyEq
  have hcont : ContinuousAt (fun N => matrixClass F (T N)) M :=
    (matrixClass_continuousAt F (T M) hTM).comp hTs.continuous.continuousAt
  filter_upwards [(matrixDomain_open F).mem_nhds hM,
    hcont.preimage_mem_nhds ((gaussTarget_open F).mem_nhds htarget)] with N hN ht
  have hTN : T N ∈ matrixDomain F := fun w => by
    change (C w * N w).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hC w) (hN w)
  change f (matrixClass F N) = f (a * affineEll F (matrixCoordinates F (T N)))
  rw [(matrixCoordinates_reconstruct F (T N) hTN ht).2, he N hN]
  simp

private theorem translatedMatrix_mem (l r : Mat F) (hl : l ∈ matrixDomain F)
    (hr : r ∈ matrixDomain F) (x : Y F) (hx : x ∈ affineDomain F) :
    translatedMatrix F ((l,r),x) ∈ matrixDomain F := by
  intro w
  change (l w * PGLComplex.affineMatrix (x w) * r w).det ≠ 0
  rw [Matrix.det_mul, Matrix.det_mul, PGLComplex.affineMatrix_det]
  exact mul_ne_zero (mul_ne_zero (hl w) (hx w)) (hr w)

private theorem translated_spatial_jets_continuousAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : L F → V) (hf : AffineSmooth F f)
    (l r : Mat F) (hl : l ∈ matrixDomain F) (hr : r ∈ matrixDomain F)
    (x : Y F) (hx : x ∈ affineDomain F) (n : ℕ) :
    ContinuousAt (fun p : (Mat F × Mat F) × Y F => iteratedFDeriv ℝ n
      (fun y => f (matrixClass F p.1.1 * affineEll F y * matrixClass F p.1.2)) p.2)
      ((l,r),x) := by
  let W := (matrixDomain F ×ˢ matrixDomain F) ×ˢ affineDomain F
  have hW : IsOpen W := ((matrixDomain_open F).prod (matrixDomain_open F)).prod (affineDomain_open F)
  have hp : ((l,r),x) ∈ W := ⟨⟨hl,hr⟩,hx⟩
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Mat F × Mat F) × Y F => f (matrixClass F (translatedMatrix F p))) W :=
    (matrix_pullback_smooth F f hf).comp (translatedMatrix_smooth F).contDiffOn
      (fun p (hp : p ∈ W) => translatedMatrix_mem F _ _ hp.1.1 hp.1.2 _ hp.2)
  have hsm' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Mat F × Mat F) × Y F =>
        f (matrixClass F p.1.1 * affineEll F p.2 * matrixClass F p.1.2)) W := by
    apply hsm.congr
    intro p hp
    rw [translatedMatrix_class F _ _ hp.1.1 hp.1.2 _ hp.2]
  exact ((joint_spatial_jets_on W hW _ hsm' n).contDiffAt (hW.mem_nhds hp)).continuousAt

def localMatrixLift (a b : L F) : Mat F := fun w =>
  (a w).out.val * PGLComplex.affineMatrix ((affineProductChart F).symm (a⁻¹ * b) w)

theorem localMatrixLift_continuousAt (a : L F) :
    ContinuousAt (localMatrixLift F a) a := by
  have h1 : (1 : L F) ∈ (affineProductChart F).target := by
    rw [affineProductChart_target F]
    exact affineTarget_one F
  have hi : ContinuousAt (fun b : L F => (affineProductChart F).symm (a⁻¹ * b)) a := by
    exact ((affineProductChart F).symm.continuousAt h1).comp_of_eq
      (continuous_const.mul continuous_id).continuousAt (by simp)
  apply continuousAt_pi.mpr
  intro w
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hm : ContinuousAt (fun b : L F =>
      PGLComplex.affineMatrix ((affineProductChart F).symm (a⁻¹ * b) w)) a :=
    PGLComplex.contDiff_affineMatrix.continuous.continuousAt.comp
      ((continuous_apply w).continuousAt.comp hi)
  simp only [localMatrixLift, Matrix.mul_apply, Fin.sum_univ_two]
  exact (continuousAt_const.mul ((continuous_apply j).continuousAt.comp
    ((continuous_apply 0).continuousAt.comp hm))).add
    (continuousAt_const.mul ((continuous_apply j).continuousAt.comp
      ((continuous_apply 1).continuousAt.comp hm)))

theorem localMatrixLift_reconstruct (a b : L F)
    (hb : a⁻¹ * b ∈ gaussTarget F) :
    localMatrixLift F a b ∈ matrixDomain F ∧
      matrixClass F (localMatrixLift F a b) = b := by
  let y := (affineProductChart F).symm (a⁻¹ * b)
  have hy : y ∈ affineDomain F := by
    rw [← affineProductChart_source F]
    apply (affineProductChart F).map_target
    rwa [affineProductChart_target F]
  have he : affineEll F y = a⁻¹ * b := by
    rw [← affineProductChart_apply F y hy]
    exact (affineProductChart F).right_inv (by rwa [affineProductChart_target F])
  have hC : (fun w => (a w).out.val) ∈ matrixDomain F := fun w =>
    Matrix.GeneralLinearGroup.det_ne_zero _
  have hA : (fun w => PGLComplex.affineMatrix (y w)) ∈ matrixDomain F := fun w => by
    rw [PGLComplex.affineMatrix_det]
    exact hy w
  have hM : localMatrixLift F a b ∈ matrixDomain F := fun w => by
    change ((a w).out.val * PGLComplex.affineMatrix (y w)).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hC w) (hA w)
  refine ⟨hM, ?_⟩
  rw [show localMatrixLift F a b = fun w => (a w).out.val *
      PGLComplex.affineMatrix (y w) from rfl, matrixClass_mul F _ _ hC hA, matrixClass_out F]
  have hh : matrixClass F (fun w => PGLComplex.affineMatrix (y w)) = affineEll F y := by
    funext w
    have hd : (PGLComplex.affineMatrix (y w)).det ≠ 0 := hA w
    simp only [matrixClass, dite_eq_left hd, affineEll, PGLComplex.affinePoint,
      dite_eq_left (show PGLComplex.delta (y w) ≠ 0 from hy w)]
  rw [hh, he]
  simp

theorem localMatrixLift_eventually (a : L F) :
    ∀ᶠ b in 𝓝 a, localMatrixLift F a b ∈ matrixDomain F ∧
      matrixClass F (localMatrixLift F a b) = b := by
  have hc : ContinuousAt (fun b : L F => a⁻¹ * b) a := by fun_prop
  have hn := hc.preimage_mem_nhds ((gaussTarget_open F).mem_nhds
    (show a⁻¹ * a ∈ gaussTarget F by simpa using affineTarget_one F))
  filter_upwards [hn] with b hb
  exact localMatrixLift_reconstruct F a b hb

private theorem compact_parameter_spatial_jets
    {K V : Type*} [TopologicalSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : L F → V) (hf : AffineSmooth F f)
    (l r : K → L F) (hl : Continuous l) (hr : Continuous r) (n : ℕ) :
    ContinuousOn (fun p : Y F × K => iteratedFDeriv ℝ n
      (fun y => f (l p.2 * affineEll F y * r p.2)) p.1)
      (affineDomain F ×ˢ univ) := by
  intro p hp
  let ML := localMatrixLift F (l p.2)
  let MR := localMatrixLift F (r p.2)
  have hL := localMatrixLift_reconstruct F (l p.2) (l p.2)
    (show (l p.2)⁻¹ * l p.2 ∈ gaussTarget F by simpa using affineTarget_one F)
  have hR := localMatrixLift_reconstruct F (r p.2) (r p.2)
    (show (r p.2)⁻¹ * r p.2 ∈ gaussTarget F by simpa using affineTarget_one F)
  have hML : ContinuousAt (fun q : Y F × K => ML (l q.2)) p :=
    (localMatrixLift_continuousAt F (l p.2)).comp_of_eq (hl.comp continuous_snd).continuousAt rfl
  have hMR : ContinuousAt (fun q : Y F × K => MR (r q.2)) p :=
    (localMatrixLift_continuousAt F (r p.2)).comp_of_eq (hr.comp continuous_snd).continuousAt rfl
  have hc := (translated_spatial_jets_continuousAt F f hf _ _ hL.1 hR.1 _ hp.1 n).comp_of_eq
    ((hML.prodMk hMR).prodMk continuousAt_fst) rfl
  have heL : ∀ᶠ q : Y F × K in 𝓝 p, ML (l q.2) ∈ matrixDomain F ∧
      matrixClass F (ML (l q.2)) = l q.2 :=
    (hl.comp continuous_snd).continuousAt (localMatrixLift_eventually F (l p.2))
  have heR : ∀ᶠ q : Y F × K in 𝓝 p, MR (r q.2) ∈ matrixDomain F ∧
      matrixClass F (MR (r q.2)) = r q.2 :=
    (hr.comp continuous_snd).continuousAt (localMatrixLift_eventually F (r p.2))
  have hEq : (fun q : Y F × K => iteratedFDeriv ℝ n
      (fun y => f (l q.2 * affineEll F y * r q.2)) q.1) =ᶠ[𝓝 p]
      (fun q => iteratedFDeriv ℝ n (fun y => f
        (matrixClass F (ML (l q.2)) * affineEll F y * matrixClass F (MR (r q.2)))) q.1) := by
    filter_upwards [heL, heR] with q hqL hqR
    rw [hqL.2, hqR.2]
  exact (hc.congr_of_eventuallyEq hEq).continuousWithinAt

private theorem compact_parameter_slice_smooth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : L F → V) (hf : AffineSmooth F f) (l r : L F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (l * affineEll F x * r)) (affineDomain F) := by
  let ML : Mat F := fun w => (l w).out.val
  let MR : Mat F := fun w => (r w).out.val
  have hL : ML ∈ matrixDomain F := fun w => Matrix.GeneralLinearGroup.det_ne_zero _
  have hR : MR ∈ matrixDomain F := fun w => Matrix.GeneralLinearGroup.det_ne_zero _
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Y F => translatedMatrix F ((ML,MR),x)) :=
    (translatedMatrix_smooth F).comp (contDiff_const.prodMk contDiff_id)
  have H := (matrix_pullback_smooth F f hf).comp hc.contDiffOn
    (fun x hx => translatedMatrix_mem F ML MR hL hR x hx)
  apply H.congr
  intro x hx
  change f (l * affineEll F x * r) = f (matrixClass F (translatedMatrix F ((ML,MR),x)))
  rw [translatedMatrix_class F ML MR hL hR x hx, matrixClass_out F, matrixClass_out F]

theorem averaged_kernel_smooth
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ]
    (π : K → L F) (hπ : Continuous π)
    (f : L F → ℝ) (hf : KernelSmooth F f) :
    KernelSmooth F (fun a => ∫ k, f ((π k)⁻¹ * a * π k) ∂μ) := by
  apply (actualSmoothBridge F _).mpr
  intro a
  let h : Y F → K → ℝ := fun x k => f ((π k)⁻¹ * (a * affineEll F x) * π k)
  have haf := (actualSmoothBridge F f).mp hf
  have hs (k : K) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h x k) (affineDomain F) := by
    simpa only [h, mul_assoc] using compact_parameter_slice_smooth F f haf ((π k)⁻¹ * a) (π k)
  apply CompactJets.contDiffOn_average_of_taylor μ (affineDomain F) (affineDomain_open F) h
    (fun x k => ftaylorSeriesWithin ℝ (fun x => h x k) (affineDomain F) x)
  · intro k
    exact (hs k).ftaylorSeriesWithin (affineDomain_open F).uniqueDiffOn
  · intro n
    have hj := compact_parameter_spatial_jets F f haf
      (fun k => (π k)⁻¹ * a) π (hπ.inv.mul continuous_const) hπ n
    apply hj.congr
    intro p hp
    change iteratedFDerivWithin ℝ n (fun x => h x p.2) (affineDomain F) p.1 = _
    rw [iteratedFDerivWithin_of_isOpen n (affineDomain_open F) hp.1]
    simp only [h, mul_assoc]

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RightConvolution.CompactEquivariance
section






noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.RightConvolution
open MeasureTheory
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

private theorem arch_conjugation_transport
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (a : L F) (k : G F ζ hζ) :
    PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a * k =
      k * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        ((PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k)⁻¹ * a *
          PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k) := by
  obtain ⟨e, he, hep, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  let p := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k
  have hp : (e.symm k).1 = p := hep k
  have hpair : (a, (1 : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)) * e.symm k =
      e.symm k * (p⁻¹ * a * p, 1) := by
    ext <;> simp [hp, mul_assoc]
  have h := congrArg e hpair
  change e ((a, 1) * e.symm k) = e (e.symm k * (p⁻¹ * a * p, 1)) at h
  rw [map_mul, map_mul, e.apply_symm_apply, he, he] at h
  simp only [Subgroup.coe_one, mul_one] at h
  exact h

theorem conjugation_equivariance
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μL : Measure (L F)) [μL.IsHaarMeasure]
    (q : L F → ℝ) (k : G F ζ hζ)
    (hmap : Measure.map (fun a : L F =>
      (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k)⁻¹ * a *
        PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k) μL = μL)
    (hq : ∀ a : L F, q
      ((PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k)⁻¹ * a *
        PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k) = q a)
    (v : G F ζ hζ → ℂ) (g : G F ζ hζ) :
    (∫ a : L F, (q a : ℂ) *
      v ((g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) * k) ∂μL) =
    ∫ a : L F, (q a : ℂ) *
      v ((g * k) * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) ∂μL := by
  let φ : L F → L F := fun a =>
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k)⁻¹ * a *
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k
  have hφmap : Measure.map φ μL = μL := hmap
  have hφemb : MeasurableEmbedding φ := by
    have hφeq : φ = ⇑((Homeomorph.mulLeft
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k)⁻¹).trans
        (Homeomorph.mulRight (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k))) := by
      funext a
      simp only [φ, Homeomorph.trans_apply, Homeomorph.coe_mulLeft,
        Homeomorph.coe_mulRight]
    rw [hφeq]
    exact Homeomorph.measurableEmbedding _
  let F0 : L F → ℂ := fun a => (q a : ℂ) *
    v ((g * k) * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a)
  have hstep : (∫ a : L F, (q a : ℂ) *
      v ((g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) * k) ∂μL) =
      ∫ a : L F, F0 (φ a) ∂μL := by
    apply integral_congr_ae
    filter_upwards with a
    have htr := arch_conjugation_transport F ζ hζ a k
    simp only [φ, F0]
    rw [hq a, mul_assoc g (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) k,
      htr, ← mul_assoc g k (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        ((PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k)⁻¹ * a *
          PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k))]
  have hchange : (∫ a : L F, F0 (φ a) ∂μL) = ∫ a : L F, F0 a ∂μL := by
    rw [← hφemb.integral_map F0, hφmap]
  rw [hstep, hchange]

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.RightConvolution

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RightConvolution.LeftChartSubstitution
section






noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.RightConvolution
open MeasureTheory
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

theorem left_chart_substitution
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μL : Measure (L F)) [μL.IsHaarMeasure]
    (q : L F → ℝ) (v : G F ζ hζ → ℂ)
    (b : L F) (c : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)
    (z : X F) :
    (∫ a : L F, (q a : ℂ) * v
      ((KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z *
        (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ b * c.val)) *
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) ∂μL) =
    ∫ y : L F, (q (b⁻¹ * (ell F z)⁻¹ * y) : ℂ) *
      v (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ y * c.val) ∂μL := by
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ

  have hchart : KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (ell F z) := by
    rw [KPLiteralChamber.left_insertion F ζ hζ z]
    rfl

  have hmul (a : L F) :
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (ell F z * b * a) * c.val =
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z *
        (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ b * c.val)) *
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a := by
    have hh : (ell F z * b * a, c) = ((ell F z, 1) * (b, c)) * (a, 1) := by simp
    have hm := congrArg e hh
    change e (ell F z * b * a, c) = e (((ell F z, 1) * (b, c)) * (a, 1)) at hm
    rw [map_mul, map_mul, he, he, he, he] at hm
    simpa only [Subgroup.coe_one, mul_one, hchart] using hm
  let f : L F → ℂ := fun y => (q (b⁻¹ * (ell F z)⁻¹ * y) : ℂ) *
    v (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ y * c.val)
  have hT : b⁻¹ * (ell F z)⁻¹ = (ell F z * b)⁻¹ := (mul_inv_rev _ _).symm
  have hi := integral_mul_left_eq_self (μ := μL) f (ell F z * b)
  change (∫ a, (q a : ℂ) * v
    ((KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z *
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ b * c.val)) *
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) ∂μL) = ∫ y, f y ∂μL
  rw [← hi]
  apply integral_congr_ae
  filter_upwards with a
  dsimp [f]
  rw [hT, inv_mul_cancel_left, ← hmul a]

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.RightConvolution

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RightConvolution.ShiftedKernelDifferentiation
section






noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.RightConvolution
open MeasureTheory Set Filter Topology

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming Mat → Mat
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass → matrixClass
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain → matrixDomain
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain_open → matrixDomain_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrix_pullback_smooth → matrix_pullback_smooth
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass_mul → matrixClass_mul
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass_out → matrixClass_out
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming joint_spatial_jets_on → joint_spatial_jets_on
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift → localMatrixLift
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_continuousAt → localMatrixLift_continuousAt
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_reconstruct → localMatrixLift_reconstruct
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_eventually → localMatrixLift_eventually
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actualSmoothBridge → actualSmoothBridge
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineDomain_open → affineDomain_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineEll_continuousAt → affineEll_continuousAt
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming toAffine_contDiff → toAffine_contDiff
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming toAffine_mapsTo → toAffine_mapsTo
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineEll_toAffine → affineEll_toAffine
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming gauss_domain_open → gauss_domain_open
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

variable (F : Type) [Field F] [NumberField F]

 def inverseShiftMatrix (b : L F) (p : Mat F × Y F) : Mat F := fun w =>
  (b⁻¹ w).out.val * PGLComplex.affineAdjugate (p.2 w) * p.1 w

private theorem inverseShiftMatrix_smooth (b : L F) :
    ContDiff ℝ (⊤ : ℕ∞) (inverseShiftMatrix F b) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have hc (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Mat F × Y F => PGLComplex.affineAdjugate (p.2 w) i j) :=
    (contDiff_pi.mp (contDiff_pi.mp PGLComplex.contDiff_affineAdjugate i) j).comp
      ((contDiff_apply ℝ _ w).comp contDiff_snd)
  simp only [inverseShiftMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop (disch := exact hc _ _)

private theorem inverseShiftMatrix_mem (b : L F) (M : Mat F)
    (hM : M ∈ matrixDomain F) (x : Y F) (hx : x ∈ affineDomain F) :
    inverseShiftMatrix F b (M,x) ∈ matrixDomain F := by
  intro w
  change ((b⁻¹ w).out.val * PGLComplex.affineAdjugate (x w) * M w).det ≠ 0
  rw [Matrix.det_mul, Matrix.det_mul, PGLComplex.affineAdjugate_det]
  exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _) (hx w)) (hM w)

private theorem inverseShiftMatrix_class (b : L F) (M : Mat F)
    (hM : M ∈ matrixDomain F) (x : Y F) (hx : x ∈ affineDomain F) :
    matrixClass F (inverseShiftMatrix F b (M,x)) =
      b⁻¹ * (affineEll F x)⁻¹ * matrixClass F M := by
  let B : Mat F := fun w => (b⁻¹ w).out.val
  let A : Mat F := fun w => PGLComplex.affineAdjugate (x w)
  have hB : B ∈ matrixDomain F := fun w => Matrix.GeneralLinearGroup.det_ne_zero _
  have hA : A ∈ matrixDomain F := fun w => by
    rw [PGLComplex.affineAdjugate_det]
    exact hx w
  have hBA : (fun w => B w * A w) ∈ matrixDomain F := fun w => by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hB w) (hA w)
  rw [show inverseShiftMatrix F b (M,x) = fun w => (B w * A w) * M w from rfl,
    matrixClass_mul F _ _ hBA hM, matrixClass_mul F B A hB hA, matrixClass_out F]
  congr 1
  congr 1
  funext w
  change Matrix.ProjGenLinGroup.mk (if h : (A w).det ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero (A w) h else 1) = (PGLComplex.affinePoint (x w))⁻¹
  rw [dite_eq_left (hA w)]
  exact PGLComplex.affineAdjugate_class (x w) (hx w)

private theorem inverse_shift_matrix_jets
    (q : L F → ℝ) (hd : AffineSmooth F q) (b : L F) (n : ℕ) :
    ContinuousOn (fun p : Mat F × Y F => iteratedFDeriv ℝ n
      (fun x => q (b⁻¹ * (affineEll F x)⁻¹ * matrixClass F p.1)) p.2)
      (matrixDomain F ×ˢ affineDomain F) := by
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Mat F × Y F => q (matrixClass F (inverseShiftMatrix F b p)))
      (matrixDomain F ×ˢ affineDomain F) :=
    (matrix_pullback_smooth F q hd).comp (inverseShiftMatrix_smooth F b).contDiffOn
    (fun p hp => inverseShiftMatrix_mem F b p.1 hp.1 p.2 hp.2)
  have hsm' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Mat F × Y F => q (b⁻¹ * (affineEll F p.2)⁻¹ * matrixClass F p.1))
      (matrixDomain F ×ˢ affineDomain F) := by
    apply hsm.congr
    intro p hp
    change _ = q (matrixClass F (inverseShiftMatrix F b p))
    rw [inverseShiftMatrix_class F b p.1 hp.1 p.2 hp.2]
  exact (joint_spatial_jets_on _ ((matrixDomain_open F).prod (affineDomain_open F)) _ hsm' n).continuousOn

private theorem inverse_shift_jets (q : L F → ℝ) (hd : AffineSmooth F q)
    (b : L F) (n : ℕ) :
    ContinuousOn (fun p : Y F × L F => iteratedFDeriv ℝ n
      (fun x => q (b⁻¹ * (affineEll F x)⁻¹ * p.2)) p.1)
      (affineDomain F ×ˢ univ) := by
  intro p hp
  let ML := localMatrixLift F p.2
  have hM := localMatrixLift_reconstruct F p.2 p.2
    (show p.2⁻¹ * p.2 ∈ gaussTarget F by
      simp only [inv_mul_cancel]; intro w; exact PGLComplex.one_mem_affineTarget)
  have hML : ContinuousAt (fun u : Y F × L F => ML u.2) p :=
    (localMatrixLift_continuousAt F p.2).comp_of_eq continuousAt_snd rfl
  have hJ : ContinuousAt (fun u : Mat F × Y F => iteratedFDeriv ℝ n
      (fun x => q (b⁻¹ * (affineEll F x)⁻¹ * matrixClass F u.1)) u.2) (ML p.2,p.1) :=
    (inverse_shift_matrix_jets F q hd b n).continuousAt
      (((matrixDomain_open F).prod (affineDomain_open F)).mem_nhds ⟨hM.1,hp.1⟩)
  have hc := hJ.comp_of_eq (hML.prodMk (show ContinuousAt (fun u : Y F × L F => u.1) p from continuousAt_fst)) rfl
  have he : ∀ᶠ u : Y F × L F in 𝓝 p, ML u.2 ∈ matrixDomain F ∧
      matrixClass F (ML u.2) = u.2 :=
    continuousAt_snd (localMatrixLift_eventually F p.2)
  have hEq : (fun u : Y F × L F => iteratedFDeriv ℝ n
      (fun x => q (b⁻¹ * (affineEll F x)⁻¹ * u.2)) u.1) =ᶠ[𝓝 p]
      (fun u => iteratedFDeriv ℝ n
        (fun x => q (b⁻¹ * (affineEll F x)⁻¹ * matrixClass F (ML u.2))) u.1) := by
    filter_upwards [he] with u hu
    rw [hu.2]
  exact (hc.congr_of_eventuallyEq hEq).continuousWithinAt

private theorem inverse_shift_slice (q : L F → ℝ) (hd : AffineSmooth F q)
    (b y : L F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => q (b⁻¹ * (affineEll F x)⁻¹ * y)) (affineDomain F) := by
  let M : Mat F := fun w => (y w).out.val
  have hM : M ∈ matrixDomain F := fun w => Matrix.GeneralLinearGroup.det_ne_zero _
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Y F => inverseShiftMatrix F b (M,x)) :=
    (inverseShiftMatrix_smooth F b).comp (contDiff_const.prodMk contDiff_id)
  have H := (matrix_pullback_smooth F q hd).comp hc.contDiffOn
    (fun x hx => inverseShiftMatrix_mem F b M hM x hx)
  apply H.congr
  intro x hx
  change _ = q (matrixClass F (inverseShiftMatrix F b (M,x)))
  rw [inverseShiftMatrix_class F b M hM x hx, matrixClass_out F]

private theorem weighted_inverse_shift_smooth
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (q : L F → ℝ) (hd : AffineSmooth F q) (b : L F)
    (v : K → L F) (hv : Continuous v) (f : K → ℂ) (hf : Continuous f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Y F =>
      ∫ k, q (b⁻¹ * (affineEll F x)⁻¹ * v k) • f k ∂μ) (affineDomain F) := by
  let g : Y F → K → ℂ := fun x k => q (b⁻¹ * (affineEll F x)⁻¹ * v k) • f k
  have hslice (k : K) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x k) (affineDomain F) :=
    (inverse_shift_slice F q hd b (v k)).smul contDiffOn_const
  apply CompactJets.contDiffOn_average_of_taylor μ (affineDomain F) (affineDomain_open F) g
    (fun x k => ftaylorSeriesWithin ℝ (fun x => g x k) (affineDomain F) x)
  · intro k
    exact (hslice k).ftaylorSeriesWithin (affineDomain_open F).uniqueDiffOn
  · intro n
    have hj : ContinuousOn (fun p : Y F × K => iteratedFDeriv ℝ n
        (fun x => q (b⁻¹ * (affineEll F x)⁻¹ * v p.2)) p.1) (affineDomain F ×ˢ univ) :=
      (inverse_shift_jets F q hd b n).comp
        (continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hc := ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => Y F) ℂ).continuous.comp_continuousOn hj).clm_apply
      (hf.comp continuous_snd).continuousOn
    apply hc.congr
    intro p hp
    change iteratedFDerivWithin ℝ n (fun x => g x p.2) (affineDomain F) p.1 = _
    rw [iteratedFDerivWithin_of_isOpen n (affineDomain_open F) hp.1]
    rw [iteratedFDeriv_smul_const_apply
      (((inverse_shift_slice F q hd b (v p.2)).contDiffAt
        ((affineDomain_open F).mem_nhds hp.1)).of_le (by simp))]
    rfl

theorem shifted_kernel_contDiffOn
    (F : Type) [Field F] [NumberField F]
    (μL : Measure (L F)) [μL.IsHaarMeasure]
    (q : L F → ℝ) (hq : Continuous q)
    (hs : HasCompactSupport q) (hd : KernelSmooth F q)
    (f : L F → ℂ) (hf : Continuous f) (b : L F) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : X F => ∫ y : L F,
        (q (b⁻¹ * (ell F z)⁻¹ * y) : ℂ) * f y ∂μL) (D0 F) := by
  have hda := (actualSmoothBridge F q).mp hd
  have hAf := affineDomain_open F
  have hlocal (x : Y F) (hx : x ∈ affineDomain F) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun u : Y F => ∫ y : L F,
        q (b⁻¹ * (affineEll F u)⁻¹ * y) • f y ∂μL) x := by
    obtain ⟨C, hC, hxC, hCD⟩ := exists_compact_subset hAf hx
    let S : Set (L F) := (fun p : Y F × L F => affineEll F p.1 * b * p.2) '' (C ×ˢ tsupport q)
    have hcEll : ContinuousOn (affineEll F) C := fun u hu =>
      (affineEll_continuousAt F u (hCD hu)).continuousWithinAt
    have hS : IsCompact S := (hC.prod hs).image_of_continuousOn
      ((hcEll.comp (continuousOn_fst (s := C ×ˢ tsupport q)) (fun p hp => hp.1)).mul continuousOn_const |>.mul continuousOn_snd)
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let ν : Measure S := Measure.comap Subtype.val μL
    have hSm : MeasurableSet S := hS.measurableSet
    letI : IsFiniteMeasure ν := ⟨by
      change Measure.comap Subtype.val μL univ < ⊤
      rw [comap_subtype_coe_apply hSm μL]
      have heS : (Subtype.val : S → L F) '' univ = S := by ext y; simp
      rw [heS]
      exact hS.measure_lt_top⟩
    have hInt := weighted_inverse_shift_smooth F ν q hda b
      (Subtype.val : S → L F) continuous_subtype_val (fun y : S => f y) (hf.comp continuous_subtype_val)
    have he (u : Y F) (hu : u ∈ C) :
        (∫ y : S, q (b⁻¹ * (affineEll F u)⁻¹ * y) • f y ∂ν) =
          ∫ y : L F, q (b⁻¹ * (affineEll F u)⁻¹ * y) • f y ∂μL := by
      change (∫ y : S, (fun y : L F => q (b⁻¹ * (affineEll F u)⁻¹ * y) • f y) y
        ∂Measure.comap Subtype.val μL) = _
      refine (integral_subtype_comap (μ := μL) hSm
        (fun y : L F => q (b⁻¹ * (affineEll F u)⁻¹ * y) • f y)).trans ?_
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hzero : q (b⁻¹ * (affineEll F u)⁻¹ * y) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro ht
        apply hy
        refine ⟨(u, b⁻¹ * (affineEll F u)⁻¹ * y), ⟨hu, ht⟩, ?_⟩
        dsimp
        group
      rw [hzero, zero_smul]
    apply (hInt.contDiffAt (hAf.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hxC] with u hu
    exact (he u hu).symm
  have hAll : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Y F => ∫ y : L F,
      q (b⁻¹ * (affineEll F u)⁻¹ * y) • f y ∂μL) (affineDomain F) :=
    fun x hx => (hlocal x hx).contDiffWithinAt
  have H := hAll.comp (toAffine_contDiff F) (toAffine_mapsTo F)
  apply H.congr
  intro z hz
  simp only [Function.comp_apply]
  rw [affineEll_toAffine F z hz]
  simp only [Complex.real_smul, Complex.ofReal_mul]

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.RightConvolution

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.TaylorJets
section






noncomputable section
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageJets
open MeasureTheory Set Filter Topology
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.CompactJets renaming hasFDerivAt_average_general → hasFDerivAt_average_general
set_option backward.isDefEq.respectTransparency false in

theorem hasTaylor_average
    {H E K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (s : Set H) (hs : IsOpen s) (f : H → K → E)
    (p : H → K → FormalMultilinearSeries ℝ H E)
    (hp : ∀ k, HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x => f x k) (fun x => p x k) s)
    (hc : ∀ m, ContinuousOn (fun q : H × K => p q.1 q.2 m) (s ×ˢ univ)) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x => ∫ k, f x k ∂μ)
      (fun x m => ∫ k, p x k m ∂μ) s := by
  let q : H → FormalMultilinearSeries ℝ H E := fun x m => ∫ k, p x k m ∂μ
  constructor
  · intro x hx
    have hc0 : Continuous (fun k => p x k 0) := by
      rw [← continuousOn_univ]
      exact (hc 0).comp (show ContinuousOn (fun k : K => (x, k)) univ from
        (continuous_const.prodMk continuous_id).continuousOn) (by intro k hk; exact ⟨hx, hk⟩)
    have hi := hc0.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    change (∫ k, p x k 0 ∂μ) 0 = _
    rw [ContinuousMultilinearMap.integral_apply hi]
    apply integral_congr_ae
    filter_upwards with k
    exact (hp k).zero_eq x hx
  · intro m hm x hx
    letI : NormedAddCommGroup (H [×m]→L[ℝ] E) := ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedAddCommGroup (H [×m+1]→L[ℝ] E) := ContinuousMultilinearMap.normedAddCommGroup
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => H) E
    have hd : ∀ y ∈ s, ∀ k, HasFDerivAt (fun z => p z k m)
        (p y k (m + 1)).curryLeft y := by
      intro y hy k
      exact ((hp k).fderivWithin m hm y hy).hasFDerivAt (hs.mem_nhds hy)
    have hc' : ContinuousOn (fun z : H × K => (p z.1 z.2 (m + 1)).curryLeft)
        (s ×ˢ univ) := L.continuous.comp_continuousOn (hc (m + 1))
    have h := hasFDerivAt_average_general μ s hs (fun y k => p y k m)
      (fun y k => (p y k (m + 1)).curryLeft) (hc m) hc' hd x hx
    have he : (∫ k, (p x k (m + 1)).curryLeft ∂μ) =
        (∫ k, p x k (m + 1) ∂μ).curryLeft := by
      have hcp : Continuous (fun k => p x k (m + 1)) := by
        rw [← continuousOn_univ]
        exact (hc (m + 1)).comp (show ContinuousOn (fun k : K => (x, k)) univ from
          (continuous_const.prodMk continuous_id).continuousOn)
          (by intro k hk; exact ⟨hx, hk⟩)
      have hi := hcp.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
      let L' : (H [×m+1]→L[ℝ] E) ≃L[ℝ] (H →L[ℝ] H [×m]→L[ℝ] E) :=
        L.toContinuousLinearEquiv
      exact ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (E := H [×m+1]→L[ℝ] E) (F := H →L[ℝ] H [×m]→L[ℝ] E)
        L' (φ := fun k => p x k (m + 1))
    rw [he] at h
    exact h.hasFDerivWithinAt
  · intro m _
    exact continuousOn_integral_of_compact_support isCompact_univ (hc m) (by simp)

end DedekindZetaZeroFree.FourierContinuation.ResidualAverageJets

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.RealParameterReconstruction
section






set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexStandardIntertwinerGermProve
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant MeasureTheory Set
open scoped ContDiff Matrix.Norms.Elementwise

private lemma line_open (x : ℂ) :
    bottomRowLine (weyl * upperUnipotent x) = projectiveOpen x := by
  unfold bottomRowLine weyl upperUnipotent
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma line_infinity (u : ℂ) :
    bottomRowLine (lowerUnipotent u) = projectiveInfinity u := by
  by_cases hu : u = 0
  · subst u
    simp [bottomRowLine, lowerUnipotent]
  · have hlo : (lowerUnipotent u : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; u, 1] := rfl
    unfold bottomRowLine
    rw [hlo]
    simp [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, hu]
    exact (projective_chart_transition u hu).symm

private lemma ratio_pos (g : ComplexGL2) : 0 < rowRatio g := by
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 :=
    (Matrix.GeneralLinearGroup.det g).ne_zero
  have hr : 0 < bottomRowNormSq g := by
    unfold bottomRowNormSq
    by_contra hn
    have he : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hn) (by positivity)
    have h0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖]
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖]
    apply hdet
    simp [Matrix.det_fin_two, h0, h1]
  exact div_pos (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero) hr

private lemma exp_eq_sphere (t : ℝ) (g : ComplexGL2) :
    Complex.exp ((1 + 2 * (t : ℂ)) * (Real.log (rowRatio g) : ℂ)) =
      sphericalSection t g := by
  change _ = ((rowRatio g ^ (1 + 2 * t) : ℝ) : ℂ)
  rw [Real.rpow_def_of_pos (ratio_pos g), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

 lemma sphere_ne (t : ℝ) (g : ComplexGL2) : sphericalSection t g ≠ 0 := by
  rw [← exp_eq_sphere]
  exact Complex.exp_ne_zero _

private lemma open_injective : Function.Injective projectiveOpen := by
  intro x y h
  change Projectivization.mk ℂ ![1, x] (by intro he; simpa using congrFun he 0) =
    Projectivization.mk ℂ ![1, y] (by intro he; simpa using congrFun he 0) at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp at h0 h1
  simpa [h0] using h1.symm

private lemma infinity_not_open (x : ℂ) : projectiveInfinity 0 ≠ projectiveOpen x := by
  intro h
  change Projectivization.mk ℂ ![0, 1] (by intro he; simpa using congrFun he 1) =
    Projectivization.mk ℂ ![1, x] (by intro he; simpa using congrFun he 0) at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp at h0 h1
  simp [h0] at h1

 noncomputable def glue (F H : ℂ → ℂ) (p : ComplexProjectiveLine) : ℂ :=
  by
    classical
    exact if h : ∃ x, p = projectiveOpen x then F (Classical.choose h) else H 0

 lemma glue_open (F H : ℂ → ℂ) (x : ℂ) : glue F H (projectiveOpen x) = F x := by
  classical
  unfold glue
  rw [dif_pos ⟨x, rfl⟩]
  congr 1
  exact open_injective (Classical.choose_spec (show ∃ y, projectiveOpen x = projectiveOpen y from ⟨x, rfl⟩)).symm

 lemma glue_infinity (F H : ℂ → ℂ)
    (hFH : ∀ u, u ≠ 0 → H u = F u⁻¹) (u : ℂ) :
    glue F H (projectiveInfinity u) = H u := by
  classical
  by_cases hu : u = 0
  · subst u
    unfold glue
    rw [dif_neg]
    rintro ⟨x, hx⟩
    exact infinity_not_open x hx
  · rw [projective_chart_transition u hu, glue_open, hFH u hu]

 lemma quotient_transition (t : ℝ) (f : PrincipalSeries t) (u : ℂ) (hu : u ≠ 0) :
    infinityCoordinate f u / infinityCoordinate (sphericalSection t) u =
      openCoordinate f u⁻¹ / openCoordinate (sphericalSection t) u⁻¹ := by
  rw [coordinate_transition t f u hu, coordinate_transition t (sphericalSection t) u hu]
  apply mul_div_mul_left
  unfold transitionWeight
  exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _).ne'

 noncomputable def inversePicture (t : ℝ) (f : PrincipalSeries t) : CompactPicture where
  toFun := glue (fun x => openCoordinate f x / openCoordinate (sphericalSection t) x)
    (fun u => infinityCoordinate f u / infinityCoordinate (sphericalSection t) u)
  open_smooth := by
    have he : glue (fun x => openCoordinate f x / openCoordinate (sphericalSection t) x)
        (fun u => infinityCoordinate f u / infinityCoordinate (sphericalSection t) u) ∘
        projectiveOpen = fun x => openCoordinate f x / openCoordinate (sphericalSection t) x := by
      funext x
      exact glue_open _ _ x
    rw [he]
    simpa only [div_eq_mul_inv] using! f.property.2.1.mul
      ((sphericalSection t).property.2.1.inv (fun x => sphere_ne t (weyl * upperUnipotent x)))
  infinity_smooth := by
    have he : glue (fun x => openCoordinate f x / openCoordinate (sphericalSection t) x)
        (fun u => infinityCoordinate f u / infinityCoordinate (sphericalSection t) u) ∘
        projectiveInfinity = fun u => infinityCoordinate f u / infinityCoordinate (sphericalSection t) u := by
      funext u
      exact glue_infinity _ _ (quotient_transition t f) u
    rw [he]
    simpa only [div_eq_mul_inv] using! f.property.2.2.mul
      ((sphericalSection t).property.2.2.inv (fun u => sphere_ne t (lowerUnipotent u)))

private lemma multiplier_bound (n : ℕ) (w : ℂ → ℂ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : CompactPicture) (chart : ℂ → ComplexProjectiveLine),
      (chart = projectiveOpen ∨ chart = projectiveInfinity) →
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖iteratedFDeriv ℝ n (fun x => w x * φ (chart x)) z‖ ≤ C * sourceSeminorm n φ := by
  classical
  let B (i : ℕ) : ℝ := max 0 (sSup ((fun z : ℂ => ‖iteratedFDeriv ℝ i w z‖) ''
    Metric.closedBall (0 : ℂ) 1))
  have hb (i : ℕ) : BddAbove ((fun z : ℂ => ‖iteratedFDeriv ℝ i w z‖) ''
      Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      (hw.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  have hB (i : ℕ) : 0 ≤ B i := le_max_left _ _
  have hbound (i : ℕ) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      ‖iteratedFDeriv ℝ i w z‖ ≤ B i :=
    (le_csSup (hb i) ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i, by positivity, ?_⟩
  intro φ chart hchart z hz
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ chart) := by
    rcases hchart with rfl | rfl
    · exact φ.open_smooth
    · exact φ.infinity_smooth
  have hsource (i : ℕ) : ‖iteratedFDeriv ℝ (n-i) (φ ∘ chart) z‖ ≤ sourceSeminorm n φ := by
    rcases hchart with rfl | rfl
    · exact norm_iteratedFDeriv_open_le_sourceSeminorm n (n-i) (Nat.sub_le _ _) φ z hz
    · exact norm_iteratedFDeriv_infinity_le_sourceSeminorm n (n-i) (Nat.sub_le _ _) φ z hz
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i w z‖ * ‖iteratedFDeriv ℝ (n-i) (φ ∘ chart) z‖ := by
      exact norm_iteratedFDeriv_mul_le hw hsmooth z (by simp)
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i * sourceSeminorm n φ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hbound i z hz) (by positivity)
      · exact hsource i
      · positivity
      · positivity
    _ = _ := by rw [Finset.sum_mul]

theorem real_reconstruction_identification
    [AddCommGroup CompactPicture] [Module ℂ CompactPicture] [TopologicalSpace CompactPicture]
    (p : ℕ → Seminorm ℂ CompactPicture) (hp : WithSeminorms p)
    (hpoint : (∀ (φ ψ : CompactPicture) z, (φ + ψ) z = φ z + ψ z) ∧
      (∀ (c : ℂ) (φ : CompactPicture) z, (c • φ) z = c * φ z))
    (hseminorm : ∀ j φ, p j φ = sourceSeminorm j φ)
    (t : ℝ) (R : CompactPicture → PrincipalSeries t)
    (hR : ∀ φ g, R φ g =
      Complex.exp ((1 + 2 * (t : ℂ)) * (Real.log (rowRatio g) : ℂ)) * φ (bottomRowLine g)) :
    Function.Bijective R ∧ Continuous R := by
  classical
  have hformula (φ : CompactPicture) (g : ComplexGL2) :
      R φ g = sphericalSection t g * φ (bottomRowLine g) := by
    rw [hR, exp_eq_sphere]
  have hopen (φ : CompactPicture) : openCoordinate (R φ) =
      fun x => openCoordinate (sphericalSection t) x * φ (projectiveOpen x) := by
    funext x
    simp only [openCoordinate, hformula, line_open]
  have hinf (φ : CompactPicture) : infinityCoordinate (R φ) =
      fun u => infinityCoordinate (sphericalSection t) u * φ (projectiveInfinity u) := by
    funext u
    simp only [infinityCoordinate, hformula, line_infinity]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro φ ψ he
    have hvalues : ∀ p, φ p = ψ p := by
      intro p
      rcases projective_chart_cover p with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · have h := congrArg (fun f : PrincipalSeries t => openCoordinate f x) he
        rw [hopen, hopen] at h
        exact mul_left_cancel₀ (sphere_ne t (weyl * upperUnipotent x)) h
      · have h := congrArg (fun f : PrincipalSeries t => infinityCoordinate f u) he
        rw [hinf, hinf] at h
        exact mul_left_cancel₀ (sphere_ne t (lowerUnipotent u)) h
    cases φ
    cases ψ
    congr 1
    funext p
    exact hvalues p
  · intro f
    refine ⟨inversePicture t f, openCoordinate_injective t ?_⟩
    change openCoordinate (R (inversePicture t f)) = openCoordinate f
    rw [hopen]
    funext x
    change openCoordinate (sphericalSection t) x *
      glue (fun x => openCoordinate f x / openCoordinate (sphericalSection t) x)
        (fun u => infinityCoordinate f u / infinityCoordinate (sphericalSection t) u)
        (projectiveOpen x) = openCoordinate f x
    rw [glue_open]
    exact mul_div_cancel₀ _ (sphere_ne t (weyl * upperUnipotent x))
  · let L : CompactPicture →ₗ[ℂ] PrincipalSeries t :=
      { toFun := R
        map_add' := by
          intro φ ψ
          apply Subtype.ext
          funext g
          change R (φ + ψ) g = R φ g + R ψ g
          rw [hformula, hformula, hformula, hpoint.1]
          ring
        map_smul' := by
          intro c φ
          apply Subtype.ext
          funext g
          change R (c • φ) g = c * R φ g
          rw [hformula, hformula, hpoint.2]
          ring }
    apply WithSeminorms.continuous_of_isBounded hp (show WithSeminorms (chartSeminorm t) from ⟨rfl⟩) L
    intro n
    obtain ⟨C, hC, hc⟩ := multiplier_bound n (openCoordinate (sphericalSection t))
      (sphericalSection t).property.2.1
    obtain ⟨D, hD, hd⟩ := multiplier_bound n (infinityCoordinate (sphericalSection t))
      (sphericalSection t).property.2.2
    refine ⟨{n}, ⟨max C D, le_max_of_le_left hC⟩, ?_⟩
    intro φ
    change chartSeminormValue t n (R φ) ≤ _
    simp only [Finset.sup_singleton, Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul, hseminorm]
    unfold chartSeminormValue
    apply max_le
    · apply csSup_le
      · exact ⟨‖iteratedFDeriv ℝ n (openCoordinate (R φ)) 0‖, 0,
          Metric.mem_closedBall_self (by norm_num), rfl⟩
      · rintro r ⟨z, hz, rfl⟩
        rw [hopen]
        exact (hc φ projectiveOpen (Or.inl rfl) z hz).trans
          (mul_le_mul_of_nonneg_right (le_max_left C D) (sourceSeminorm_nonneg n φ))
    · apply csSup_le
      · exact ⟨‖iteratedFDeriv ℝ n (infinityCoordinate (R φ)) 0‖, 0,
          Metric.mem_closedBall_self (by norm_num), rfl⟩
      · rintro r ⟨u, hu, rfl⟩
        rw [hinf]
        exact (hd φ projectiveInfinity (Or.inr rfl) u hu).trans
          (mul_le_mul_of_nonneg_right (le_max_right C D) (sourceSeminorm_nonneg n φ))
end DedekindZetaZeroFree.RepresentationTheory.KPComplexStandardIntertwinerGermProve

end
