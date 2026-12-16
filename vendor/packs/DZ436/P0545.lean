-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0429
public import DZ436.P0273
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.Holomorphy.SpatialJets.PositiveHyperbolicLaplacian
section








noncomputable section

open scoped ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContSpatialParameterPositiveLaplacian

open RightFrame.PullbackWords RightFrame.CauchyCoefficient
open scoped BigOperators

private theorem jet_word {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (u : E → ℂ) (W : Set E) (hW : IsOpen W)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u W) (x : E) (hx : x ∈ W) (m : Fin n → E) :
    iteratedFDerivWithin ℝ n u W x m = constantDirectionWord (List.ofFn m) u x := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hW.uniqueDiffOn)
    ((hu.contDiffAt (hW.mem_nhds hx)).of_le (by simp)) hx]
  induction n generalizing x with
  | zero => simp [constantDirectionWord, directionalWord, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [((hu x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) |>.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ n u y (Fin.tail m)) =ᶠ[𝓝 x]
        constantDirectionWord (List.ofFn (Fin.tail m)) u :=
      Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy => ih y hy _
    rw [heq.fderiv_eq]
    simp only [List.ofFn_succ, constantDirectionWord, directionalWord]
    rfl

private theorem coefficient_deriv (O : Set ℂ) (hO : IsOpen O) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f O) (s : ℂ) (hs : s ∈ O) (r : ℝ) (hr : 0 < r)
    (hd : Metric.closedBall s r ⊆ O) (k : ℕ) :
    iteratedDerivWithin k f O s = (k.factorial : ℂ) * cauchyCoefficient (fun z (_ : Unit) => f z) s r k () := by
  rw [iteratedDerivWithin_eq_iteratedDeriv hO.uniqueDiffOn
    (hf.analyticAt (hO.mem_nhds hs)).contDiffAt hs]
  have hc := (hf.mono hd).circleIntegral_one_div_sub_center_pow_smul hr k
  have he : (fun z => (z-s)^(-((k:ℤ)+1)) * f z) =
      (fun z => (1 / (z-s)^(k+1)) • f z) := by
    funext z
    rw [show -((k:ℤ)+1) = -((k+1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast]
    simp [smul_eq_mul]
  rw [cauchyCoefficient, he, hc, smul_eq_mul]
  have hn : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hp : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp

private theorem fields_word {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type*} (a : B → E) (w : List B) (f : E → ℂ) :
    directionalWord (fun b (_ : E) => a b) w f = constantDirectionWord (w.map a) f := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [directionalWord, constantDirectionWord, List.map_cons] at *; rw [ih]

private theorem compact_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) [CompactSpace K] (O : Set ℂ) (j : ℂ → ContinuousMap K ℂ)
    (hj : ContinuousOn j O) (F : ℂ → E → ℂ)
    (he : ∀ z ∈ O, ∀ x : K, F z x.val = j z x) :
    ContinuousOn (fun p : ℂ × E => F p.1 p.2) (O ×ˢ K) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hz : Continuous (fun p : O ×ˢ K => j p.val.1) :=
    hj.domRestrict.comp (continuous_subtype_val.fst.subtype_mk (fun p => p.property.1))
  have hx : Continuous (fun p : O ×ˢ K => (⟨p.val.2, p.property.2⟩ : K)) :=
    continuous_subtype_val.snd.subtype_mk _
  have hh := continuous_eval.comp (hz.prodMk hx)
  apply hh.congr
  intro p
  exact (he p.val.1 p.property.1 ⟨p.val.2, p.property.2⟩).symm

private theorem word_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type*} (W : Set E) (hW : IsOpen W) (a : B → E) (f : E → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (w : List B) :
    ContDiffOn ℝ (⊤ : ℕ∞) (directionalWord (fun b (_ : E) => a b) w f) W := by
  induction w with
  | nil => exact hf
  | cons b w ih => exact (ih.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

private theorem word_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type*} (W : Set E) (hW : IsOpen W) (a : B → E) (w : List B)
    (f g : E → ℂ) (hfg : Set.EqOn f g W) :
    Set.EqOn (directionalWord (fun b (_ : E) => a b) w f)
      (directionalWord (fun b (_ : E) => a b) w g) W := by
  induction w with
  | nil => exact hfg
  | cons b w ih =>
    intro x hx
    dsimp only [directionalWord]
    have he : directionalWord (fun b (_ : E) => a b) w f =ᶠ[𝓝 x]
        directionalWord (fun b (_ : E) => a b) w g :=
      Filter.eventually_of_mem (hW.mem_nhds hx) (fun y hy => ih hy)
    rw [he.fderiv_eq]

private theorem word_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type*} (W : Set E) (hW : IsOpen W) (a : B → E) (w : List B)
    (c : ℂ) (f : E → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) :
    ∀ x ∈ W, directionalWord (fun b (_ : E) => a b) w (fun y => c * f y) x =
      c * directionalWord (fun b (_ : E) => a b) w f x := by
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    have he : directionalWord (fun b (_ : E) => a b) w (fun y => c * f y) =ᶠ[𝓝 x]
        (fun y => c * directionalWord (fun b (_ : E) => a b) w f y) :=
      Filter.eventually_of_mem (hW.mem_nhds hx) (fun y hy => ih y hy)
    dsimp only [directionalWord]
    rw [he.fderiv_eq, fderiv_const_mul]
    · rfl
    · exact ((word_smooth W hW a f hf w).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)

theorem parameter_jets_positive_laplacian (d : ℕ) (W : Set (HyperbolicChart.Space d))
    (hW : IsOpen W) (O : Set ℂ) (hO : IsOpen O)
    (u : ℂ → HyperbolicChart.Space d → ℂ)
    (hu : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (u z) W)
    (hjets : ∀ (K : Set (HyperbolicChart.Space d)) (hK : IsCompact K), K ⊆ W →
      ∀ (n : ℕ) (v : Fin n → HyperbolicChart.Space d),
        letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ j : ℂ → ContinuousMap K ℂ, DifferentiableOn ℂ j O ∧
          ∀ z ∈ O, ∀ x : K,
            j z x = iteratedFDerivWithin ℝ n (u z) W x.val v) :
    ∀ k s, s ∈ O →
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => iteratedDerivWithin k (fun z => u z y) O s) W ∧
      ∀ x ∈ W, HyperbolicChart.laplacian d
          (fun y => iteratedDerivWithin k (fun z => u z y) O s) x =
        iteratedDerivWithin k (fun z => HyperbolicChart.laplacian d (u z) x) O s := by
  classical
  let B := Fin d × Fin 3
  let a : B → HyperbolicChart.Space d := fun b => HyperbolicChart.coordinateVector d b.1 b.2
  let fields : B → HyperbolicChart.Space d → HyperbolicChart.Space d := fun b _ => a b
  have hjword (K : Set (HyperbolicChart.Space d)) (hK : IsCompact K) (hKW : K ⊆ W)
      (w : List B) :
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → ContinuousMap K ℂ, DifferentiableOn ℂ j O ∧
        ∀ z ∈ O, ∀ x : K, j z x = directionalWord fields w (u z) x.val := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨j,hj,he⟩ := hjets K hK hKW (w.map a).length (w.map a).get
    refine ⟨j,hj,?_⟩
    intro z hz x
    rw [he z hz x, jet_word _ _ W hW (hu z hz) _ (hKW x.property), List.ofFn_get]
    exact (congrFun (fields_word a w (u z)) x.val).symm
  have hhol (w : List B) (x : HyperbolicChart.Space d) (hx : x ∈ W) :
      DifferentiableOn ℂ (fun z => directionalWord fields w (u z) x) O := by
    obtain ⟨j,hj,he⟩ := hjword {x} (isCompact_singleton) (Set.singleton_subset_iff.mpr hx) w
    letI : CompactSpace ({x} : Set (HyperbolicChart.Space d)) :=
      isCompact_iff_compactSpace.mp isCompact_singleton
    have hh := (ContinuousMap.evalCLM ℂ (⟨x,Set.mem_singleton x⟩ : ({x} : Set (HyperbolicChart.Space d)))).differentiable.comp_differentiableOn hj
    exact hh.congr (fun z hz => (he z hz ⟨x,Set.mem_singleton x⟩).symm)
  intro k s hs
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hs)
  have hjoint (w : List B) (K : Set (HyperbolicChart.Space d)) (hK : IsCompact K)
      (hKW : K ⊆ W) :
      ContinuousOn (fun p : ℂ × HyperbolicChart.Space d => directionalWord fields w (u p.1) p.2)
        (Metric.closedBall s r ×ˢ K) := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨j,hj,he⟩ := hjword K hK hKW w
    exact (compact_joint K O j hj.continuousOn _ (fun z hz x => (he z hz x).symm)).mono
      (Set.prod_mono hd Set.Subset.rfl)
  have hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) W := fun b => contDiffOn_const
  have hframe : ∀ x ∈ W, ∃ e : Module.Basis B ℝ (HyperbolicChart.Space d),
      ∀ b, e b = fields b x := by
    intro x hx
    refine ⟨(EuclideanSpace.basisFun B ℝ).toBasis, ?_⟩
    intro b
    change EuclideanSpace.basisFun B ℝ b = HyperbolicChart.coordinateVector d b.1 b.2
    rw [EuclideanSpace.basisFun_apply]
    ext j
    simp [HyperbolicChart.coordinateVector, PiLp.single_apply]
  have hhol0 : ∀ x ∈ W, DifferentiableOn ℂ (fun z => u z x) O := hhol []
  let c := cauchyCoefficient u s r k
  let p := fun y => iteratedDerivWithin k (fun z => u z y) O s
  have he : Set.EqOn p (fun y => (k.factorial : ℂ) * c y) W := by
    intro x hx
    exact coefficient_deriv O hO _ (hhol0 x hx) s hs r hr hd k
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) c W :=
    coefficient_smooth W hW fields hfields hframe O hO u s r hr hd hu hjoint hhol0 k
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) p W :=
    (contDiffOn_const.mul hc).congr (fun x hx => he hx)
  refine ⟨hp, ?_⟩
  have hcomm (w : List B) (x : HyperbolicChart.Space d) (hx : x ∈ W) :
      directionalWord fields w p x =
        iteratedDerivWithin k (fun z => directionalWord fields w (u z) x) O s := by
    rw [word_congr W hW a w p _ he hx, word_mul W hW a w _ c hc x hx]
    rw [word_commute W hW fields hfields hframe O hO u s r hr hd hu hjoint hhol0 k w x hx]
    exact (coefficient_deriv O hO _ (hhol w x hx) s hs r hr hd k).symm
  intro x hx
  have hreg (w : List B) : ContDiffWithinAt ℂ k
      (fun z => directionalWord fields w (u z) x) O s :=
    ((hhol w x hx).analyticAt (hO.mem_nhds hs)).contDiffAt.contDiffWithinAt
  have hcd (i : Fin d) (b : Fin 3) (f : HyperbolicChart.Space d → ℂ) :
      HyperbolicChart.coordinateDerivative d i b f = directionalWord fields [(i,b)] f := rfl
  have hcdd (i : Fin d) (b : Fin 3) (f : HyperbolicChart.Space d → ℂ) :
      HyperbolicChart.coordinateDerivative d i b (HyperbolicChart.coordinateDerivative d i b f) =
        directionalWord fields [(i,b),(i,b)] f := rfl
  have hsumreg (i : Fin d) : ContDiffWithinAt ℂ k
      (fun z => -directionalWord fields [(i,2),(i,2)] (u z) x +
        2 * directionalWord fields [(i,2)] (u z) x -
        (Real.exp (2 * x (i,2)) : ℂ) *
          (directionalWord fields [(i,0),(i,0)] (u z) x +
           directionalWord fields [(i,1),(i,1)] (u z) x)) O s :=
    ((hreg [(i,2),(i,2)]).neg.add (contDiffWithinAt_const.mul (hreg [(i,2)]))).sub
      (contDiffWithinAt_const.mul ((hreg [(i,0),(i,0)]).add (hreg [(i,1),(i,1)])))
  change HyperbolicChart.laplacian d p x = _
  simp only [HyperbolicChart.laplacian]
  simp only [hcdd]
  simp only [hcd]
  rw [iteratedDerivWithin_fun_sum hs hO.uniqueDiffOn (fun i hi => hsumreg i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcomm [(i,2),(i,2)] x hx, hcomm [(i,2)] x hx,
    hcomm [(i,0),(i,0)] x hx, hcomm [(i,1),(i,1)] x hx]
  simp only [sub_eq_add_neg]
  rw [iteratedDerivWithin_fun_add hs hO.uniqueDiffOn
      ((hreg [(i,2),(i,2)]).neg.add (contDiffWithinAt_const.mul (hreg [(i,2)])))
      ((contDiffWithinAt_const.mul ((hreg [(i,0),(i,0)]).add (hreg [(i,1),(i,1)]))).neg),
    iteratedDerivWithin_fun_add hs hO.uniqueDiffOn
      (hreg [(i,2),(i,2)]).neg (contDiffWithinAt_const.mul (hreg [(i,2)]))]
  simp only [iteratedDerivWithin_fun_neg, iteratedDerivWithin_const_mul_field]
  rw [iteratedDerivWithin_fun_add hs hO.uniqueDiffOn
    (hreg [(i,0),(i,0)]) (hreg [(i,1),(i,1)])]

end DedekindZetaZeroFree.KPContSpatialParameterPositiveLaplacian

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.ComplexAnalysis.CompactBanachDiskSeries
section






noncomputable section
open Topology Filter
open scoped Topology

namespace DedekindZetaZeroFree.KPContCompactBanachSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem disk_series_holomorphic (f : ℂ → E) (a : ℕ → E)
    (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hseries : ∀ t : ℝ, 0 ≤ t → t < r → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall c t,
        ‖(∑ j ∈ Finset.range M, (z-c)^j • a j) - f z‖ < ε) :
    DifferentiableOn ℂ f (Metric.ball c r) ∧
      ∀ z ∈ Metric.ball c r, HasSum (fun j => (z-c)^j • a j) (f z) := by
  let F : ℕ → ℂ → E := fun M z => ∑ j ∈ Finset.range M, (z-c)^j • a j
  have hu (t : ℝ) (ht : 0 ≤ t) (htr : t < r) :
      TendstoUniformlyOn F f atTop (Metric.closedBall c t) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hseries t ht htr ε hε
    filter_upwards [eventually_ge_atTop N] with M hM z hz
    rw [dist_eq_norm_sub, norm_sub_rev]
    exact hN M hM z hz
  have hl : TendstoLocallyUniformlyOn F f atTop (Metric.ball c r) := by
    intro u hu' z hz
    have hz' : dist z c < r := hz
    obtain ⟨t,hzt,htr⟩ := exists_between hz'
    have ht : 0 ≤ t := (dist_nonneg).trans hzt.le
    refine ⟨Metric.closedBall c t, mem_nhdsWithin_of_mem_nhds ?_, (hu t ht htr) u hu'⟩
    exact mem_of_superset (Metric.isOpen_ball.mem_nhds hzt) Metric.ball_subset_closedBall
  constructor
  · apply hl.differentiableOn _ Metric.isOpen_ball
    filter_upwards with M
    apply Differentiable.differentiableOn
    apply Differentiable.fun_sum
    intro j hj
    exact ((differentiable_id.sub_const c).pow j).smul_const (a j)
  · intro z hz
    have ht : 0 ≤ dist z c := dist_nonneg
    have htr : dist z c < r := hz
    obtain ⟨t,hzt,htr'⟩ := exists_between htr
    have ht' : 0 < t := lt_of_le_of_lt ht hzt
    have hs : Tendsto (fun n => F n (c + t)) atTop (𝓝 (f (c+t))) :=
      (hu t ht'.le htr').tendsto_at
        (by simp [Complex.dist_eq,Complex.norm_real,abs_of_pos ht'])
    have hterm : Tendsto (fun n => (t : ℂ)^n • a n) atTop (𝓝 0) := by
      have hh := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
      simpa [F,Finset.sum_range_succ] using hh
    obtain ⟨B,hB⟩ := (hterm.norm).bddAbove_range
    have hb (n : ℕ) : ‖(t : ℂ)^n • a n‖ ≤ B := hB (Set.mem_range_self n)
    have hn : Summable (fun n => ‖(z-c)^n • a n‖) := by
      have hratio : ‖z-c‖ / t < 1 :=
        (div_lt_one ht').mpr (by simpa [dist_eq_norm] using hzt)
      have hratio0 : 0 ≤ ‖z-c‖ / t := div_nonneg (norm_nonneg _) ht'.le
      have hgeom : Summable (fun n => B * (‖z-c‖ / t)^n) :=
        (summable_geometric_of_lt_one hratio0 hratio).mul_left B
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hgeom
      intro n
      have hh := mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hratio0 n)
      rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht',div_pow] at hh
      rw [norm_smul,norm_pow]
      have heq : t^n * ‖a n‖ * (‖z-c‖^n / t^n) = ‖z-c‖^n * ‖a n‖ := by
        field_simp
      rw [heq] at hh
      simpa only [div_pow] using hh
    apply (hasSum_iff_tendsto_nat_of_summable_norm hn).mpr
    exact (hu (dist z c) ht htr).tendsto_at (by simp)

theorem compact_pointwise_series {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℂ → C(X,ℂ)) (a : ℕ → C(X,ℂ)) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hseries : ∀ t : ℝ, 0 ≤ t → t < r → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall c t, ∀ x : X,
        ‖(∑ j ∈ Finset.range M, (z-c)^j * a j x) - f z x‖ < ε) :
    DifferentiableOn ℂ f (Metric.ball c r) ∧
      (∀ z ∈ Metric.ball c r, HasSum (fun j => (z-c)^j • a j) (f z)) ∧
      (∀ t : ℝ, 0 ≤ t → t < r → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall c t,
          ‖(∑ j ∈ Finset.range M, (z-c)^j • a j) - f z‖ < ε) := by
  have hs : ∀ t : ℝ, 0 ≤ t → t < r → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall c t,
        ‖(∑ j ∈ Finset.range M, (z-c)^j • a j) - f z‖ < ε := by
    intro t ht htr ε hε
    obtain ⟨N,hN⟩ := hseries t ht htr ε hε
    refine ⟨N,fun M hM z hz => (ContinuousMap.norm_lt_iff _ hε).mpr ?_⟩
    intro x
    simpa using hN M hM z hz x
  exact ⟨(disk_series_holomorphic f a c r hr hs).1,
    (disk_series_holomorphic f a c r hr hs).2, hs⟩

end DedekindZetaZeroFree.KPContCompactBanachSeries

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Integration.DominatedSecondDifferentiation
section







namespace DedekindZetaZeroFree.SourceSheet.Differentiation
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff

structure TwoDerivativeData {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : ℕ → ℝ → Y → ℂ) : Prop where
  measurable : ∀ j ≤ 2, ∀ t, AEStronglyMeasurable (f j t) μ
  derivative : ∀ j < 2, ∀ y t, HasDerivAt (fun u => f j u y) (f (j + 1) t y) t
  continuous_two : ∀ y, Continuous (fun t => f 2 t y)
  local_bound : ∀ t : ℝ, ∃ s ∈ 𝓝 t, ∃ B : Y → ℝ,
    Integrable B μ ∧ ∀ᵐ y ∂μ, ∀ u ∈ s, ∀ j ≤ 2, ‖f j u y‖ ≤ B y

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f : ℕ → ℝ → Y → ℂ}

lemma TwoDerivativeData.integrable (h : TwoDerivativeData μ f) (j : ℕ)
    (hj : j ≤ 2) (t : ℝ) : Integrable (f j t) μ := by
  obtain ⟨s, hs, B, hB, hb⟩ := h.local_bound t
  exact hB.mono' (h.measurable j hj t)
    (hb.mono fun y hy => hy t (mem_of_mem_nhds hs) j hj)

lemma TwoDerivativeData.hasDerivAt_integral (h : TwoDerivativeData μ f)
    (j : ℕ) (hj : j < 2) (t : ℝ) :
    HasDerivAt (fun u => ∫ y, f j u y ∂μ) (∫ y, f (j + 1) t y ∂μ) t := by
  obtain ⟨s, hs, B, hB, hb⟩ := h.local_bound t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall (h.measurable j (by omega)))
    (h.integrable j (by omega) t) (h.measurable (j + 1) (by omega) t)
    (hb.mono fun y hy u hu => hy u hu (j + 1) (by omega)) hB
    (Eventually.of_forall fun y u _ => h.derivative j hj y u)).2

lemma TwoDerivativeData.continuous_integral_two (h : TwoDerivativeData μ f) :
    Continuous (fun t => ∫ y, f 2 t y ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨s, hs, B, hB, hb⟩ := h.local_bound t
  apply continuousAt_of_dominated
    (Eventually.of_forall (h.measurable 2 le_rfl))
    (mem_of_superset hs fun u hu => hb.mono fun y hy => hy u hu 2 le_rfl) hB
  exact Eventually.of_forall fun y => (h.continuous_two y).continuousAt

theorem TwoDerivativeData.integral_calculus (h : TwoDerivativeData μ f) :
    ContDiff ℝ 2 (fun t => ∫ y, f 0 t y ∂μ) ∧
    ∀ j ≤ 2, ∀ t, iteratedDeriv j (fun u => ∫ y, f 0 u y ∂μ) t =
      ∫ y, f j t y ∂μ := by
  have hd0 : deriv (fun u => ∫ y, f 0 u y ∂μ) =
      (fun u => ∫ y, f 1 u y ∂μ) :=
    funext fun t => (h.hasDerivAt_integral 0 (by omega) t).deriv
  have hd1 : deriv (fun u => ∫ y, f 1 u y ∂μ) =
      (fun u => ∫ y, f 2 u y ∂μ) :=
    funext fun t => (h.hasDerivAt_integral 1 (by omega) t).deriv
  constructor
  · rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h.hasDerivAt_integral 0 (by omega) t).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hd0, contDiff_one_iff_deriv, hd1]
      exact ⟨fun t => (h.hasDerivAt_integral 1 (by omega) t).differentiableAt,
        h.continuous_integral_two⟩
  · intro j hj t
    interval_cases j <;> simp [iteratedDeriv_succ, hd0, hd1]
end
end DedekindZetaZeroFree.SourceSheet.Differentiation

end

-- Begin source: DedekindZetaZeroFree.Analysis.Meromorphic.GlobalGermUniqueness
section







noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.GlobalScalarPin

 theorem germ_eq_of_open_agreement (a b : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsPreconnected U)
    (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U)
    (ha : MeromorphicOn a U) (hb : MeromorphicOn b U)
    (hag : Set.EqOn a b V) (z : ℂ) (hz : z ∈ U) :
    a =ᶠ[𝓝[≠] z] b := by
  obtain ⟨w, hw⟩ := hne
  have heq : a =ᶠ[𝓝[≠] w] b :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hV.mem_nhds hw)).mono
      (fun s hs => hag hs)
  have hwtop : meromorphicOrderAt (a - b) w = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [heq] with s hs
    exact sub_eq_zero.mpr hs
  have hztop := (ha.sub hb).meromorphicOrderAt_eq_top_of_isPreconnected
    hU (hVU hw) hz hwtop
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hztop] with s hs
  exact sub_eq_zero.mp hs

end DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.GlobalScalarPin

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.HolomorphicKernels.RectangularCauchyOperators
section







noncomputable section
open scoped BigOperators Topology
open Filter Set Complex MeasureTheory
open Classical
namespace DedekindZetaZeroFree.ComplexAnalysis.KernelTaylor.CauchyOperators
variable (w : ℂ) (R : ℝ)

def circleLift (g : C(Metric.sphere w R, ℂ)) (t : ℂ) : ℂ :=
  if ht : t ∈ Metric.sphere w R then g ⟨t, ht⟩ else 0

lemma circleLift_eq (g : C(Metric.sphere w R, ℂ)) (t : Metric.sphere w R) :
    circleLift w R g t = g t := by
  unfold circleLift
  rw [dite_eq_left t.property]

lemma circleLift_continuousOn (g : C(Metric.sphere w R, ℂ)) :
    ContinuousOn (circleLift w R g) (Metric.sphere w R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert g.continuous using 1
  funext t
  exact circleLift_eq w R g t

lemma kernel_continuousOn (hR : 0 < R) (g : C(Metric.sphere w R, ℂ)) (q : ℕ) :
    ContinuousOn (fun t => (t-w)⁻¹^q * (t-w)⁻¹ * circleLift w R g t)
      (Metric.sphere w R) := by
  apply ContinuousOn.mul
  · apply ContinuousOn.mul
    · apply ContinuousOn.pow
      apply ContinuousOn.inv₀ (by fun_prop)
      intro t ht
      intro he
      have : t = w := sub_eq_zero.mp he
      subst t
      exact hR.ne' (by simpa using ht.symm)
    · apply ContinuousOn.inv₀ (by fun_prop)
      intro t ht he
      have : t = w := sub_eq_zero.mp he
      subst t
      exact hR.ne' (by simpa using ht.symm)
  · exact circleLift_continuousOn w R g

def circleCoeff (q : ℕ) (g : C(Metric.sphere w R, ℂ)) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ * ∮ t in C(w,R),
    (t-w)⁻¹^q * (t-w)⁻¹ * circleLift w R g t

lemma circleCoeff_add (hR : 0 < R) (q : ℕ) (g h : C(Metric.sphere w R, ℂ)) :
    circleCoeff w R q (g+h) = circleCoeff w R q g + circleCoeff w R q h := by
  unfold circleCoeff
  rw [← mul_add]
  congr 1
  rw [← circleIntegral.integral_add
    ((kernel_continuousOn w R hR g q).circleIntegrable hR.le)
    ((kernel_continuousOn w R hR h q).circleIntegrable hR.le)]
  apply circleIntegral.integral_congr hR.le
  intro t ht
  simp only [circleLift, dite_eq_left ht, ContinuousMap.add_apply, mul_add]

lemma circleCoeff_smul (hR : 0 < R) (q : ℕ) (c : ℂ) (g : C(Metric.sphere w R, ℂ)) :
    circleCoeff w R q (c • g) = c • circleCoeff w R q g := by
  unfold circleCoeff
  simp only [smul_eq_mul]
  rw [mul_left_comm c, ← circleIntegral.integral_const_mul c]
  congr 1
  apply circleIntegral.integral_congr hR.le
  intro t ht
  simp only [circleLift, dite_eq_left ht, ContinuousMap.smul_apply, smul_eq_mul]
  ring

lemma circleCoeff_bound (hR : 0 < R) (q : ℕ) (g : C(Metric.sphere w R, ℂ)) :
    ‖circleCoeff w R q g‖ ≤ R⁻¹^q * ‖g‖ := by
  have hb := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c := w) (R := R) (C := R⁻¹^q * R⁻¹ * ‖g‖) hR.le
    (f := fun t => (t-w)⁻¹^q * (t-w)⁻¹ * circleLift w R g t)
  have he : R * (R⁻¹^q * R⁻¹ * ‖g‖) = R⁻¹^q * ‖g‖ := by
    field_simp
  rw [← he]
  apply hb
  intro t ht
  have hn : ‖t-w‖ = R := by simpa [dist_eq_norm] using ht
  simp only [norm_mul, norm_pow, norm_inv, hn, circleLift, dite_eq_left ht]
  gcongr
  exact ContinuousMap.norm_coe_le_norm g ⟨t, ht⟩

def circleCoeffCLM (hR : 0 < R) (q : ℕ) : C(Metric.sphere w R, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := circleCoeff w R q
      map_add' := circleCoeff_add w R hR q
      map_smul' := circleCoeff_smul w R hR q }
    (R⁻¹^q) (circleCoeff_bound w R hR q)

end DedekindZetaZeroFree.ComplexAnalysis.KernelTaylor.CauchyOperators

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.CauchyCenterContinuity
section






noncomputable section
open scoped Topology
open Complex
namespace DedekindZetaZeroFree.ResidueContinuity
open ComplexAnalysis.KernelTaylor.CauchyOperators

variable {X : Type*} [TopologicalSpace X]

theorem continuous_center_of_continuous_circle
    (N : ℂ → X → ℂ) (r t : ℝ) (ht : 0 < t) (htr : t < r)
    (hN : ∀ x, AnalyticOnNhd ℂ (fun z => N z x) (Metric.ball 0 r))
    (hc : Continuous (fun p : Metric.sphere (0 : ℂ) t × X => N p.1 p.2)) :
    Continuous (N 0) := by
  let boundary : X → C(Metric.sphere (0 : ℂ) t, ℂ) := fun x =>
    ⟨fun z => N z x, hc.comp (continuous_id.prodMk continuous_const)⟩
  have hboundary : Continuous boundary := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hc.comp continuous_swap
  have heq (x : X) : circleCoeffCLM 0 t ht 0 (boundary x) = N 0 x := by
    have hi := (kernel_continuousOn 0 t ht (boundary x) 0).circleIntegrable ht.le
    have hd : DifferentiableOn ℂ (fun z => N z x) (Metric.closedBall 0 t) :=
      (hN x).differentiableOn.mono (Metric.closedBall_subset_ball htr)
    have hC := hd.circleIntegral_sub_inv_smul (Metric.mem_ball_self ht)
    change circleCoeff 0 t 0 (boundary x) = _
    unfold circleCoeff
    have he : (∮ z in C(0, t), (z - 0)⁻¹ ^ 0 * (z - 0)⁻¹ *
        circleLift 0 t (boundary x) z) =
        ∮ z in C(0, t), (z - 0)⁻¹ • N z x := by
      apply circleIntegral.integral_congr ht.le
      intro z hz
      dsimp only
      rw [show circleLift 0 t (boundary x) z = (boundary x) ⟨z, hz⟩ from
        circleLift_eq 0 t (boundary x) ⟨z, hz⟩]
      simp only [pow_zero, one_mul, smul_eq_mul]
      rfl
    rw [he, hC]
    simp only [smul_eq_mul]
    exact inv_mul_cancel_left₀ (by
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) _
  exact ((circleCoeffCLM 0 t ht 0).continuous.comp hboundary).congr heq

end DedekindZetaZeroFree.ResidueContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Complex.CauchyJointContinuity
section






noncomputable section
open scoped Topology
open Complex
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity
open ComplexAnalysis.KernelTaylor.CauchyOperators
variable {X : Type*} [TopologicalSpace X]

theorem joint_on_ball_of_continuous_circle
    (f : ℂ → X → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ x, DifferentiableOn ℂ (fun z => f z x) (Metric.closedBall c R))
    (hc : Continuous (fun p : Metric.sphere c R × X => f p.1 p.2)) :
    Continuous (fun p : Metric.ball c R × X => f p.1 p.2) := by
  let weighted : Metric.ball c R × X → C(Metric.sphere c R, ℂ) := fun p =>
    ⟨fun z => ((z : ℂ) - c) / ((z : ℂ) - p.1.val) * f z p.2, by
      have hn : ∀ z : Metric.sphere c R, (z : ℂ) - p.1.val ≠ 0 := by
        intro z hz
        have he : (z : ℂ) = p.1.val := sub_eq_zero.mp hz
        have hs := z.property
        rw [he] at hs
        exact (ne_of_lt p.1.property) hs
      exact ((continuous_subtype_val.sub continuous_const).div
        (continuous_subtype_val.sub continuous_const) hn).mul
        (hc.comp (continuous_id.prodMk continuous_const))⟩
  have hweighted : Continuous weighted := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hn : ∀ p : (Metric.ball c R × X) × Metric.sphere c R,
        (p.2 : ℂ) - p.1.1.val ≠ 0 := by
      intro p hz
      have he : (p.2 : ℂ) = p.1.1.val := sub_eq_zero.mp hz
      have hs := p.2.property
      rw [he] at hs
      exact (ne_of_lt p.1.1.property) hs
    exact (((continuous_subtype_val.comp continuous_snd).sub continuous_const).div
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))) hn).mul
      (hc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have heq (p : Metric.ball c R × X) :
      circleCoeffCLM c R hR 0 (weighted p) = f p.1 p.2 := by
    have hi := (kernel_continuousOn c R hR (weighted p) 0).circleIntegrable hR.le
    have hC := (hf p.2).circleIntegral_sub_inv_smul p.1.property
    change circleCoeff c R 0 (weighted p) = _
    unfold circleCoeff
    have he : (∮ z in C(c, R), (z - c)⁻¹ ^ 0 * (z - c)⁻¹ *
        circleLift c R (weighted p) z) =
        ∮ z in C(c, R), (z - p.1.val)⁻¹ • f z p.2 := by
      apply circleIntegral.integral_congr hR.le
      intro z hz
      dsimp only
      rw [show circleLift c R (weighted p) z = (weighted p) ⟨z, hz⟩ from
        circleLift_eq c R (weighted p) ⟨z, hz⟩]
      have hzc : z - c ≠ 0 := by
        intro he
        have hz' : z = c := sub_eq_zero.mp he
        subst z
        exact hR.ne' (by simpa using hz.symm)
      simp only [weighted, pow_zero, one_mul, smul_eq_mul, ContinuousMap.coe_mk,
        div_eq_mul_inv]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hzc, one_mul]
    rw [he, hC]
    simp only [smul_eq_mul]
    exact inv_mul_cancel_left₀ (by
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) _
  exact ((circleCoeffCLM c R hR 0).continuous.comp hweighted).congr heq

theorem joint_continuousOn_ball_of_continuous_circle
    (f : ℂ → X → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ x, DifferentiableOn ℂ (fun z => f z x) (Metric.closedBall c R))
    (hc : Continuous (fun p : Metric.sphere c R × X => f p.1 p.2)) :
    ContinuousOn (fun p : ℂ × X => f p.1 p.2) (Metric.ball c R ×ˢ Set.univ) := by
  have hj := joint_on_ball_of_continuous_circle f c R hR hf hc
  apply continuousOn_iff_continuous_restrict.mpr
  let k : (Metric.ball c R ×ˢ (Set.univ : Set X)) → Metric.ball c R × X :=
    fun p => (⟨p.val.1, p.property.1⟩, p.val.2)
  have hk : Continuous k :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p => p.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hj.comp hk

end DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarGerms.CompactTaylorExpansion
section






noncomputable section
open scoped Topology NNReal
open Complex Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms
open ComplexAnalysis.KernelTaylor.CauchyOperators
variable {X : Type*} [TopologicalSpace X]

theorem scalar_cauchy_coefficients_radius_independent
    (f : ℂ → ℂ) (ρ : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ))
    (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (htρ : t < ρ) (huρ : u < ρ)
    (n : ℕ) : (cauchyPowerSeries f 0 t).coeff n =
      (cauchyPowerSeries f 0 u).coeff n := by
  have hpt := (hf.differentiableOn.mono
    (Metric.closedBall_subset_ball htρ)).hasFPowerSeriesOnBall
      (R := ⟨t, ht.le⟩) ht
  have hpu := (hf.differentiableOn.mono
    (Metric.closedBall_subset_ball huρ)).hasFPowerSeriesOnBall
      (R := ⟨u, hu.le⟩) hu
  have he := hpt.hasFPowerSeriesAt.eq_formalMultilinearSeries hpu.hasFPowerSeriesAt
  exact congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he

end DedekindZetaZeroFree.EisensteinSmoothGerms

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EnergyEstimates.InvariantFlowCaccioppoli
section








noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.Caccioppoli
variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

 theorem cutoff_young (χ dχ : ℝ) (u du : ℂ) :
    |2 * χ * dχ * (star u * du).re| ≤
      (χ ^ 2 * ‖du‖ ^ 2) / 2 + 2 * dχ ^ 2 * ‖u‖ ^ 2 := by
  have hp : |(star u * du).re| ≤ ‖u‖ * ‖du‖ := by
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hm := mul_le_mul_of_nonneg_left hp (abs_nonneg (2 * χ * dχ))
  have hs := sq_nonneg (|χ| * ‖du‖ - 2 * |dχ| * ‖u‖)
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hm ⊢
  nlinarith [sq_abs χ, sq_abs dχ]

 theorem finite_energy_of_cutoff_bound
    (e : X → ℝ) (he : Measurable e) (he0 : ∀ x, 0 ≤ e x)
    (χ : ℕ → X → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hχlim : ∀ x, Filter.Tendsto (fun n => χ n x) Filter.atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => χ n x ^ 2 * e x) μ)
    (M : ℝ) (hM : ∀ n, (∫ x, χ n x ^ 2 * e x ∂μ) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (e x) ∂μ) < ⊤ := by
  have hlim (x : X) : Filter.Tendsto
      (fun n => ENNReal.ofReal (χ n x ^ 2 * e x)) Filter.atTop
      (𝓝 (ENNReal.ofReal (e x))) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hχlim x).pow 2).mul_const (e x))
    simp only [one_pow, one_mul] at hh
    change Filter.Tendsto (fun n => ENNReal.ofReal (χ n x ^ 2 * e x))
      Filter.atTop (𝓝 (ENNReal.ofReal (e x))) at hh
    exact hh
  calc
    _ = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (χ n x ^ 2 * e x)) Filter.atTop ∂μ := by
      apply lintegral_congr
      intro x
      exact (hlim x).liminf_eq.symm
    _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (χ n x ^ 2 * e x) ∂μ) Filter.atTop :=
      lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (((hχ n).pow_const 2).mul he))
    _ ≤ ENNReal.ofReal M := by
      apply Filter.liminf_le_of_frequently_le'
      apply Filter.Eventually.frequently
      apply Filter.Eventually.of_forall
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
        (Filter.Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (he0 x)))]
      exact ENNReal.ofReal_le_ofReal (hM n)
    _ < ⊤ := ENNReal.ofReal_lt_top

end DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.Caccioppoli

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Meromorphic.SimplePoleOrderAndPrincipalPart
section







noncomputable section
open Filter
open scoped Topology
namespace DedekindZetaZeroFree.ResidueContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem order_ge_neg_one_of_clearing {f N : ℂ → E} {c : ℂ}
    (hf : MeromorphicAt f c) (hN : AnalyticAt ℂ N c)
    (he : N =ᶠ[𝓝[≠] c] (fun s => (s - c) • f s)) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt f c := by
  have ho := hN.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_congr he] at ho
  change 0 ≤ meromorphicOrderAt ((fun s => s - c) • f) c at ho
  rw [meromorphicOrderAt_smul
    (show MeromorphicAt (fun s : ℂ => s - c) c from
      (analyticAt_id.sub (analyticAt_const (v := c))).meromorphicAt) hf,
    meromorphicOrderAt_id_sub_const] at ho
  cases h : meromorphicOrderAt f c with
  | top => exact le_top
  | coe n =>
    rw [h] at ho
    have hn : (0 : ℤ) ≤ 1 + n := by exact_mod_cast ho
    exact WithTop.coe_le_coe.mpr (show (-1 : ℤ) ≤ n by omega)

end DedekindZetaZeroFree.ResidueContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.InvariantFlows.L2IntegrationByParts
section










noncomputable section
open MeasureTheory Set
namespace DedekindZetaZeroFree.FourierContinuation.ResidualGlobalFlowIBP
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [SecondCountableTopology X] {μ : Measure X} [SigmaFinite μ]

theorem integral_stationary_derivative_zero
    (a : ℝ → X ≃ₜ X) (ha : Continuous (Function.uncurry (fun t x => a t x)))
    (ha0 : ∀ x, a 0 x = x) (hμ : ∀ t, MeasurePreserving (a t) μ μ)
    (f df : X → ℂ) (hdf : Continuous df) (hfI : Integrable f μ)
    (hdfI : Integrable df μ)
    (hderiv : ∀ t x, HasDerivAt (fun s => f (a s x)) (df (a t x)) t) :
    (∫ x, df x ∂μ) = 0 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hpres : MeasurePreserving (fun p : ℝ × X => (p.1, a p.1 p.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product ha.measurable
      (Filter.Eventually.of_forall fun t => (hμ t).map_eq)
  have hj : Integrable (fun p : ℝ × X => df (a p.1 p.2)) (ν.prod μ) :=
    hpres.integrable_comp_of_integrable (hdfI.comp_snd ν)
  have hpoint (x : X) : (∫ t in Ioc (0 : ℝ) 1, df (a t x)) = f (a 1 x) - f x := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun t : ℝ => df (a t x)) :=
      hdf.comp (ha.comp (continuous_id.prodMk continuous_const))
    simpa only [ha0] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t x) (hcont.intervalIntegrable 0 1)
  have hint : (∫ t in Ioc (0 : ℝ) 1, ∫ x, df (a t x) ∂μ) = 0 := by
    rw [integral_integral_swap hj]
    simp_rw [hpoint]
    change (∫ x, (f ∘ a 1) x - f x ∂μ) = 0
    rw [integral_sub ((hμ 1).integrable_comp_of_integrable hfI) hfI]
    exact sub_eq_zero.mpr ((hμ 1).integral_comp (a 1).measurableEmbedding f)
  have heq (t : ℝ) : (∫ x, df (a t x) ∂μ) = ∫ x, df x ∂μ :=
    (hμ t).integral_comp (a t).measurableEmbedding df
  simp_rw [heq] at hint
  simpa using hint

theorem invariant_flow_l2_ibp
    (a : ℝ → X ≃ₜ X) (ha : Continuous (Function.uncurry (fun t x => a t x)))
    (ha0 : ∀ x, a 0 x = x) (hμ : ∀ t, MeasurePreserving (a t) μ μ)
    (u du v dv : X → ℂ) (hu : Continuous u) (hdu : Continuous du)
    (hv : Continuous v) (hdv : Continuous dv)
    (hu2 : MemLp u 2 μ) (hdu2 : MemLp du 2 μ)
    (hv2 : MemLp v 2 μ) (hdv2 : MemLp dv 2 μ)
    (hud : ∀ t x, HasDerivAt (fun s => u (a s x)) (du (a t x)) t)
    (hvd : ∀ t x, HasDerivAt (fun s => v (a s x)) (dv (a t x)) t) :
    (∫ x, star (du x) * v x ∂μ) = -(∫ x, star (u x) * dv x ∂μ) := by
  have hi0 : Integrable (fun x => star (u x) * v x) μ := hu2.star.integrable_mul hv2
  have hi1 : Integrable (fun x => star (du x) * v x) μ := hdu2.star.integrable_mul hv2
  have hi2 : Integrable (fun x => star (u x) * dv x) μ := hu2.star.integrable_mul hdv2
  have hz := integral_stationary_derivative_zero a ha ha0 hμ
    (fun x => star (u x) * v x)
    (fun x => star (du x) * v x + star (u x) * dv x)
    ((hdu.star.mul hv).add (hu.star.mul hdv)) hi0 (hi1.add hi2)
    (fun t x => (hud t x).star.mul (hvd t x))
  rw [integral_add hi1 hi2] at hz
  exact eq_neg_of_add_eq_zero_left hz

end DedekindZetaZeroFree.FourierContinuation.ResidualGlobalFlowIBP

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.TopologicalVectorSpaces.FiniteDimensionalIntersections
section







noncomputable section
set_option linter.style.haveILetI false
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration

theorem finite_stage_intersection_closed
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    (A T : Submodule ℂ V) [FiniteDimensional ℂ T]
    (S : Submodule ℂ V) (hAT : A ≤ T) :
    IsClosed ((A ⊓ S : Submodule ℂ V) : Set V) := by
  haveI : FiniteDimensional ℂ (A ⊓ S : Submodule ℂ V) :=
    Submodule.finiteDimensional_of_le (le_trans inf_le_left hAT)
  exact Submodule.closed_of_finiteDimensional (A ⊓ S)

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.ComplexCoordinateBoxes
section






namespace DedekindZetaZeroFree.CorrectionFactors.Contour

theorem isOpen_box (a b c : ℝ) :
    IsOpen {x : ℂ × ℂ × ℂ | a < x.1.re ∧ b < x.2.1.re ∧ c < x.2.2.re} := by
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_fst.comp continuous_snd))).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_snd.comp continuous_snd))))

end DedekindZetaZeroFree.CorrectionFactors.Contour

end

-- Begin source: DedekindZetaZeroFree.Analysis.Gamma.ElementaryNormBounds
section






/-
Adapted from openai/math, commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`,
`lean/OAI/NumberTheory/CubicMoment/Estimates/GammaElementaryGrowth.lean`.
Upstream namespace: `OAI.CubicFirstMoment`. Namespace and imports changed. Upstream supplies no additional
copyright/authorship header or NOTICE file for this source.

The upstream repository distributes this source under Apache License 2.0;
the complete upstream LICENSE is reproduced below.
-/

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory Set

lemma gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma gamma_norm_le_add_nat {s : ℂ} (hs : 1 ≤ |s.im|) (n : ℕ) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s+n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have him : (s+(n:ℂ)).im = s.im := by simp
    have hn : 1 ≤ ‖s+(n:ℂ)‖ := hs.trans (by simpa using Complex.abs_im_le_norm (s+(n:ℂ)))
    have hne : s+(n:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hn)
    calc
      _ ≤ ‖Complex.Gamma (s+n)‖ := ih
      _ ≤ ‖s+(n:ℂ)‖*‖Complex.Gamma (s+n)‖ :=
        le_mul_of_one_le_left (_root_.norm_nonneg _) hn
      _ = ‖Complex.Gamma (s+(n+1:ℕ))‖ := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]

lemma complex_sin_norm_le_exp_im (s : ℂ) :
    ‖Complex.sin s‖ ≤ Real.exp |s.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have hp : ‖Complex.exp (-s*Complex.I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using le_abs_self s.im
  have hm : ‖Complex.exp (s*Complex.I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using neg_le_abs s.im
  have hd := (norm_sub_le (Complex.exp (-s*Complex.I)) (Complex.exp (s*Complex.I))).trans
    (add_le_add hp hm)
  norm_num
  simp only [neg_mul] at hd
  linarith

lemma gamma_real_interval_bound {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, Real.Gamma x ≤ M := by
  have hc : ContinuousOn (fun x : ℝ => Complex.Gamma (x:ℂ)) (Icc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply (Complex.continuousAt_Gamma (x:ℂ) ?_).comp Complex.continuous_ofReal.continuousAt
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at hr
    have : (0:ℝ) ≤ n := by positivity
    linarith [hx.1]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx
  exact (Complex.re_le_norm (Complex.Gamma (x:ℂ))).trans ((hM x hx).trans (le_max_left _ _))

end

end DedekindZetaZeroFree

end
