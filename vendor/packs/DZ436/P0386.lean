-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import DZ436.P0265
public import DZ436.P0273
public import DZ436.P0309
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.SpectralCoordinateAndPoleOrders
section








namespace DedekindZetaZeroFree.KPContinuation

noncomputable section

def spectralDomain : Set ℂ := {s | -(1 : ℝ) / 6 < s.re}

theorem spectralDomain_isOpen : IsOpen spectralDomain := by
  exact isOpen_lt continuous_const Complex.continuous_re

theorem spectralDomain_isConnected : IsConnected spectralDomain := by
  apply (convex_halfSpace_gt (f := Complex.re)
    ⟨fun x y => by simp, fun a x => by simp⟩ (-(1 : ℝ) / 6)).isConnected
  exact ⟨0, by norm_num [spectralDomain]⟩

theorem convergenceHalfPlane_subset_spectralDomain :
    {s : ℂ | (1 : ℝ) / 3 < s.re} ⊆ spectralDomain := by
  intro s hs
  dsimp [spectralDomain] at *
  linarith

theorem exceptionalBall_subset_spectralDomain :
    Metric.ball (0 : ℂ) ((1 : ℝ) / 6) ⊆ spectralDomain := by
  intro s hs
  have hn : ‖s‖ < (1 : ℝ) / 6 := by simpa using hs
  have hr := Complex.abs_re_le_norm s
  dsimp [spectralDomain]
  have h := neg_lt_of_abs_lt (lt_of_le_of_lt hr hn)
  linarith

end
end DedekindZetaZeroFree.KPContinuation

section

namespace DedekindZetaZeroFree.KPContinuation

noncomputable section

def spectralCoordinate (d : ℤ) (s : ℂ) : ℂ :=
  (d : ℂ) * (1 - ((1 : ℂ) / 3 + 2 * s) ^ 2)

def thresholdRay (d : ℤ) : Set ℂ := {μ | μ.im = 0 ∧ (d : ℝ) ≤ μ.re}

theorem spectralCoordinate_avoids_thresholdRay (d : ℤ) (hd : 0 < d) :
    spectralCoordinate d '' spectralDomain ⊆ (thresholdRay d)ᶜ := by
  rintro _ ⟨s, hs, rfl⟩ hμ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let u : ℂ := (1 : ℂ) / 3 + 2 * s
  have hu : 0 < u.re := by
    dsimp [u]
    norm_num
    have hs' : -(1 : ℝ) / 6 < s.re := hs
    linarith
  change ((d : ℂ) * (1 - u ^ 2)).im = 0 ∧
    (d : ℝ) ≤ ((d : ℂ) * (1 - u ^ 2)).re at hμ
  have hi : (d : ℝ) * (-(2 * u.re * u.im)) = 0 := by
    have h := hμ.1
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_im,
      Complex.sub_re, Complex.one_im, Complex.one_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, zero_add, mul_zero, add_zero] at h
    nlinarith [h]
  have hui : u.im = 0 := by
    have hz := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hdR)
    have hz' : u.re * u.im = 0 := by linarith
    exact (mul_eq_zero.mp hz').resolve_left (ne_of_gt hu)
  have hr : (d : ℝ) ≤ (d : ℝ) * (1 - u.re ^ 2) := by
    have h := hμ.2
    simpa only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.one_re, Complex.intCast_re, Complex.intCast_im, hui,
      zero_mul, mul_zero, sub_zero] using h
  nlinarith [mul_pos hdR (sq_pos_of_pos hu)]

theorem spectralCoordinate_zero (d : ℤ) :
    spectralCoordinate d 0 = 8 * (d : ℂ) / 9 := by
  unfold spectralCoordinate
  ring

theorem spectralCoordinate_hasDerivAt (d : ℤ) (s : ℂ) :
    HasDerivAt (spectralCoordinate d) (-4 * (d : ℂ) * ((1 : ℂ) / 3 + 2 * s)) s := by
  unfold spectralCoordinate
  have h := ((hasDerivAt_id s).const_mul (2 : ℂ)).const_add ((1 : ℂ) / 3)
  convert ((h.pow 2).const_sub (1 : ℂ)).const_mul (d : ℂ) using 1
  · ext z
    simp
  · simp only [id_eq, Nat.cast_ofNat, pow_one, mul_one]
    ring

theorem spectralCoordinate_deriv_zero (d : ℤ) (hd : 0 < d) :
    deriv (spectralCoordinate d) 0 = -4 * (d : ℂ) / 3 ∧
      deriv (spectralCoordinate d) 0 ≠ 0 := by
  have he : deriv (spectralCoordinate d) 0 = -4 * (d : ℂ) / 3 := by
    rw [(spectralCoordinate_hasDerivAt d 0).deriv]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  exact div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt hd)) (by norm_num)

theorem spectralCoordinate_deriv_ne_zero (d : ℤ) (hd : 0 < d)
    (s : ℂ) (hs : s ∈ spectralDomain) :
    deriv (spectralCoordinate d) s ≠ 0 := by
  rw [(spectralCoordinate_hasDerivAt d s).deriv]
  apply mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt hd))
  intro hz
  have hr := congrArg Complex.re hz
  norm_num at hr
  have hs' : -(1 : ℝ) / 6 < s.re := hs
  linarith

end
end DedekindZetaZeroFree.KPContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.LocallyFinitePoleGeometry
section






noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourcePoleGeometry

def IsolatedPoles (O P : Set ℂ) : Prop :=
  ∀ z ∈ O, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ O ∧
    ∀ s ∈ Metric.ball z r, s ∈ P → s = z

theorem IsolatedPoles.mono {O P Q : Set ℂ} (hP : IsolatedPoles O P)
    (hQP : Q ⊆ P) : IsolatedPoles O Q := by
  intro z hz
  obtain ⟨r, hr, hb, hi⟩ := hP z hz
  exact ⟨r, hr, hb, fun s hs hq => hi s hs (hQP hq)⟩

theorem IsolatedPoles.union {O P Q : Set ℂ}
    (hP : IsolatedPoles O P) (hQ : IsolatedPoles O Q) :
    IsolatedPoles O (P ∪ Q) := by
  intro z hz
  obtain ⟨r, hr, hb, hi⟩ := hP z hz
  obtain ⟨t, ht, -, hj⟩ := hQ z hz
  refine ⟨min r t, lt_min hr ht,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hb, ?_⟩
  intro s hs hp
  rcases hp with hp | hp
  · exact hi s (Metric.ball_subset_ball (min_le_left _ _) hs) hp
  · exact hj s (Metric.ball_subset_ball (min_le_right _ _) hs) hp

end DedekindZetaZeroFree.ResidueContinuity.ScalarSourcePoleGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ClearedResidueReconstruction
section







noncomputable section
open scoped Topology Classical
open Filter

namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualRaisingContinuationPin

theorem cleared_identity_on_open {f k a d : ℂ → ℂ} {O V C : Set ℂ}
    (hf : MeromorphicOn f O) (hk : MeromorphicOn k O)
    (hO : IsPreconnected O) (hV : IsOpen V) (hVO : V ⊆ O)
    (hVne : V.Nonempty) (hagree : Set.EqOn f k V)
    (hC : IsOpen C) (hCO : C ⊆ O)
    (ha : ContinuousOn a C) (hd : ContinuousOn d C)
    (hfa : ∀ z ∈ C, z ≠ 0 → a z = z * f z)
    (hkd : ∀ z ∈ C, z ≠ 0 → d z = z * k z) :
    Set.EqOn a d C := by
  intro s hs
  have heq := KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    hf hk hO hV hVO hVne hagree (hCO hs)
  have hn : ∀ᶠ z in 𝓝[≠] s, z ≠ 0 := by
    by_cases h : s = 0
    · subst s
      exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (continuousAt_id.eventually_ne h)
  have had : a =ᶠ[𝓝[≠] s] d := by
    filter_upwards [heq, hn, nhdsWithin_le_nhds (hC.mem_nhds hs)] with z hz hn hc
    rw [hfa z hc hn, hkd z hc hn, hz]
  exact tendsto_nhds_unique
    (((ha.continuousAt (hC.mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds).congr' had)
    ((hd.continuousAt (hC.mem_nhds hs)).tendsto.mono_left nhdsWithin_le_nhds)

end DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualRaisingContinuationPin

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FriedrichsTestLaplacianExtension
section








noncomputable section
namespace DedekindZetaZeroFree

private theorem closedGradient_test_inner_eq
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (δ : V →ₗ.[ℂ] H)
    (hclosable : D.IsClosable) (hformal : D.IsFormalAdjoint δ)
    (himage : ∀ f : D.domain, D f ∈ δ.domain) (f : D.domain) (v : D.closure.domain) :
    inner ℂ (D.closure ⟨(f : H), D.le_closure.1 f.property⟩) (D.closure v) =
      inner ℂ (δ ⟨D f, himage f⟩) (v : H) := by
  obtain ⟨s, hsH, hsV, -⟩ := closedGradientForm_core D hclosable v
  have hkey : ∀ n : ℕ,
      inner ℂ ((s n : H)) (δ ⟨D f, himage f⟩) = inner ℂ (D (s n)) (D f) :=
    fun n => (hformal (s n) ⟨D f, himage f⟩).symm
  have h1 : Filter.Tendsto (fun n : ℕ => inner ℂ ((s n : H)) (δ ⟨D f, himage f⟩))
      Filter.atTop (nhds (inner ℂ (v : H) (δ ⟨D f, himage f⟩))) :=
    hsH.inner tendsto_const_nhds
  have h2 : Filter.Tendsto (fun n : ℕ => inner ℂ (D (s n)) (D f))
      Filter.atTop (nhds (inner ℂ (D.closure v) (D f))) :=
    hsV.inner tendsto_const_nhds
  have hlim : inner ℂ (v : H) (δ ⟨D f, himage f⟩) = inner ℂ (D.closure v) (D f) :=
    tendsto_nhds_unique_of_forall h1 h2 hkey
  rw [← D.le_closure.2 (rfl : (f : H) =
    (⟨(f : H), D.le_closure.1 f.property⟩ : D.closure.domain))]
  rw [← inner_conj_symm (D f) (D.closure v),
    ← inner_conj_symm (δ ⟨D f, himage f⟩) (v : H), hlim]

theorem closedGradientFriedrichsOperator_test_domain
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (δ : V →ₗ.[ℂ] H)
    (hdense : Dense (D.domain : Set H)) (hclosable : D.IsClosable)
    (hδ : Dense (δ.domain : Set V)) (hformal : D.IsFormalAdjoint δ)
    (himage : ∀ f : D.domain, D f ∈ δ.domain) :
    D.domain ≤ (closedGradientFriedrichsOperator D hdense hclosable).domain := by
  intro f hf
  exact ((closedGradientFriedrichsOperator_variational D hdense hclosable
      ⟨f, D.le_closure.1 hf⟩ (δ ⟨D ⟨f, hf⟩, himage ⟨f, hf⟩⟩)).mpr
      (fun v => closedGradient_test_inner_eq D δ hclosable hformal himage
        ⟨f, hf⟩ v)).1

theorem kp_cont_smooth_test_operator_extension
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (δ : V →ₗ.[ℂ] H)
    (hdense : Dense (D.domain : Set H)) (hclosable : D.IsClosable)
    (hδ : Dense (δ.domain : Set V)) (hformal : D.IsFormalAdjoint δ)
    (himage : ∀ f : D.domain, D f ∈ δ.domain) :
    ∀ f : D.domain,
      closedGradientFriedrichsOperator D hdense hclosable
        ⟨(f : H), closedGradientFriedrichsOperator_test_domain
          D δ hdense hclosable hδ hformal himage f.property⟩ =
        δ ⟨D f, himage f⟩ := by
  intro f
  have h := (closedGradientFriedrichsOperator_variational D hdense hclosable
      ⟨(f : H), D.le_closure.1 f.property⟩ (δ ⟨D f, himage f⟩)).mpr
      (fun v => closedGradient_test_inner_eq D δ hclosable hformal himage f v)
  have hsub : (⟨(f : H), closedGradientFriedrichsOperator_test_domain
        D δ hdense hclosable hδ hformal himage f.property⟩ :
        (closedGradientFriedrichsOperator D hdense hclosable).domain)
      = ⟨(f : H), h.1⟩ := Subtype.ext rfl
  rw [hsub]
  exact h.2

namespace KPTestGreenTransfer

theorem friedrichs_extends_test_laplacian
    {S T H V : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hscalar : DenseRange ι) (hcotangent : DenseRange j)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w))) :
    let D := KPTestOperator.descend ι hι j A
    let δ := KPTestOperator.descend j hj ι B
    let htransfer := descend_dense_green ι hι j hj A B hscalar hcotangent hgreen
    let hdense : Dense (D.domain : Set H) := htransfer.1
    let hδ : Dense (δ.domain : Set V) := htransfer.2.1
    let hformal : D.IsFormalAdjoint δ := htransfer.2.2.1
    let hclosable : D.IsClosable :=
      (formalAdjoint_gradient_closable D δ hδ hformal).2.1
    let Δ := closedGradientFriedrichsOperator D hdense hclosable
    KPTestOperator.testDomain ι ≤ Δ.domain ∧
      ∀ f : KPTestOperator.testDomain ι,
        ∃ hf : (f : H) ∈ Δ.domain,
          Δ ⟨(f : H), hf⟩ = KPTestOperator.laplacian ι hι A B f := by
  dsimp only
  obtain ⟨hdense, hδ, hformal, -, -⟩ :=
    descend_dense_green ι hι j hj A B hscalar hcotangent hgreen
  have hclosable : (KPTestOperator.descend ι hι j A).IsClosable :=
    (formalAdjoint_gradient_closable _ _ hδ hformal).2.1
  have himage : ∀ f : (KPTestOperator.descend ι hι j A).domain,
      KPTestOperator.descend ι hι j A f ∈ (KPTestOperator.descend j hj ι B).domain :=
    fun f => KPTestOperator.descend_mem ι hι j A f
  refine ⟨?_, ?_⟩
  · exact closedGradientFriedrichsOperator_test_domain
      (KPTestOperator.descend ι hι j A) (KPTestOperator.descend j hj ι B)
      hdense hclosable hδ hformal himage
  · intro f
    refine ⟨closedGradientFriedrichsOperator_test_domain
        (KPTestOperator.descend ι hι j A) (KPTestOperator.descend j hj ι B)
        hdense hclosable hδ hformal himage f.property, ?_⟩
    rw [kp_cont_smooth_test_operator_extension
        (KPTestOperator.descend ι hι j A) (KPTestOperator.descend j hj ι B)
        hdense hclosable hδ hformal himage f,
      KPTestOperator.laplacian_eq_divergence_differential ι hι j hj A B f]

end KPTestGreenTransfer
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.QuadraticForms.TestDifferentialFriedrichsLaplacian
section






noncomputable section
namespace DedekindZetaZeroFree
namespace KPTestFriedrichs

variable {S T H V : Type*}
  [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem gradient_closable
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hcotangent : DenseRange j)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w))) :
    (KPTestOperator.descend ι hι j A).IsClosable := by
  have ht : Dense ((KPTestOperator.descend j hj ι B).domain : Set V) := by
    simpa only [KPTestOperator.descend_domain, KPTestOperator.testDomain,
      LinearMap.coe_range, DenseRange] using hcotangent
  exact (formalAdjoint_gradient_closable _ _ ht
    (KPTestOperator.descend_formalAdjoint ι hι j hj A B hgreen)).2.1

def resolvent
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hcotangent : DenseRange j)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w))) : H →L[ℂ] H :=
  closedGradientResolvent (KPTestOperator.descend ι hι j A)
    (gradient_closable ι hι j hj A B hcotangent hgreen)

def laplacian
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hscalar : DenseRange ι) (hcotangent : DenseRange j)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w))) : H →ₗ.[ℂ] H :=
  closedGradientFriedrichsOperator (KPTestOperator.descend ι hι j A)
    (by simpa only [KPTestOperator.descend_domain, KPTestOperator.testDomain,
      LinearMap.coe_range, DenseRange] using hscalar)
    (gradient_closable ι hι j hj A B hcotangent hgreen)

theorem hilbert_laplacian
    (ι : S →ₗ[ℂ] H) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hscalar : DenseRange ι) (hcotangent : DenseRange j)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w))) :
    let D := KPTestOperator.descend ι hι j A
    let Δ := laplacian ι hι j hj A B hscalar hcotangent hgreen
    let R := resolvent ι hι j hj A B hcotangent hgreen
    Dense (D.domain : Set H) ∧ D.IsClosable ∧
      (∀ f : D.domain, 0 ≤ ‖D f‖ ^ 2) ∧
      (∀ (s : ℕ → D.domain),
        Filter.Tendsto (fun n => (s n : H)) Filter.atTop (nhds 0) →
        CauchySeq (fun n => D (s n)) →
        Filter.Tendsto (fun n => D (s n)) Filter.atTop (nhds 0)) ∧
      CompleteSpace (ClosedGradientSpace D) ∧
      Dense (D.closure.domain : Set H) ∧
      (∀ u : D.closure.domain,
        0 ≤ closedGradientEnergy D u ∧
        closedGradientForm D u u = (closedGradientEnergy D u : ℂ)) ∧
      (∀ u : D.closure.domain, ∃ s : ℕ → D.domain,
        Filter.Tendsto (fun n => (s n : H)) Filter.atTop (nhds (u : H)) ∧
        Filter.Tendsto (fun n => D (s n)) Filter.atTop (nhds (D.closure u)) ∧
        Filter.Tendsto (fun n => ‖D (s n)‖ ^ 2) Filter.atTop
          (nhds (closedGradientEnergy D u))) ∧
      (∀ f g : D.domain,
        closedGradientForm D ⟨(f : H), D.le_closure.1 f.property⟩
          ⟨(g : H), D.le_closure.1 g.property⟩ = inner ℂ (D f) (D g)) ∧
      (∀ (s : ℕ → D.domain) (u : H),
        Filter.Tendsto (fun n => (s n : H)) Filter.atTop (nhds u) →
        CauchySeq (fun n => D (s n)) →
        ∃ hu : u ∈ D.closure.domain,
          Filter.Tendsto (fun n => D (s n)) Filter.atTop
            (nhds (D.closure ⟨u, hu⟩)) ∧
          Filter.Tendsto (fun n => ‖D (s n)‖ ^ 2) Filter.atTop
            (nhds (closedGradientEnergy D ⟨u, hu⟩))) ∧
      IsSelfAdjoint Δ ∧ Δ.IsClosed ∧
      (∀ u : Δ.domain, 0 ≤ (inner ℂ (u : H) (Δ u)).re) ∧
      ClosedGradientVariationalAssociation D Δ ∧
      (∀ f : KPTestOperator.testDomain ι,
        ∃ hf : (f : H) ∈ Δ.domain,
          Δ ⟨(f : H), hf⟩ = KPTestOperator.laplacian ι hι A B f) ∧
      IsSelfAdjoint R ∧ ‖R‖ ≤ 1 ∧ Function.Injective R ∧ DenseRange R ∧
      (∀ f : H, ∃ hf : R f ∈ Δ.domain, R f + Δ ⟨R f, hf⟩ = f) ∧
      (∀ u : Δ.domain, R ((u : H) + Δ u) = (u : H)) := by
  dsimp only
  let D := KPTestOperator.descend ι hι j A
  have hd : Dense (D.domain : Set H) := by
    simpa only [D, KPTestOperator.descend_domain, KPTestOperator.testDomain,
      LinearMap.coe_range, DenseRange] using hscalar
  have hc : D.IsClosable := gradient_closable ι hι j hj A B hcotangent hgreen
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hc
  have he := closedGradientEmbedding_properties D hd hc
  have hr := energyRieszResolvent_properties (closedGradientEmbedding D)
    he.2.1 he.2.2.1 he.1
  have ho := kp_cont_resolvent_selfadjoint_operator (closedGradientResolvent D hc)
    hr.1 hr.2.2.1 hr.2.2.2.1
    (fun f => (energyRieszResolvent_estimates (closedGradientEmbedding D) he.1 f).1)
  have hf := closedGradientForm_nonnegative_dense D hd hc
  refine ⟨hd, hc, fun f => sq_nonneg _, gradientQuadraticForm_closable D hc,
    inferInstance, hf.1, hf.2, closedGradientForm_core D hc,
    closedGradientForm_extends D, closedGradientForm_closure_characterization D hc,
    ho.1, ho.2.1, ho.2.2.1, ?_, ?_, hr.1, hr.2.2.2.2,
    hr.2.2.1, hr.2.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1⟩
  · change ClosedGradientVariationalAssociation D (closedGradientFriedrichsOperator D hd hc)
    intro u h
    constructor
    · rintro ⟨hu, hvalue⟩
      have huForm := closedGradientFriedrichsOperator_domain_subset D hd hc hu
      refine ⟨huForm, ?_⟩
      exact (closedGradientFriedrichsOperator_variational D hd hc ⟨u, huForm⟩ h).mp
        ⟨hu, hvalue⟩
    · rintro ⟨hu, hform⟩
      exact (closedGradientFriedrichsOperator_variational D hd hc ⟨u, hu⟩ h).mpr hform
  · exact (KPTestGreenTransfer.friedrichs_extends_test_laplacian
      ι hι j hj A B hscalar hcotangent hgreen).2

end KPTestFriedrichs
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.L2Integrability
section








noncomputable section
open scoped Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageL2
variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [SecondCountableTopology K] [SecondCountableTopology X]
variable (ν : Measure K) [IsProbabilityMeasure ν] (μ : Measure X) [SFinite μ]

theorem average_memLp (a : K → X → X)
    (ha : Continuous (fun p : K × X => a p.1 p.2))
    (hm : ∀ k, MeasurePreserving (a k) μ μ)
    (he : ∀ k, MeasurableEmbedding (a k))
    (f : X → ℂ) (hf : Continuous f) (h2 : MemLp f 2 μ) :
    MemLp (fun x => ∫ k, f (a k x) ∂ν) 2 μ := by
  have hc : Continuous (fun p : K × X => f (a p.1 p.2)) := hf.comp ha
  have hsq : Integrable (fun p : K × X => ‖f (a p.1 p.2)‖ ^ 2) (ν.prod μ) := by
    apply (integrable_prod_iff ((hc.norm.pow 2).aestronglyMeasurable)).mpr
    constructor
    · exact Filter.Eventually.of_forall fun k =>
        (memLp_two_iff_integrable_sq_norm ((h2.comp_measurePreserving (hm k)).aestronglyMeasurable)).mp
          (h2.comp_measurePreserving (hm k))
    · have he : (fun k => ∫ x, ‖‖f (a k x)‖ ^ 2‖ ∂μ) =
          fun _ : K => ∫ x, ‖f x‖ ^ 2 ∂μ := by
        funext k
        simp only [norm_pow, norm_norm]
        exact (hm k).integral_comp (he k) (fun x => ‖f x‖ ^ 2)
      simp only [Pi.pow_apply]
      rw [he]
      exact integrable_const _
  have havg : Continuous (fun x => ∫ k, f (a k x) ∂ν) := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (μ := ν) isCompact_univ
      (hc.comp continuous_swap).continuousOn (fun _ _ _ hk => (hk (Set.mem_univ _)).elim)
  apply (memLp_two_iff_integrable_sq_norm havg.aestronglyMeasurable).mpr
  apply hsq.integral_prod_right.mono' (havg.norm.pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcx : Continuous (fun k => f (a k x)) := hc.comp (continuous_id.prodMk continuous_const)
    exact ((convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ))).pow
      (fun _ _ => norm_nonneg _) 2).map_integral_le
      (continuous_norm.pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      (hcx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hcx.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
end DedekindZetaZeroFree.FourierContinuation.ResidualAverageL2

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.InvariantPairing
section







noncomputable section
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAveragePairing
variable {K X : Type*} [MeasurableSpace K] [MeasurableSpace X]
variable (ν : Measure K) [IsProbabilityMeasure ν] (μ : Measure X) [SFinite μ]

theorem fixed_pairing_average
    (a : K → X → X)
    (ha : Measurable (fun p : K × X => (p.1, a p.1 p.2)))
    (hm : ∀ k, MeasurePreserving (a k) μ μ)
    (he : ∀ k, MeasurableEmbedding (a k))
    (c f : X → ℂ)
    (hI : Integrable (fun x => star (c x) * f x) μ)
    (hc : ∀ k x, c (a k x) = c x) :
    (∫ x, star (c x) * (∫ k, f (a k x) ∂ν) ∂μ) =
      ∫ x, star (c x) * f x ∂μ := by
  have hp : MeasurePreserving (fun p : K × X => (p.1, a p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (measurable_snd.comp ha) (Filter.Eventually.of_forall fun k => (hm k).map_eq)
  have hi : Integrable (fun p : K × X => star (c p.2) * f (a p.1 p.2)) (ν.prod μ) := by
    have hh := hp.integrable_comp_of_integrable (hI.comp_snd ν)
    simpa only [Function.comp_def, hc] using hh
  calc
    (∫ x, star (c x) * (∫ k, f (a k x) ∂ν) ∂μ) =
        ∫ x, ∫ k, star (c x) * f (a k x) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_const_mul _ _).symm
    _ = ∫ k, ∫ x, star (c x) * f (a k x) ∂μ ∂ν := (integral_integral_swap hi).symm
    _ = ∫ k : K, (∫ x, star (c x) * f x ∂μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with k
      have hh := (hm k).integral_comp (he k) (fun x => star (c x) * f x)
      simpa only [hc] using hh
    _ = _ := by simp

end DedekindZetaZeroFree.FourierContinuation.ResidualAveragePairing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.ScalarL2Norm
section






noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace DedekindZetaZeroFree.FourierContinuation.ResidualScalarNorm
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem pairing_self_eq_lpNorm_sq (f : X → ℂ) (hf : MemLp f 2 μ) :
    (∫x, star (f x)*f x ∂μ) = ((lpNorm f 2 μ)^2 : ℝ) := by
  have he : (∫x, star (f x)*f x ∂μ) = inner ℂ (hf.toLp f) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change star (f x)*f x = (hf.toLp f) x * star ((hf.toLp f) x)
    rw [hx]
    exact mul_comm _ _
  rw [he, inner_self_eq_norm_sq_to_K, Lp.norm_toLp]
  simp only [lpNorm]
  norm_cast

theorem norm_pairing_self (f : X → ℂ) (hf : MemLp f 2 μ) :
    ‖∫x, star (f x)*f x ∂μ‖ = (lpNorm f 2 μ)^2 := by
  rw [pairing_self_eq_lpNorm_sq f hf]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (lpNorm f 2 μ))]

theorem lpNorm_le_of_pairing_bound (f : X → ℂ) (hf : MemLp f 2 μ)
    (B p : ℝ) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (h : ‖∫x, star (f x)*f x ∂μ‖ ≤ B*p^2) :
    lpNorm f 2 μ ≤ Real.sqrt B*p := by
  rw [norm_pairing_self f hf] at h
  have hs := Real.sq_sqrt hB
  have hl : 0 ≤ lpNorm f 2 μ := ENNReal.toReal_nonneg
  have hr : 0 ≤ Real.sqrt B*p := mul_nonneg (Real.sqrt_nonneg B) hp
  have he : (Real.sqrt B*p)^2 = B*p^2 := by rw [mul_pow, hs]
  nlinarith

end DedekindZetaZeroFree.FourierContinuation.ResidualScalarNorm

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ConstantTermCovariance
section







noncomputable section
open Filter
open scoped Topology

namespace DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.ResidueCovariance

theorem cleared_limit_of_chamber_transformation
    (A B C D p q m : ℂ → ℂ) (U V : Set ℂ)
    (_hU : IsOpen U) (hc : IsConnected U) (hz : (0 : ℂ) ∈ U)
    (hV : IsOpen V) (hne : V.Nonempty) (hsub : V ⊆ U)
    (hA : MeromorphicOn A U) (hB : MeromorphicOn B U)
    (hp : MeromorphicOn p U) (hq : MeromorphicOn q U)
    (hm : MeromorphicOn m U)
    (heq : ∀ s ∈ V, A s - p s = m s * (B s - q s))
    (hC : ContinuousAt C 0) (hD : ContinuousAt D 0)
    (hp0 : ContinuousAt p 0) (hq0 : ContinuousAt q 0)
    (hm0 : ContinuousAt m 0)
    (hclearC : C =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => s * A s))
    (hclearD : D =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => s * B s)) :
    C 0 = m 0 * D 0 := by
  let L : ℂ → ℂ := fun s => A s - p s
  let R : ℂ → ℂ := fun s => m s * (B s - q s)
  have hL : MeromorphicOn L U := hA.sub hp
  have hR : MeromorphicOn R U := hm.mul (hB.sub hq)
  obtain ⟨z, hzV⟩ := hne
  have hlocal : L =ᶠ[𝓝[≠] z] R :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hV.mem_nhds hzV)).mono
      (fun s hs => heq s hs)
  have htop : meromorphicOrderAt (L - R) z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hlocal] with s hs
    exact sub_eq_zero.mpr hs
  have htop0 := (hL.sub hR).meromorphicOrderAt_eq_top_of_isPreconnected
    hc.isPreconnected (hsub hzV) hz htop
  have hout : L =ᶠ[𝓝[≠] (0 : ℂ)] R := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop0] with s hs
    exact sub_eq_zero.mp hs
  have hcleared : (fun s => C s - s * p s) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => m s * (D s - s * q s)) := by
    filter_upwards [hout, hclearC, hclearD] with s hs hcs hds
    dsimp [L, R] at hs
    rw [hcs, hds]
    calc
      s * A s - s * p s = s * (A s - p s) := by ring
      _ = s * (m s * (B s - q s)) := by rw [hs]
      _ = m s * (s * B s - s * q s) := by ring
  have hlcont : ContinuousAt (fun s => C s - s * p s) 0 :=
    hC.sub (continuousAt_id.mul hp0)
  have hrcont : ContinuousAt (fun s => m s * (D s - s * q s)) 0 :=
    hm0.mul (hD.sub (continuousAt_id.mul hq0))
  have he := Filter.EventuallyEq.eq_of_nhds
    ((hlcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hrcont).mp hcleared)
  simpa using he

end DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.ResidueCovariance

end

end
