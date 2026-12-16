module

public import BitGenusCMExpansion

@[expose] public section

/-! The directional derivative of an entire function is entire.
The difference quotients converge uniformly on compact parameter
sets by applying Cauchy's formula with values in continuous maps. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
open Real Periods

open Filter Metric
open scoped Topology
namespace Periods
variable {F G : V → ℂ}

def dir (F : V → ℂ) (v x : V) := deriv (fun t : ℂ => F (x+t • v)) 0

theorem Entire.has (h : Entire F) (v x : V) :
    HasDerivAt (fun t : ℂ => F (x+t • v)) (dir F v x) 0 :=
  (h.line _ (differentiable_const _ |>.add (differentiable_id.smul_const v)) 0).hasDerivAt

def dq (F : V → ℂ) (v : V) (t : ℂ) (x : V) := t⁻¹ • (F (x+t • v)-F x)

theorem Entire.uniform {X : Type} [TopologicalSpace X] (h : Entire F) (v : V)
    {g : X → V} (hg : Continuous g) (K : Set X) (hk : IsCompact K) :
    TendstoUniformlyOn (fun t x => dq F v t (g x)) (fun x => dir F v (g x)) (𝓝[≠] 0) K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let f (t : ℂ) : C(K,ℂ) := ⟨fun x => F (g x.val+t • v),
    h.continuous.comp ((hg.comp continuous_subtype_val).add continuous_const)⟩
  have hc : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact h.continuous.comp ((hg.comp (continuous_subtype_val.comp continuous_snd)).add
      (continuous_fst.smul continuous_const))
  have hd : Differentiable ℂ f := continuousMap_entire f hc fun x =>
    h.line _ ((differentiable_const _).add (differentiable_id.smul_const _))
  have t := hasDerivAt_iff_tendsto_slope_zero.mp (hd 0).hasDerivAt
  have e (x : K) : (deriv f 0) x = dir F v (g x.val) := by
    have p := (ContinuousMap.evalCLM ℂ x).hasFDerivAt.comp_hasDerivAt (0:ℂ) (hd 0).hasDerivAt
    exact p.unique (h.has v (g x.val))
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have u := ContinuousMap.tendsto_iff_tendstoUniformly.mp t
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,zero_add] at u
  rw [funext e] at u
  simpa only [dq,Function.comp_def,f,ContinuousMap.coe_mk,zero_smul,add_zero] using u

theorem Entire.dq_cont (h : Entire F) (v : V) (t : ℂ) : Continuous (dq F v t) := by
  have hc := h.continuous
  unfold dq
  fun_prop

theorem Entire.dir_continuous (h : Entire F) (v : V) : Continuous (dir F v) := by
  rw [continuous_iff_continuousAt]
  intro x
  have u := h.uniform v continuous_id _ (isCompact_closedBall x 1)
  apply ContinuousOn.continuousAt _ (closedBall_mem_nhds x zero_lt_one)
  apply u.continuousOn
  exact Eventually.frequently (Eventually.of_forall fun t => (h.dq_cont v t).continuousOn)

theorem Entire.direction (h : Entire F) (v : V) : Entire (dir F v) := by
  refine ⟨h.dir_continuous v,fun g dg x => ?_⟩
  have u := (h.uniform v dg.continuous _ (isCompact_closedBall x 1)).mono ball_subset_closedBall
  apply DifferentiableOn.differentiableAt _ (ball_mem_nhds x zero_lt_one)
  apply u.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
  exact Eventually.of_forall fun t =>
    (((h.line _ (dg.add_const (t • v))).sub (h.line g dg)).const_smul (t⁻¹:ℂ)).differentiableOn

theorem Entire.dir_lim (h : Entire F) (v x : V) :
    Tendsto (fun t => dq F v t x) (𝓝[≠] 0) (𝓝 (dir F v x)) := by
  simpa only [zero_add,zero_smul,add_zero,dq] using
    hasDerivAt_iff_tendsto_slope_zero.mp (h.has v x)

theorem Entire.dir_add (h : Entire F) (u v x : V) :
    dir F (u+v) x = dir F u x + dir F v x := by
  let A (t) : C(V,ℂ) := ⟨dq F u t,h.dq_cont u t⟩
  let B : C(V,ℂ) := ⟨dir F u,h.dir_continuous u⟩
  have l : Tendsto A (𝓝[≠] 0) (𝓝 B) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    exact fun K hk => h.uniform u continuous_id K hk
  have y : Tendsto (fun t : ℂ => x+t • v) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℂ => x+t • v) := by fun_prop
    simpa only [zero_smul,add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  apply tendsto_nhds_unique (h.dir_lim (u+v) x)
  refine ((l.eval y).add (h.dir_lim v x)).congr' (Eventually.of_forall fun t => ?_)
  change dq F u t (x+t • v) + dq F v t x = dq F (u+v) t x
  simp only [dq,← smul_add,sub_add_sub_cancel,
    show x+t • v+t • u = x+t • (u+v) by rw [smul_add]; abel]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Entire.direction
