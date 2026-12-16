module

public import BitCMWeierstrass

@[expose] public section

/-!
# The Weierstrass secant identity

Move the two arguments in opposite directions. The derivative of the
squared secant slope minus the two abscissas vanishes. The principal
parts at the lattice determine the resulting constant.
-/
noncomputable section
namespace BitCMWeierstrass
open Filter PeriodPair Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable (L : PeriodPair) (c : ℂ)

private def slope (z : ℂ) := (℘'[L] z - ℘'[L] (c-z)) / (℘[L] z - ℘[L] (c-z))
private def height (z : ℂ) := (slope L c z)^2/4 - ℘[L] z - ℘[L] (c-z)

private theorem height_deriv {z : ℂ} (hz : z ∉ L.lattice) (hu : c-z ∉ L.lattice)
    (hne : ℘[L] z ≠ ℘[L] (c-z)) : HasDerivAt (height L c) 0 z := by
  have dz := Xder L hz
  have du := (Xder L hu).comp z ((hasDerivAt_id' z).const_sub c)
  have a := (Yder L hz).sub ((Yder L hu).comp z ((hasDerivAt_id' z).const_sub c))
  have b := dz.sub du
  have d : HasDerivAt (slope L c) (2 * (℘[L] z - ℘[L] (c-z))) z := by
    convert a.div b (sub_ne_zero.mpr hne) using 1 <;> try rfl
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hne))]
    linear_combination L.derivWeierstrassP_sq z hz - L.derivWeierstrassP_sq (c-z) hu
  convert (((d.pow 2).div_const 4).sub dz).sub du using 1 <;> try rfl
  simp only [slope, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [sub_ne_zero.mpr hne]
  ring

private theorem height_eq {z : ℂ} (hz : z ∉ L.lattice) (hu : c-z ∉ L.lattice)
    (hne : ℘[L] z ≠ ℘[L] (c-z)) (d : ℂ) (hd : height L c z = d) :
    4 * (℘[L] z - ℘[L] (c-z))^2 * d =
      4 * ℘[L] z * ℘[L] (c-z) * (℘[L] z + ℘[L] (c-z)) -
      L.g₂ * (℘[L] z + ℘[L] (c-z)) - 2 * L.g₃ - 2 * ℘'[L] z * ℘'[L] (c-z) := by
  rw [← hd, height, slope]
  field_simp [sub_ne_zero.mpr hne]
  linear_combination L.derivWeierstrassP_sq z hz + L.derivWeierstrassP_sq (c-z) hu

private theorem run (hc : c ∉ L.lattice) :
    ∃ d : ℂ, ∀ z : ℂ, z ∉ L.lattice → c-z ∉ L.lattice →
      4 * (℘[L] z - ℘[L] (c-z))^2 * d =
      4 * ℘[L] z * ℘[L] (c-z) * (℘[L] z + ℘[L] (c-z)) -
      L.g₂ * (℘[L] z + ℘[L] (c-z)) - 2 * L.g₃ - 2 * ℘'[L] z * ℘'[L] (c-z) := by
  let U := {z : ℂ | z ∉ L.lattice ∧ c-z ∉ L.lattice}
  have op : IsOpen U := L.isClosed_lattice.isOpen_compl.inter
    (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id))
  have conn : IsPreconnected U := by
    have cnt : Set.Countable (L.lattice : Set ℂ) := countable_of_Lindelof_of_discrete (X := L.lattice)
    rw [← compl_compl U]
    refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
    apply (cnt.union (cnt.image (fun x => c-x))).mono
    intro z h
    by_cases hz : z ∈ L.lattice
    · exact Or.inl hz
    exact Or.inr ⟨c-z,by by_contra hw; exact h ⟨hz,hw⟩,sub_sub_cancel c z⟩
  have an (z : ℂ) (hz : z ∈ U) :
      AnalyticAt ℂ ℘[L] z ∧ AnalyticAt ℂ (fun y => ℘[L] (c-y)) z ∧
      AnalyticAt ℂ ℘'[L] z ∧ AnalyticAt ℂ (fun y => ℘'[L] (c-y)) z := by
    have f : AnalyticAt ℂ (fun y => c-y) z := by fun_prop
    exact ⟨L.analyticOnNhd_weierstrassP _ hz.1,
      (L.analyticOnNhd_weierstrassP _ hz.2).comp f,
      L.analyticOnNhd_derivWeierstrassP _ hz.1,
      (L.analyticOnNhd_derivWeierstrassP _ hz.2).comp f⟩
  have t : Tendsto (fun z : ℂ => c-z) (𝓝[≠] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have tz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have u := (L.analyticOnNhd_weierstrassP _ hc).continuousAt.tendsto.comp t
  have ne := ((Xlim L).sub ((tz.pow 2).mul u)).eventually_ne
    (by norm_num : 1 - (0:ℂ)^2 * ℘[L] c ≠ 0)
  obtain ⟨w,h1,h2,h3⟩ := ((off L).and ((t.eventually
    (L.isClosed_lattice.isOpen_compl.eventually_mem hc)).and ne)).exists
  have hw : w ∈ U := ⟨h1,h2⟩
  have hn : ℘[L] w ≠ ℘[L] (c-w) := by
    change w^2 * ℘[L] w - w^2 * ℘[L] (c-w) ≠ 0 at h3
    exact fun e => h3 (by rw [e, sub_self])
  obtain ⟨a,b,_,_⟩ := an w hw
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hw)
    ((a.continuousAt.sub b.continuousAt).eventually_ne (sub_ne_zero.mpr hn)))
  have ok (z : ℂ) (hz : z ∈ ball w r) := height_deriv L c
    (show z ∈ U from (br hz).1).1 (show z ∈ U from (br hz).1).2 (sub_ne_zero.mp (br hz).2)
  refine ⟨height L c w, ?_⟩
  have A : AnalyticOnNhd ℂ (fun z => 4 * (℘[L] z - ℘[L] (c-z))^2 * height L c w) U := by
    intro z hz
    obtain ⟨aa,bb,_,_⟩ := an z hz
    exact (analyticAt_const.mul ((aa.sub bb).pow 2)).mul analyticAt_const
  have B : AnalyticOnNhd ℂ (fun z =>
      4 * ℘[L] z * ℘[L] (c-z) * (℘[L] z + ℘[L] (c-z)) -
      L.g₂ * (℘[L] z + ℘[L] (c-z)) - 2 * L.g₃ - 2 * ℘'[L] z * ℘'[L] (c-z)) U := by
    intro z hz
    obtain ⟨aa,bb,cc,dd⟩ := an z hz
    exact (((((analyticAt_const.mul aa).mul bb).mul (aa.add bb)).sub
      (analyticAt_const.mul (aa.add bb))).sub analyticAt_const).sub
      ((analyticAt_const.mul cc).mul dd)
  intro z hz hcz
  apply A.eqOn_of_preconnected_of_eventuallyEq B conn hw _ (show z ∈ U from ⟨hz,hcz⟩)
  filter_upwards [ball_mem_nhds w hr] with y hy
  apply height_eq L c (show y ∈ U from (br hy).1).1 (show y ∈ U from (br hy).1).2 (sub_ne_zero.mp (br hy).2)
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w r).isPreconnected
    (fun x hx => (ok x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (ok x hx).deriv) hy (mem_ball_self hr)

private theorem limit_value {g b d : ℂ} {X Y U V : ℂ → ℂ} {u v : ℂ}
    (hx : Tendsto (fun z : ℂ => z^2 * X z) (𝓝[≠] 0) (𝓝 1))
    (hy : Tendsto (fun z : ℂ => z^3 * Y z) (𝓝[≠] 0) (𝓝 (-2)))
    (hu : Tendsto U (𝓝[≠] 0) (𝓝 u)) (hv : Tendsto V (𝓝[≠] 0) (𝓝 v))
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), 4 * (X z - U z)^2 * d =
      4 * X z * U z * (X z + U z) - g * (X z + U z) - 2 * b - 2 * Y z * V z) :
    d = u := by
  have tz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have small := (tz.pow 2).mul hu
  have lhs := (((hx.sub small).pow 2).const_mul 4).mul_const d
  have rhs := (((((hx.const_mul 4).mul hu).mul (hx.add small)).sub
    (((tz.pow 2).const_mul g).mul (hx.add small))).sub
    ((tz.pow 4).const_mul (2*b))).sub (((tz.const_mul 2).mul hy).mul hv)
  have eq := tendsto_nhds_unique_of_eventuallyEq lhs rhs (by
    filter_upwards [he] with z h
    linear_combination z^4 * h)
  norm_num at eq
  exact eq

theorem addition (z w : ℂ) (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hs : z+w ∉ L.lattice) :
    4 * (℘[L] z - ℘[L] w)^2 * ℘[L] (z+w) =
    4 * ℘[L] z * ℘[L] w * (℘[L] z + ℘[L] w) -
      L.g₂ * (℘[L] z + ℘[L] w) - 2 * L.g₃ - 2 * ℘'[L] z * ℘'[L] w := by
  obtain ⟨d,hr⟩ := run L (z+w) hs
  have t : Tendsto (fun y : ℂ => z+w-y) (𝓝[≠] 0) (𝓝 (z+w)) := by
    have tz : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := z+w)).sub tz
  have eq : d = ℘[L] (z+w) := by
    apply limit_value (g := L.g₂) (b := L.g₃) (Xlim L) (Ylim L)
      ((L.analyticOnNhd_weierstrassP _ hs).continuousAt.tendsto.comp t)
      ((L.analyticOnNhd_derivWeierstrassP _ hs).continuousAt.tendsto.comp t)
    filter_upwards [off L,t.eventually (L.isClosed_lattice.isOpen_compl.eventually_mem hs)]
      with y hy hn
    exact hr y hy hn
  rw [← eq]
  simpa only [add_sub_cancel_left] using hr z hz (by rwa [add_sub_cancel_left])

end BitCMWeierstrass
set_option linter.hashCommand false in
#print axioms BitCMWeierstrass.addition
