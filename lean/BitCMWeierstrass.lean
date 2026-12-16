module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! The Weierstrass differential system and its principal parts. -/
noncomputable section
namespace BitCMWeierstrass
open Filter PeriodPair
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
variable (L : PeriodPair)

theorem off : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with z h n
  exact fun hz => h ⟨hz,n⟩

private theorem principal {f g : ℂ → ℂ} (n : ℕ) (hn : 0 < n) (c : ℂ)
    (hf : ContinuousAt f 0) (eq : ∀ z, f z + c/z^n = g z) :
    Tendsto (fun z : ℂ => z^n * g z) (𝓝[≠] 0) (𝓝 c) := by
  have lim : Tendsto (fun z : ℂ => z^n * f z + c) (𝓝 0) (𝓝 ((0:ℂ)^n * f 0 + c)) :=
    (((show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).pow n).mul hf.tendsto).add_const c
  rw [zero_pow hn.ne',zero_mul,zero_add] at lim
  refine (lim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have ne : z ≠ 0 := hz
  rw [← eq z, mul_add, mul_div_cancel₀ _ (pow_ne_zero n ne)]

theorem Xlim : Tendsto (fun z : ℂ => z^2 * ℘[L] z) (𝓝[≠] 0) (𝓝 1) := by
  apply principal 2 (by decide) 1 (L.analyticAt_weierstrassPExcept 0).continuousAt
  intro z
  simpa only [Submodule.coe_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), div_zero] using
    L.weierstrassPExcept_add 0 z

theorem Ylim : Tendsto (fun z : ℂ => z^3 * ℘'[L] z) (𝓝[≠] 0) (𝓝 (-2)) := by
  apply principal 3 (by decide) (-2) (L.analyticOnNhd_derivWeierstrassPExcept 0 0 (by simp)).continuousAt
  intro z
  simpa only [Submodule.coe_zero, sub_zero, sub_eq_add_neg, neg_div, neg_zero, add_zero] using
    L.derivWeierstrassPExcept_sub 0 z

theorem Xder {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z := by
  simpa only [L.deriv_weierstrassP] using (L.analyticOnNhd_weierstrassP _ hz).differentiableAt.hasDerivAt

theorem Yder {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂/2) z := by
  have a : AnalyticOnNhd ℂ (deriv ℘'[L]) L.latticeᶜ :=
    fun x hx => (L.analyticOnNhd_derivWeierstrassP x hx).deriv
  have b : AnalyticOnNhd ℂ (fun z => 6 * ℘[L] z ^ 2 - L.g₂/2) L.latticeᶜ := by
    intro x hx
    have := L.analyticOnNhd_weierstrassP x hx
    fun_prop
  have ex := (off L).and ((Ylim L).eventually_ne (by norm_num : (-2:ℂ) ≠ 0))
  obtain ⟨x,hx,hn⟩ := ex.exists
  have ne := right_ne_zero_of_mul hn
  have eq : deriv ℘'[L] =ᶠ[𝓝 x] (fun z => 6 * ℘[L] z ^ 2 - L.g₂/2) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx,
      (L.analyticOnNhd_derivWeierstrassP _ hx).continuousAt.eventually_ne ne] with w hw n
    have d := Xder L hw
    have e : (fun y => ℘'[L] y ^ 2) =ᶠ[𝓝 w]
        (fun y => 4 * ℘[L] y ^ 3 - L.g₂ * ℘[L] y - L.g₃) :=
      eventuallyEq_of_mem (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
        (fun y hy => L.derivWeierstrassP_sq y hy)
    have u := ((L.analyticOnNhd_derivWeierstrassP _ hw).differentiableAt.hasDerivAt.pow 2).deriv
    have v := (((d.pow 3).const_mul 4).sub (d.const_mul L.g₂) |>.sub_const L.g₃).deriv
    have q := (u.symm.trans e.deriv_eq).trans v
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at q
    apply mul_left_cancel₀ n
    linear_combination q / 2
  have conn : IsPreconnected ((L.lattice : Set ℂ)ᶜ) :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := L.lattice))).2
  have r := a.eqOn_of_preconnected_of_eventuallyEq b conn hx eq hz
  dsimp only at r
  rw [← r]
  exact (L.analyticOnNhd_derivWeierstrassP _ hz).differentiableAt.hasDerivAt
end BitCMWeierstrass
