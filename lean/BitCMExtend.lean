module

public import BitCMWeierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! Extend the equation for the scaled Weierstrass function across its
common domain and exclude the finitely many values above scaled poles. -/
noncomputable section
namespace BitCMExtend
open Filter PeriodPair BitCMWeierstrass
open scoped Topology
set_option maxHeartbeats 1000000

theorem extend (L : PeriodPair) (α : ℂ) (ha : α ≠ 0) (P Q : Polynomial ℂ)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ℘[L] (α*z) * Q.eval (℘[L] z) = P.eval (℘[L] z))
    (z : ℂ) (hz : z ∉ L.lattice) (hu : α*z ∉ L.lattice) :
    ℘[L] (α*z) * Q.eval (℘[L] z) = P.eval (℘[L] z) := by
  let U := {w : ℂ | w ∉ L.lattice ∧ α*w ∉ L.lattice}
  have conn : IsPreconnected U := by
    have cnt : Set.Countable (L.lattice : Set ℂ) :=
      countable_of_Lindelof_of_discrete (X := L.lattice)
    rw [← compl_compl U]
    refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
    apply (cnt.union (cnt.image (fun x => x/α))).mono
    intro w hw
    by_cases hm : w ∈ L.lattice
    · exact Or.inl hm
    exact Or.inr ⟨α*w, by by_contra n; exact hw ⟨hm,n⟩, mul_div_cancel_left₀ _ ha⟩
  have poly (S : Polynomial ℂ) : AnalyticOnNhd ℂ (fun w => S.eval (℘[L] w)) U := by
    intro w hw
    exact (S.differentiable.analyticAt _).comp (L.analyticOnNhd_weierstrassP _ hw.1)
  have left : AnalyticOnNhd ℂ (fun w => ℘[L] (α*w) * Q.eval (℘[L] w)) U := by
    intro w hw
    have lin : AnalyticAt ℂ (fun y => α*y) w := by fun_prop
    exact ((L.analyticOnNhd_weierstrassP _ hw.2).comp lin).mul (poly Q w hw)
  have scale : Tendsto (fun w : ℂ => α*w) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have lim := (show Tendsto (fun w : ℂ => w) (𝓝 0) (𝓝 0) from tendsto_id).const_mul α
      rw [mul_zero] at lim
      exact lim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact mul_ne_zero ha hw
  obtain ⟨w, hw, hs, near⟩ := ((off L).and ((scale.eventually (off L)).and
    (eventually_eventually_nhdsWithin.mpr h))).exists
  have ne : w ≠ 0 := by rintro rfl; exact hw (zero_mem _)
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds
    (show w ∈ ({0}ᶜ : Set ℂ) from ne))] at near
  exact left.eqOn_of_preconnected_of_eventuallyEq (poly P) conn
    (show w ∈ U from ⟨hw, hs⟩) near (show z ∈ U from ⟨hz, hu⟩)

/- The covering formula alone suffices. The stability hypothesis is retained for callers. -/
set_option linter.unusedVariables false in
theorem avoid {p : ℕ} (L : PeriodPair) (α : ℂ) (ha : α ≠ 0)
    (per : ∀ x ∈ L.lattice, α*x ∈ L.lattice) (u : Fin p → ℂ)
    (e : (Fin p × L.lattice) ≃ L.lattice)
    (he : ∀ i l, (e (i,l) : ℂ) = α * (l.val - u i)) :
    ∀ᶠ x in Filter.cofinite, ∀ z : ℂ, ℘[L] z = x → α*z ∉ L.lattice := by
  have finite := Set.finite_range (fun i => ℘[L] (u i))
  filter_upwards [finite.compl_mem_cofinite] with x hx
  intro z hz hm
  obtain ⟨⟨i,l⟩, eq⟩ := e.surjective ⟨α*z,hm⟩
  have rel : l.val - u i = z := mul_left_cancel₀ ha
    ((he i l).symm.trans (congrArg Subtype.val eq))
  apply hx
  refine ⟨i, ?_⟩
  rw [← hz, ← rel, sub_eq_neg_add, L.weierstrassP_add_coe, L.weierstrassP_neg]

end BitCMExtend

set_option linter.hashCommand false in
#print axioms BitCMExtend.extend
set_option linter.hashCommand false in
#print axioms BitCMExtend.avoid
