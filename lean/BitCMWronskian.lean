module

public import BitCMWeierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Differentiation of a rational presentation of a scaled Weierstrass function. -/
noncomputable section
namespace BitCMWronskian

open Filter PeriodPair BitCMWeierstrass Polynomial
open scoped Topology Classical
set_option maxHeartbeats 1000000

theorem avoid (L : PeriodPair) {Q : Polynomial ℂ} (hne : Q ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q.eval (℘[L] z) ≠ 0 := by
  have single (a : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘[L] z ≠ a := by
    have zero : Tendsto (fun z : ℂ => z^2 * a) (𝓝[≠] 0) (𝓝 0) := by
      have lim := ((show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).pow 2).mul_const a
      rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at lim
      exact lim.mono_left nhdsWithin_le_nhds
    filter_upwards [((Xlim L).sub zero).eventually_ne (by norm_num : (1:ℂ)-0 ≠ 0)] with z hz
    intro eq
    exact hz (by rw [eq, sub_self])
  have all : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ a ∈ Q.roots.toFinset, ℘[L] z ≠ a :=
    (eventually_all_finset _).mpr fun a _ => single a
  filter_upwards [all] with z hz
  intro root
  exact hz _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr root)) rfl

theorem ext (L : PeriodPair) {P Q : Polynomial ℂ}
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.eval (℘[L] z) = Q.eval (℘[L] z)) : P = Q := by
  by_contra ne
  obtain ⟨z, eq, nz⟩ := (h.and (avoid L (sub_ne_zero.mpr ne))).exists
  exact nz (by rw [eval_sub, eq, sub_self])

private theorem algebraic (x y a b p q dp dq α g₂ g₃ : ℂ)
    (rel : a*q = p) (d : b*α*q + a*(dq*y) = dp*y)
    (sq : y^2 = 4*x^3 - g₂*x - g₃) (sq' : b^2 = 4*a^3 - g₂*a - g₃) :
    (dp*q - p*dq)^2 * (4*x^3 - g₂*x - g₃) =
      α^2*q*(4*p^3 - g₂*p*q^2 - g₃*q^3) := by
  subst p
  have wr : (dp*q - a*q*dq)*y = b*α*q^2 := by linear_combination -q*d
  rw [← sq, ← mul_pow, wr, mul_pow, mul_pow, sq']
  ring

theorem identity (L : PeriodPair) (α : ℂ) (ha : α ≠ 0) (P Q : Polynomial ℂ)
    (hne : Q ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘[L] (α*z) * Q.eval (℘[L] z) = P.eval (℘[L] z)) :
    (derivative P * Q - P * derivative Q)^2 * (4*X^3 - C L.g₂ * X - C L.g₃) =
      C (α^2) * Q * (4*P^3 - C L.g₂ * P * Q^2 - C L.g₃ * Q^3) := by
  have scale : Tendsto (fun z : ℂ => α*z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have lim := (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).const_mul α
      rw [mul_zero] at lim
      exact lim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero ha hz
  apply ext L
  filter_upwards [off L, scale.eventually (off L), eventually_eventually_nhdsWithin.mpr h,
    avoid L hne] with z hz haz near _
  have zn : z ≠ 0 := by rintro rfl; exact hz (zero_mem _)
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds
    (show z ∈ ({0}ᶜ : Set ℂ) from zn))] at near
  have da : HasDerivAt (fun w => ℘[L] (α*w)) (℘'[L] (α*z)*α) z := by
    have lin : HasDerivAt (fun w => α*w) α z := by
      simpa using (hasDerivAt_id z).const_mul α
    exact (Xder L haz).comp z lin
  have dx := Xder L hz
  have dp := (P.hasDerivAt (℘[L] z)).comp z dx
  have dq := (Q.hasDerivAt (℘[L] z)).comp z dx
  have diff := ((da.mul dq).congr_of_eventuallyEq
    (show (fun w => P.eval (℘[L] w)) =ᶠ[𝓝 z]
      (fun w => ℘[L] (α*w) * Q.eval (℘[L] w)) from near.mono fun _ hw => hw.symm)).unique dp
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_ofNat]
  exact algebraic _ _ _ _ _ _ _ _ _ _ _ near.self_of_nhds diff
    (L.derivWeierstrassP_sq z hz) (L.derivWeierstrassP_sq (α*z) haz)

end BitCMWronskian

set_option linter.hashCommand false in
#print axioms BitCMWronskian.identity
