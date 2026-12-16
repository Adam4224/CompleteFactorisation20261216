module

public import BitCMSecant

@[expose] public section

/-! Cleared duplication and tripling formulas for the Weierstrass abscissa. -/
noncomputable section
namespace BitCMKummer
open Filter BitCMWeierstrass
open scoped Topology PeriodPair
set_option maxHeartbeats 1200000

private theorem secant (L : PeriodPair) (z w : ℂ) (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) (hs : w+z ∉ L.lattice) :
    4 * (℘[L] w - ℘[L] z)^2 * (℘[L] (w+z) + ℘[L] w + ℘[L] z) =
      (℘'[L] w - ℘'[L] z)^2 := by
  linear_combination addition L w z hw hz hs -
    L.derivWeierstrassP_sq w hw - L.derivWeierstrassP_sq z hz

theorem double (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (hh : 2*z ∉ L.lattice) :
    4 * ((℘[L] z)^3 + (-L.g₂/4)*℘[L] z + (-L.g₃/4)) * ℘[L] (2*z) =
      ((℘[L] z)^2 - (-L.g₂/4))^2 - 8*(-L.g₃/4)*℘[L] z := by
  have tz : Tendsto (fun w : ℂ => w) (𝓝[≠] z) (𝓝 z) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ts : Tendsto (fun w : ℂ => w+z) (𝓝[≠] z) (𝓝 (2*z)) := by
    rw [two_mul]
    exact tz.add_const z
  have dx := (Xder L hz).tendsto_slope
  have dy := (Yder L hz).tendsto_slope
  have tx := (Xder L hz).continuousAt.tendsto.comp tz
  have td := (Xder L hh).continuousAt.tendsto.comp ts
  have lhs := ((dx.pow 2).const_mul 4).mul ((td.add tx).add_const (℘[L] z))
  have rhs := dy.pow 2
  have eq := tendsto_nhds_unique_of_eventuallyEq lhs rhs (by
    filter_upwards [tz.eventually (L.isClosed_lattice.isOpen_compl.eventually_mem hz),
      ts.eventually (L.isClosed_lattice.isOpen_compl.eventually_mem hh)] with w hw hs
    dsimp only [Function.comp_apply]
    rw [slope_def_field,slope_def_field,div_pow,div_pow]
    simp only [div_eq_mul_inv]
    linear_combination ((w-z)^2)⁻¹ * secant L z w hz hw hs)
  rw [L.derivWeierstrassP_sq z hz] at eq
  linear_combination (1/4 : ℂ) * eq

private theorem product_identity (a b y v g j r s : ℂ)
    (hy : y^2 = 4*a^3 - g*a - j) (hv : v^2 = 4*b^3 - g*b - j)
    (hp : 4*(a-b)^2*r = 4*a*b*(a+b) - g*(a+b) - 2*j - 2*y*v)
    (hm : 4*(a-b)^2*s = 4*a*b*(a+b) - g*(a+b) - 2*j - 2*y*(-v)) (ne : a ≠ b) :
    (a-b)^2*s*r = (a*b - (-g/4))^2 - 4*(-j/4)*(a+b) := by
  apply mul_left_cancel₀ (show (16:ℂ)*(a-b)^2 ≠ 0 from
    mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ne)))
  have prod := congrArg₂ (fun x y : ℂ => x*y) hp hm
  linear_combination prod - 4*v^2*hy - 4*(4*a^3 - g*a - j)*hv

theorem triple (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (hh : 2*z ∉ L.lattice)
    (ht : 3*z ∉ L.lattice) (ne : ℘[L] (2*z) ≠ ℘[L] z) :
    (℘[L] (2*z) - ℘[L] z)^2 * ℘[L] z * ℘[L] (3*z) =
      (℘[L] (2*z) * ℘[L] z - (-L.g₂/4))^2 - 4*(-L.g₃/4)*(℘[L] (2*z) + ℘[L] z) := by
  have hp : 2*z + z = 3*z := by ring
  have hm : 2*z + -z = z := by ring
  have hn : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  have plus := addition L (2*z) z hh hz (by rwa [hp])
  have minus := addition L (2*z) (-z) hh hn (by rwa [hm])
  rw [hp] at plus
  rw [hm,L.weierstrassP_neg,L.derivWeierstrassP_neg] at minus
  exact product_identity _ _ _ _ _ _ _ _ (L.derivWeierstrassP_sq _ hh)
    (L.derivWeierstrassP_sq _ hz) plus minus ne

end BitCMKummer
#print axioms BitCMKummer.double
#print axioms BitCMKummer.triple
