module

public import PhysicalLateCountArithmetic
public import LateAuxiliaryPhysicalCentreL2

@[expose] public section

/-! Astra 6.2. Prices at the deterministic scale for each limiting auxiliary component. -/
noncomputable section
namespace PhysicalLateAuxiliaryErrors
open Filter Real Finset IntegerInputScales LateAuxiliarySchedule
open FifthOwnRationalPopulation (scaleTop timeTop workScale workTop)
open OriginalMainProxyConcentration (error)
open LateAuxiliaryPhysicalCentreL2 (rationalError)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 3000000

theorem rationalPrice (j : ℕ) : ∀ᶠ N : ℕ in atTop,40000*rationalError j N≤(D N)^(-7*B N):=by
  let η:=min (reserve j/2) (1/16:ℝ)
  have ep : 0<η:=lt_min (half_pos (LateAuxiliaryRows.reservePos j)) (by norm_num)
  filter_upwards [LateAuxiliaryRates.expPrice 560000 0 η (by norm_num) (by norm_num) ep,
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_gt_atTop 0] with N price W1 H0
  have wH : H N≤workScale N:=le_mul_of_one_le_left H0.le W1
  have u1 : exp (-(reserve j/2)*H N)≤exp (-η*H N):=exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left (reserve j/2) (1/16:ℝ)) H0.le])
  have u2 : exp (-workScale N/16)≤exp (-η*H N):=exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (reserve j/2) (1/16:ℝ)) H0.le,wH])
  have u3 : exp (-workScale N/4)≤exp (-η*H N):=exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (reserve j/2) (1/16:ℝ)) H0.le,wH,H0])
  have c : 40000*rationalError j N≤560000*exp (-η*H N):=by
    dsimp only [rationalError]
    linarith only [u1,u2,u3]
  exact c.trans (by simpa only [rpow_zero,mul_one] using price)

theorem decay (j : ℕ) :
    Tendsto (fun N : ℕ=>(error N)^2) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ=>(D N)^(-7*B N)) atTop (𝓝 0) ∧ Tendsto (rationalError j) atTop (𝓝 0):=by
  have e : Tendsto error atTop (𝓝 0):=(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop
  have e2:=e.pow 2
  have small : ∀ᶠ N : ℕ in atTop, 0≤(D N)^(-7*B N) ∧ (D N)^(-7*B N)≤error N:=by
    filter_upwards [geometry] with N g
    have b : (10:ℝ)^3≤B N:=pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (Nat.cast_nonneg _)) 3
    exact ⟨rpow_nonneg (zero_le_one.trans g.1) _,rpow_le_rpow_of_exponent_le g.1 (by linarith only [b])⟩
  have hh : Tendsto (fun N : ℕ=>(D N)^(-7*B N)) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e (small.mono (fun _ h=>h.1)) (small.mono (fun _ h=>h.2))
  refine ⟨by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using e2,hh,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [] with N;unfold rationalError;positivity
  · filter_upwards [rationalPrice j] with N g
    have p : 0≤rationalError j N:=by unfold rationalError;positivity
    linarith only [p,g]
end PhysicalLateAuxiliaryErrors
#print axioms PhysicalLateAuxiliaryErrors.rationalPrice
#print axioms PhysicalLateAuxiliaryErrors.decay
