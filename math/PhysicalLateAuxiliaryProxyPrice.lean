module

public import PhysicalLateAuxiliaryProxyCap
public import Mathlib.Data.Nat.Size
public import OriginalMainProxyRadial

@[expose] public section

/-! Astra 6.2. Uniform price of the clipped proxy, also on exceptional scalar values. -/
noncomputable section
namespace PhysicalLateAuxiliaryProxyPrice
open Filter Real IntegerInputScales
open scoped Topology
theorem polynomial : ∀ᶠ N : ℕ in atTop,∀ h≤N,
    2*(h.size:ℝ)*exp (4+32*257*L N)≤(D N)^(18000:ℝ) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,Ltop.eventually_ge_atTop 16,
    geometry] with N size L16 geo
  intro h hn
  have hh : ((h.size):ℝ)≤exp (3*L N) := (Nat.cast_le.mpr (Nat.size_le_size hn)).trans size
  have de : 0<D N := zero_lt_one.trans_le geo.1
  have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have LL : L N=log 2+log (D N) := by rw [L,log_mul (by norm_num : (2:ℝ)≠0) de.ne']
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (exp_pos _).le).trans
  rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add,rpow_def_of_pos de,exp_le_exp]
  linarith only [lg,LL,L16]
end PhysicalLateAuxiliaryProxyPrice
#print axioms PhysicalLateAuxiliaryProxyPrice.polynomial
