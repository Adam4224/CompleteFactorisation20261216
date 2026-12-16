module

public import TiltedPhysicalBand
public import TiltedCentralScale

@[expose] public section

/-! Astra 6.2. The slow factors and the physical frequency cutoff, uniformly
over all permitted dyadic smoothness bounds. -/
noncomputable section
namespace TiltedLimits
open Real Filter TiltedPrimeBand TiltedCentralScale TiltedMoments
open scoped Classical Topology

def alpha (u : ℝ) := u^(3/4:ℝ)
def eta (u : ℝ) := u^(3/5:ℝ)
def midK : ℝ := 8589934592

theorem polylog (C : ℝ) (k : ℕ) {r : ℝ} (rp : 0<r) :
    ∀ᶠ u : ℝ in atTop,C*(L u)^k≤u^r := by
  let D := |C| * 2^k+1
  have dp : 0<D := by dsimp only [D];positivity
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) rp).bound (one_div_pos.mpr dp)
  filter_upwards [h,eventually_ge_atTop (8:ℝ),TiltedPhysicalBand.parameters] with u h u8 data
  have up : 0<u := by linarith only [u8]
  have logu := Real.log_nonneg (show 1≤u by linarith only [u8])
  change ‖(Real.log u)^(k:ℝ)‖≤1/D*‖u^r‖ at h
  simp only [Real.norm_eq_abs,abs_of_nonneg logu,Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg logu k),abs_of_nonneg (Real.rpow_nonneg up.le r)] at h
  have e := mul_le_mul_of_nonneg_left h dp.le
  rw [show D*(1/D*u^r)=u^r by field_simp [dp.ne']] at e
  have l : L u≤2*Real.log u := by
    rw [L,Real.log_mul (by norm_num) up.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<8) u8]
  have p := pow_le_pow_left₀ (zero_le_one.trans data.2.1) l k
  rw [mul_pow] at p
  apply le_trans _ e
  have b := mul_le_mul_of_nonneg_left p (abs_nonneg C)
  have sign := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (zero_le_one.trans data.2.1) k)
  dsimp only [D];nlinarith only [b,sign,pow_nonneg logu k]

theorem powers (C a b : ℝ) (ab : a<b) : ∀ᶠ u : ℝ in atTop,C*u^a≤u^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr ab)).eventually_ge_atTop C,
    eventually_ge_atTop (1:ℝ)] with u h u1
  have up : 0<u := zero_lt_one.trans_le u1
  have p := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg up.le a)
  rw [←Real.rpow_add up,add_sub_cancel] at p
  simpa only [mul_comm C] using p

theorem logBudget (C : ℝ) {r : ℝ} (rp : 0<r) :
    ∀ᶠ u : ℝ in atTop,C*Real.log u≤u^r := by
  have cpos : C<max C 0+1 := by linarith only [le_max_left C (0:ℝ)]
  filter_upwards [polylog (max C 0+1) 1 rp,eventually_ge_atTop (1:ℝ)] with u h u1
  rw [pow_one] at h
  have up := zero_lt_one.trans_le u1
  have l8 : 0≤Real.log 8 := Real.log_nonneg (by norm_num)
  have ll := Real.log_nonneg u1
  apply le_trans _ h
  rw [L,Real.log_mul (by norm_num) up.ne']
  have Cn : 0≤max C 0+1 := by linarith only [le_max_right C (0:ℝ)]
  nlinarith only [mul_le_mul_of_nonneg_right cpos.le ll,mul_nonneg Cn l8]

theorem setup :
    ∀ᶠ u : ℝ in atTop,2048≤u ∧ 256≤L u ∧ k4*(L u)^4≤u ∧
      2*midK*(L u)^3*alpha u≤u ∧ 8*eta u≤alpha u ∧
      32≤alpha u ∧ 7*Real.log u≤alpha u ∧ 4*Real.log u≤eta u ∧
      (TiltedMoments.constant 1+1)≤u ∧ 12*L u≤Real.sqrt u := by
  have lo := polylog (2*midK) 3 (by norm_num : (0:ℝ)<1/4)
  have fourth := polylog k4 4 (by norm_num : (0:ℝ)<1)
  have small := polylog 12 1 (by norm_num : (0:ℝ)<1/2)
  filter_upwards [TiltedPhysicalBand.parameters,Real.tendsto_log_atTop.eventually_ge_atTop 256,lo,fourth,
    powers 8 (3/5) (3/4) (by norm_num),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).eventually_ge_atTop 32,
    logBudget 7 (by norm_num : (0:ℝ)<3/4),logBudget 4 (by norm_num : (0:ℝ)<3/5),
    eventually_ge_atTop (TiltedMoments.constant 1+1),small] with u data l a b c d e f g h
  have up : 0<u := by linarith only [data.1]
  have ll : Real.log u≤L u := by rw [L,Real.log_mul (by norm_num) up.ne'];linarith only [Real.log_nonneg (by norm_num : (1:ℝ)≤8)]
  have add := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg up.le (3/4))
  rw [←Real.rpow_add up,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one] at add
  rw [Real.rpow_one] at b
  rw [pow_one,←Real.sqrt_eq_rpow] at h
  exact ⟨data.1,l.trans ll,b,add,c,d,e,f,g,h⟩

end TiltedLimits
#print axioms TiltedLimits.setup
