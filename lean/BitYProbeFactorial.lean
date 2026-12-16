module

public import BitPrivateSetupDeterminantCost
public import LateInternalOverhead
public import Batteries.Tactic.OpenPrivate
import all BitPrivateSetupDeterminantCost

@[expose] public section

/-! The factorial in the actual retry cap has the single field degree
as its argument. Its logarithmic rate is at most δ/3. Both concrete
degrees leave a strict gap below 1/2 for polynomial overhead. -/
namespace BitYProbe
open Filter Real IntegerInputScales
open LateAuxiliarySchedule (base baseDigit denominator root du)
open private log_D_le_lam from BitPrivateSetupDeterminantCost
open scoped Topology

set_option maxHeartbeats 1800000

theorem factorial_rate {δ rate : ℝ} (pos : 0<δ) (small : δ<2) (gap : δ/3<rate) :
    ∀ᶠ N : ℕ in atTop,
      ((ActualFieldDegree.degree δ N).factorial:ℝ) ≤ exp (rate*H N) := by
  let d := ActualFieldDegree.degree δ
  let v := fun N => (D N)^(1/3:ℝ)
  have lim : Tendsto (fun N => (d N:ℝ)/v N) atTop (𝓝 δ) :=
    (ActualFieldDegree.scale pos).1
  have price : Tendsto (fun N => (d N:ℝ)/v N*(1/3 + log 2 * (lam N)⁻¹))
      atTop (𝓝 (δ/3)) := by
    rw [show δ/3 = δ*(1/3) by ring]
    simpa only [mul_zero,add_zero] using!
      lim.mul ((lamTop.inv_tendsto_atTop.const_mul (log 2)).const_add (1/3))
  filter_upwards [geometry,lim.eventually (gt_mem_nhds small),
    price.eventually (gt_mem_nhds gap)] with N geo dh cost
  have dp : 0<(d N:ℝ) := by
    exact_mod_cast (show 0<d N from lt_of_lt_of_le (by decide : 0<3)
      (ActualFieldDegree.rounding _).2.1)
  have vp : 0<v N := Real.rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have lp := zero_lt_one.trans_le geo.2.1
  have up := Real.log_le_log dp ((div_lt_iff₀ vp).mp dh).le
  rw [Real.log_mul (by norm_num) vp.ne'] at up
  have lg : log (d N:ℝ) ≤ log 2 + (1/3)*lam N := by
    dsimp only [v] at up
    rw [Real.log_rpow (zero_lt_one.trans_le geo.1)] at up
    linarith only [up,log_D_le_lam geo.1 geo.2.1]
  have fp : 0<((d N).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply (Real.log_le_iff_le_exp fp).mp
  calc
    _ ≤ log ((d N:ℝ)^(d N)) := Real.log_le_log fp (by exact_mod_cast Nat.factorial_le_pow _)
    _ = (d N:ℝ)*log (d N:ℝ) := Real.log_pow _ _
    _ ≤ (d N:ℝ)*(log 2 + (1/3)*lam N) := mul_le_mul_of_nonneg_left lg dp.le
    _ = (d N:ℝ)/v N*(1/3 + log 2*(lam N)⁻¹) * H N := by
      change _ = _ * (v N * lam N)
      field_simp
      exact add_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right cost.le (show 0≤v N*lam N by positivity)

theorem aux_rate {k : ℕ} (late : 12≤k) : 0<du k ∧ du k/3<1/2 := by
  have dp : 0<(denominator k:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rp : 0≤root := Real.rpow_nonneg (by norm_num) _
  have lo := (LateAuxiliarySchedule.baseRange late).1
  have hi : base k < 1 := by
    have lt : root<1 := by
      by_contra! h
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 3
      rw [LateAuxiliarySchedule.cubeRoot] at hh
      norm_num at hh
    apply lt_of_le_of_lt _ lt
    exact (div_le_iff₀ dp).mpr (by
      rw [mul_comm root]
      exact Nat.floor_le (mul_nonneg dp.le rp))
  unfold du
  constructor <;> linarith only [hi,lo]

theorem factorial_poly {δ rate : ℝ} (pos : 0<δ) (small : δ<2) (gap : δ/3<rate) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((C*(N.size+1)^d*(ActualFieldDegree.degree δ N).factorial : ℕ):ℝ)
      ≤ exp (rate*H N) := by
  let η := (rate-δ/3)/2
  have hp : 0<η := half_pos (sub_pos.mpr gap)
  filter_upwards [factorial_rate pos small (lt_add_of_pos_right _ hp),
    LateInternalOverhead.polynomial η (C+1) hp (by positivity) d] with N fac poly
  push_cast
  have p : (C:ℝ)*((N.size:ℝ)+1)^d ≤ exp (η*H N) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans poly
  refine (mul_le_mul p fac (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  dsimp [η]
  ring

end BitYProbe
set_option linter.hashCommand false in
#print axioms BitYProbe.factorial_poly
