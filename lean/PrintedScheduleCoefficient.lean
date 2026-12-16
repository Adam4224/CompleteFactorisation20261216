module

public import LateAuxiliarySchedule

@[expose] public section

/-! Astra 6.2. Actual binary limiting schedules, with the two orders of
quantification kept distinct. The rationally rounded base crosses no
limit from below and the implementation reserve vanishes. -/
noncomputable section
namespace PrintedScheduleCoefficient
open Filter Real LateAuxiliarySchedule
open scoped Topology

def pivot (k : ℕ) := base k+charge k+3*reserve k+4*du k*(epsilon k)^3

theorem endpoint : 2*root=(64/9:ℝ)^(1/3:ℝ) := by
  let y:ℝ:=(64/9:ℝ)^(1/3:ℝ)
  have yc : y^3=64/9 := by
    dsimp [y]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤64/9)]
    norm_num
  have xc : (2*root)^3=64/9 := by rw [mul_pow,cubeRoot];norm_num
  have xn : 0≤2*root := mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  have yn : 0≤y := Real.rpow_nonneg (by norm_num) _
  apply le_antisymm
  · exact le_of_not_gt (fun hh=>(pow_lt_pow_left₀ hh yn (by decide : (3:ℕ)≠0)).ne (yc.trans xc.symm))
  · exact le_of_not_gt (fun hh=>(pow_lt_pow_left₀ hh xn (by decide : (3:ℕ)≠0)).ne (xc.trans yc.symm))

theorem eps_limit : Tendsto epsilon atTop (𝓝 0) := by
  have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  apply h.congr
  intro n
  simp [epsilon,one_div,inv_pow]

theorem upper (k : ℕ) (late : 12≤k) : 0≤pivot k ∧
    pivot k+3*epsilon k≤(64/9:ℝ)^(1/3:ℝ)+13*epsilon k := by
  let e:=epsilon k
  have ep : 0<e := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))
  have el : e≤1 := (div_le_one (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))).mpr
    (by exact_mod_cast (Nat.one_le_pow k 2 (by decide)))
  have upper:=(baseRange late).2
  have pp : 0<(denominator k:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have limit : base k≤root := (div_le_iff₀ pp).mpr (by
    change (baseDigit k:ℝ)≤root*(denominator k:ℝ)
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg pp.le (rpow_nonneg (by norm_num) _)))
  have sq : e^2≤e := by simpa only [pow_two] using mul_le_of_le_one_right ep.le el
  have cube : e^3≤e := (by rw [pow_succ];exact (mul_le_of_le_one_right (sq_nonneg _) el).trans sq)
  have product : base k*e^3≤e := (mul_le_of_le_one_left (pow_nonneg ep.le 3) upper).trans cube
  rw [←endpoint]
  change 0≤base k+(base k+e)+3*e^2+4*(3*base k/2)*e^3 ∧ _
  constructor
  · have nn : 0≤base k := (by norm_num : (0:ℝ)≤95/100).trans (baseRange late).1
    exact add_nonneg (add_nonneg (add_nonneg nn (add_nonneg nn ep.le)) (mul_nonneg (by norm_num) (sq_nonneg _))) (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) nn) (by norm_num))) (pow_nonneg ep.le _))
  · change base k+(base k+e)+3*e^2+4*(3*base k/2)*e^3+3*e≤2*root+13*e
    nlinarith only [limit,sq,product]

end PrintedScheduleCoefficient
set_option linter.hashCommand false in
#print axioms PrintedScheduleCoefficient.upper
