module

public import BitEpochCostBudget
public import LatePrivateCutoffs
public import LateInternalOverhead

@[expose] public section

/-! Polynomial bit-accounting overhead preserves the literal exponential
allowance. The preliminary debit is valid even for maximal later work. -/
noncomputable section
namespace BitEpochCostRates
open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop scaleTop rootScale rootIdentity)
open scoped Topology
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

theorem input_scale : ∀ᶠ N : ℕ in atTop,H N≤(N.size:ℝ) := by
  filter_upwards [IntegerInputScales.geometry,eventually_gt_atTop (0:ℕ)] with N geo np
  have lp : 0<lam N := by linarith only [geo.2.1]
  have r := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ)≤1)
  rw [rpow_one] at r
  have hlog : H N≤log (N:ℝ) :=
    (mul_le_mul_of_nonneg_right r lp.le).trans_eq (by unfold D; exact div_mul_cancel₀ _ lp.ne')
  have input := log_le_log (show 0<(N:ℝ) by exact_mod_cast np)
    (show (N:ℝ)≤(2:ℝ)^N.size by exact_mod_cast (Nat.lt_size_self N).le)
  rw [log_pow] at input
  have ln2 : log 2≤1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [h]
  exact hlog.trans (input.trans ((mul_le_mul_of_nonneg_left ln2 (Nat.cast_nonneg N.size)).trans_eq (mul_one _)))

theorem clock_width (c : ℚ) (cp : 0<(c:ℝ)) :
    ∀ᶠ N : ℕ in atTop,((LatePrivateCutoffs.units c N).size:ℝ)+N.size+2 ≤
      (2*((c:ℝ)+1)+4)*((N.size:ℝ)+1) := by
  filter_upwards [input_scale,(LatePrivateCutoffs.units_limit cp).eventually
    (gt_mem_nhds (show (c:ℝ)<c+1 by linarith)),timeTop.eventually_gt_atTop 0] with N small limit hp
  let W := LatePrivateCutoffs.units c N
  have wp : 0<W := Nat.pow_pos (by decide : 0<2)
  have width := IntegerInputScales.logSize wp
  have logBound : log (W:ℝ)≤((c:ℝ)+1)*(N.size:ℝ) :=
    ((div_lt_iff₀ hp).mp limit).le.trans (mul_le_mul_of_nonneg_left small (by linarith only [cp]))
  change (W.size:ℝ)+N.size+2≤_
  nlinarith only [width,logBound,cp,(Nat.cast_nonneg N.size : (0:ℝ)≤N.size)]

theorem clock_le_input (c : ℚ) (cp : 0<(c:ℝ)) :
    ∀ᶠ N : ℕ in atTop,LatePrivateCutoffs.units c N≤N := by
  filter_upwards [scaleTop.eventually_ge_atTop (max 1 ((c:ℝ)+1)),IntegerInputScales.geometry,
    timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    (LatePrivateCutoffs.units_limit cp).eventually (gt_mem_nhds (show (c:ℝ)<c+1 by linarith))]
    with N big geo hp np limit
  let W := LatePrivateCutoffs.units c N
  have wp : 0<W := Nat.pow_pos (by decide : 0<2)
  have root1 : 1≤rootScale N := (le_max_left _ _).trans big
  have upper : (c:ℝ)+1≤rootScale N*rootScale N := ((le_max_right _ _).trans big).trans
    (le_mul_of_one_le_right (zero_le_one.trans root1) root1)
  have hlog : ((c:ℝ)+1)*H N≤log (N:ℝ) := by
    rw [←rootIdentity geo.1 geo.2.1]
    exact (mul_le_mul_of_nonneg_right upper hp.le).trans_eq (mul_assoc _ _ _)
  exact_mod_cast (log_le_log_iff (Nat.cast_pos.mpr wp) (Nat.cast_pos.mpr np)).mp
    (((div_lt_iff₀ hp).mp limit).le.trans hlog)

private theorem doubled_div {W P : ℕ} (pp : 0<P) (fits : P≤W) : W≤2*(W/P)*P := by
  have one : 1≤W/P := (Nat.le_div_iff_mul_le pp).mpr (by simpa using fits)
  have div := Nat.mod_add_div W P
  have rem := Nat.mod_lt W pp
  have p := Nat.mul_le_mul_left P one
  rw [Nat.mul_one] at p
  rw [show 2*(W/P)*P=P*(W/P)+P*(W/P) by ring]
  omega

theorem allowance_capacity {c : ℚ} {η C : ℝ} {d : ℕ} (ep : 0<η) (room : η<(c:ℝ)) (Cp : 0<C)
    (overhead : ℕ→ℕ)
    (price : ∀ᶠ N : ℕ in atTop, (8:ℝ)*((overhead N:ℝ)+1)≤C*((N.size:ℝ)+1)^d) :
    ∀ᶠ N : ℕ in atTop,exp (((c:ℝ)-η)*H N) ≤
      (BitEpochCostBudget.allowance (LatePrivateCutoffs.units c N) (overhead N):ℝ) := by
  have cp := ep.trans room
  filter_upwards [price,LateInternalOverhead.polynomial (η/2) C (half_pos ep) Cp d,
    (LatePrivateCutoffs.units_limit cp).eventually (lt_mem_nhds (show (c:ℝ)-η/2<c by linarith)),
    timeTop.eventually_gt_atTop 0] with N polynomial paid logBudget hp
  let W := LatePrivateCutoffs.units c N
  let P := 4*(overhead N+1)
  have wp : 0<W := Nat.pow_pos (by decide : 0<2)
  have pp : 0<P := by dsimp only [P]; positivity
  have price' : 2*(P:ℝ)≤exp ((η/2)*H N) := by
    convert polynomial.trans paid using 1
    dsimp only [P]
    push_cast
    ring
  have owns : exp (((c:ℝ)-η/2)*H N)≤(W:ℝ) :=
    (exp_le_exp.mpr ((lt_div_iff₀ hp).mp logBudget).le).trans (exp_log (Nat.cast_pos.mpr wp)).le
  have cover : exp (((c:ℝ)-η)*H N)*(2*(P:ℝ))≤(W:ℝ) := calc
    _ ≤ exp (((c:ℝ)-η)*H N)*exp ((η/2)*H N) := mul_le_mul_of_nonneg_left price' (exp_pos _).le
    _ = exp (((c:ℝ)-η/2)*H N) := by rw [←exp_add]; congr 1; ring
    _ ≤ _ := owns
  have e : 1≤exp (((c:ℝ)-η)*H N) := one_le_exp (mul_nonneg (sub_nonneg.mpr room.le) hp.le)
  have capacity : P≤W := by
    have a := (mul_le_mul_of_nonneg_right e (show 0≤2*(P:ℝ) by positivity)).trans cover
    exact_mod_cast (show (P:ℝ)≤(W:ℝ) by linarith only [a,(Nat.cast_nonneg P : (0:ℝ)≤(P:ℝ))])
  have upper : (W:ℝ)≤2*((W/P:ℕ):ℝ)*(P:ℝ) := by exact_mod_cast doubled_div pp capacity
  change exp (((c:ℝ)-η)*H N)≤((W/P:ℕ):ℝ)
  apply (mul_le_mul_iff_left₀ (show 0<2*(P:ℝ) by positivity)).mp
  calc
    _ ≤ 2*((W/P:ℕ):ℝ)*(P:ℝ) := cover.trans upper
    _ = _ := by ring

theorem actual_capacity {c : ℚ} {η : ℝ} (ep : 0<η) (room : η<(c:ℝ)) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,exp (((c:ℝ)-η)*H N) ≤
      (BitEpochCostBudget.allowance (LatePrivateCutoffs.units c N)
        (C*((LatePrivateCutoffs.units c N).size+N.size+2)^d):ℝ) := by
  let a : ℝ := 2*((c:ℝ)+1)+4
  have ap : 0<a := by dsimp only [a]; linarith only [ep,room]
  let K : ℝ := 8*((C:ℝ)*a^d+1)
  have Kp : 0<K := by dsimp only [K]; positivity
  apply allowance_capacity (d := d) ep room Kp
    (fun N => C*((LatePrivateCutoffs.units c N).size+N.size+2)^d)
  filter_upwards [clock_width c (ep.trans room)] with N width
  have w := pow_le_pow_left₀ (by positivity : 0≤((LatePrivateCutoffs.units c N).size:ℝ)+N.size+2) width d
  rw [mul_pow] at w
  push_cast
  have base : (1:ℝ)≤(N.size:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N.size)
  have one : 1≤((N.size:ℝ)+1)^d := one_le_pow₀ (n := d) base
  dsimp only [K,a] at *
  nlinarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg C : 0≤(C:ℝ)),one]

theorem false_pass_debit (b : ℕ) (positive : 0<b) (clock : ℝ) (cap : clock≤(2:ℝ)^b) :
    ((2:ℝ)*b/(2:ℝ)^(128*b))*clock ≤ 1/(2:ℝ)^(125*b) := by
  have bb : (b:ℝ)≤(2:ℝ)^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have two : (2:ℝ)≤(2:ℝ)^b := by
    exact_mod_cast (show 2≤(2:ℕ)^b by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) positive)
  have den : 0<(2:ℝ)^(128*b) := by positivity
  have mult : (2:ℝ)*b*clock≤(2:ℝ)^b*(2:ℝ)^b*(2:ℝ)^b :=
    (mul_le_mul_of_nonneg_left cap (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul two bb (Nat.cast_nonneg b) (by positivity)) (by positivity))
  calc
    _ = ((2:ℝ)*b*clock)/(2:ℝ)^(128*b) := by ring
    _ ≤ ((2:ℝ)^b*(2:ℝ)^b*(2:ℝ)^b)/(2:ℝ)^(128*b) :=
      div_le_div_of_nonneg_right mult den.le
    _ = _ := by
      rw [←pow_add,←pow_add,show 128*b=(b+b+b)+(125*b) by omega,pow_add]
      field_simp
      simp only [pow_add]

end BitEpochCostRates

set_option linter.hashCommand false in
#print axioms BitEpochCostRates.actual_capacity
set_option linter.hashCommand false in
#print axioms BitEpochCostRates.clock_le_input
set_option linter.hashCommand false in
#print axioms BitEpochCostRates.false_pass_debit
