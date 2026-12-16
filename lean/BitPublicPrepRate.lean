module

public import BitPrivateInitializedSlot
public import LateInternalOverhead

@[expose] public section

/-! Astra 6.2. A numerical public preparation allowance with quadratic
dependence on retained pages and linear dependence on the scalar history. -/
namespace BitPublicPrepRate

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open scoped Topology
set_option maxHeartbeats 5500000

def power (k : ℕ) : ℕ := 4*(k+1)^2+100

def weight (k N : ℕ) : ℕ :=
  LateInternalOverhead.multiplier N^4*(1024*(N.size+1)^2)^power k

def prep (k N pages : ℕ) : ℕ :=
  weight k N*((pages+1)^2+BitPrivateInitializedSlot.raw k N+1)

theorem weight_bound (k : ℕ) (η : ℝ) (positive : 0<η) :
    ∀ᶠ N : ℕ in atTop,(weight k N:ℝ)≤exp (η*H N) := by
  let d := power k
  filter_upwards [LateInternalOverhead.multiplierRate (η/8) (by positivity),
    LateInternalOverhead.polynomial (η/2) ((1024:ℝ)^d) (by positivity) (by positivity) (2*d)]
    with N nodes small
  have four := pow_le_pow_left₀ (Nat.cast_nonneg (LateInternalOverhead.multiplier N) : (0:ℝ)≤_) nodes 4
  have ff : (exp (η/8*H N))^4=exp (η/2*H N) := by rw [←exp_nat_mul]; congr 1; norm_num; ring
  rw [ff] at four
  have fit : ((1024:ℝ)*((N.size:ℝ)+1)^2)^d≤exp (η/2*H N) := by
    rw [mul_pow,←pow_mul]
    exact small
  calc
    (weight k N:ℝ) ≤ exp (η/2*H N)*exp (η/2*H N) := by
      unfold weight
      push_cast
      exact mul_le_mul four fit (by positivity) (exp_pos _).le
    _ = exp (η*H N) := by rw [←exp_add]; congr 1; ring

theorem actual {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ pages : ℕ,0<pages→
      (pages:ℝ)≤exp ((LateAuxiliarySchedule.base k+LateAuxiliarySchedule.reserve k/16)*H N) →
      (prep k N pages:ℝ)≤exp ((2*LateAuxiliarySchedule.base k+11*LateAuxiliarySchedule.reserve k/64)*H N) := by
  let B := LateAuxiliarySchedule.base k
  let ρ := LateAuxiliarySchedule.reserve k
  have rho : 0<ρ := by dsimp only [ρ,LateAuxiliarySchedule.reserve,LateAuxiliarySchedule.epsilon]; positivity
  have base : (95/100:ℝ)≤B := (LateAuxiliarySchedule.baseRange (by omega : 12≤k)).1
  have little : ρ≤1/16 := by
    have powerNat : (2:ℕ)^2≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤k)
    have powerReal : (4:ℝ)≤((2^k:ℕ):ℝ) := by exact_mod_cast powerNat
    have e : LateAuxiliarySchedule.epsilon k≤1/4 := by
      unfold LateAuxiliarySchedule.epsilon
      exact one_div_le_one_div_of_le (by norm_num) powerReal
    dsimp only [ρ,LateAuxiliarySchedule.reserve]
    exact (pow_le_pow_left₀ (by unfold LateAuxiliarySchedule.epsilon; positivity) e 2).trans_eq (by norm_num)
  have gap : B+ρ/4+1077/1375<2*B+ρ/8 := by linarith only [base,little]
  filter_upwards [weight_bound k (ρ/64) (by positivity),
    LateInternalOverhead.polynomial (ρ/32) 6 (by positivity) (by norm_num) 0,
    (LatePrivateCutoffs.raw_limit late).eventually (gt_mem_nhds gap),timeTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with N w sixty raw hp pos
  intro pages posPage pagesPrice
  let Z := exp ((2*B+ρ/8)*H N)
  have rawPos : 0<LatePrivateCutoffs.raw k N := Nat.pow_pos (by decide)
  have rawEnough : (BitPrivateInitializedSlot.raw k N:ℝ)≤Z := by
    rw [BitPrivateInitializedSlot.raw_eq pos k]
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr rawPos)).mp ((div_lt_iff₀ hp).mp raw).le
  have front : ((pages:ℝ)+1)^2≤4*Z := by
    have size : (1:ℝ)≤pages := by exact_mod_cast (Nat.succ_le_of_lt posPage)
    have sq : (exp ((B+ρ/16)*H N))^2=Z := by dsimp only [Z]; rw [←exp_nat_mul]; congr 1; norm_num; ring
    calc
      ((pages:ℝ)+1)^2 ≤ (2*(pages:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ (2*exp ((B+ρ/16)*H N))^2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left pagesPrice (by norm_num)) 2
      _ = 4*Z := by rw [mul_pow,sq]; norm_num
  have z1 : 1≤Z := one_le_exp (mul_nonneg (by linarith only [base,rho]) hp.le)
  have body : ((pages:ℝ)+1)^2+(BitPrivateInitializedSlot.raw k N:ℝ)+1≤6*Z := by linarith only [front,rawEnough,z1]
  have fixed : (6:ℝ)≤exp (ρ/32*H N) := by simpa only [pow_zero,mul_one] using sixty
  calc
    (prep k N pages:ℝ) ≤ exp (ρ/64*H N)*(6*Z) := by
      unfold prep
      push_cast
      exact mul_le_mul w body (by positivity) (exp_pos _).le
    _ ≤ exp (ρ/64*H N)*(exp (ρ/32*H N)*Z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fixed (by dsimp only [Z]; positivity)) (exp_pos _).le
    _ = _ := by dsimp only [Z]; rw [←exp_add,←exp_add]; congr 1; ring

end BitPublicPrepRate

set_option linter.hashCommand false in
#print axioms BitPublicPrepRate.actual
