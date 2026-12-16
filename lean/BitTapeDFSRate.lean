module

public import BitTapeDFSLimit
public import BitYCutoff
public import BitYRatioCoin

@[expose] public section

/-! A fixed power m of the rounded binary cutoff contributes m times
the leading coefficient. A polynomial in bit length and a vanishing
reciprocal-success exponent fit in arbitrary positive slack. -/
noncomputable section
namespace BitTape.DFS
open Filter Real IntegerInputScales
open BitYCutoff (f f_pos f_limit poly_upper e_pos)
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)
open FifthOwnRationalPopulation (timeTop)
open scoped ENNReal Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {B : Node} {m k : ℕ}

theorem power_size (hm : 1 ≤ m) (n u d : ℕ) :
    (n+2)^d * 2^(m*u.size) ≤ (2^(d+1)*(1+n)^d*(1+u))^m := by
  have h : (n+2)^d≤((n+2)^d)^m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0<(n+2)^d) hm
  rw [Nat.mul_comm m u.size,pow_mul]
  apply (Nat.mul_le_mul_right _ h).trans
  rw [←mul_pow]
  apply Nat.pow_le_pow_left
  have a := Nat.pow_le_pow_left (show n+2≤2*(1+n) by omega) d
  apply (Nat.mul_le_mul a (BitYRatio.power_size u)).trans
  exact le_of_eq (by rw [mul_pow,pow_succ];ring)

theorem power_cap (hm : 1 ≤ m) (late : 15≤k) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((N.size:ℝ)+2)^d * 2^(m*(f k N).size) * exp (epsilon k * H N)
      ≤ exp (((m:ℝ)*(pivot k+epsilon k)+epsilon k)*H N) := by
  have gap : pivot k+epsilon k/2<pivot k+epsilon k := by linarith [e_pos k]
  filter_upwards [poly_upper (f_pos k) (f_limit late) gap (2^(d+1)) d] with N b
  calc
    _ ≤ exp ((pivot k+epsilon k)*H N)^m * exp (epsilon k*H N) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) b m)
      exact_mod_cast power_size hm N.size (f k N) d
    _ = _ := by rw [←exp_nat_mul,←exp_add];congr 1;ring

theorem power_growth (hm : 1 ≤ m)
    (h : ∃ᶠ k : ℕ in atTop, 15≤k ∧ ∃ d : ℕ, ∀ᶠ N : ℕ in atTop,
      RunsNode B N (ENNReal.ofReal (((N.size:ℝ)+2)^d * 2^(m*(f k N).size) *
        exp (epsilon k * H N)))) :
    Growth B ((m:ℝ)*(64/9:ℝ)^(1/3:ℝ)) := by
  intro δ pos
  have small := PrintedScheduleCoefficient.eps_limit.eventually
    (gt_mem_nhds (show 0<δ/(11*(m:ℝ)+1) by positivity))
  obtain ⟨k,⟨late,d,runs⟩,ek⟩ := (h.and_eventually small).exists
  have eps := (lt_div_iff₀ (by positivity : 0<11*(m:ℝ)+1)).mp ek
  have upper := (PrintedScheduleCoefficient.upper k (by omega)).2
  have gap : (m:ℝ)*(pivot k+epsilon k)+epsilon k ≤ (m:ℝ)*(64/9:ℝ)^(1/3:ℝ)+δ := by
    linarith only [eps,mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg m)]
  filter_upwards [runs,power_cap hm late d,timeTop.eventually_ge_atTop 0] with N r b hp
  exact r.mono (ENNReal.ofReal_le_ofReal (b.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right gap hp))))

theorem triple_growth
    (h : ∃ᶠ k : ℕ in atTop, 15≤k ∧ ∃ d : ℕ, ∀ᶠ N : ℕ in atTop,
      RunsNode B N (ENNReal.ofReal (((N.size:ℝ)+2)^d * 2^(3*(f k N).size) *
        exp (epsilon k * H N)))) :
    Growth B (3*(64/9:ℝ)^(1/3:ℝ)) := by
  simpa only [Nat.cast_ofNat] using power_growth (m:=3) (by decide) h

end BitTape.DFS
#print axioms BitTape.DFS.power_growth
#print axioms BitTape.DFS.triple_growth
