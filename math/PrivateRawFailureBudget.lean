module

public import PrivateOriginalRows
public import MainPrivatePrintedScarcity
public import AuxiliaryActualRootLaw

@[expose] public section

/-! Astra 6.2. Summing the represented-endpoint failure price over
every raw private proposal on the fixed schedule still leaves exp(-H). -/
noncomputable section
namespace PrivateRawFailureBudget
open Filter Real IntegerInputScales FifthOwnRationalPopulation
open MainPrivateStoppedDriver
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem affordable : ∀ᶠ N : ℕ in atTop,(printedRaw N:ℝ)*PrivateOriginalRows.failureBudget N≤exp (-H N) := by
  have rate : Tendsto (fun N : ℕ=>log (printedRaw N:ℝ)/H N) atTop (𝓝 (76769986811/44000000000:ℝ)) :=
    MainPrivatePrintedScarcity.raw_limit
  filter_upwards [rate.eventually (gt_mem_nhds (by norm_num : (76769986811/44000000000:ℝ)<2)),
    AuxiliaryActualRootLaw.wide 8 (by norm_num),timeTop.eventually_ge_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 16] with N raw wide high sz
  let n:=N.size
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by dsimp [n];omega)
  have rp : 0<(printedRaw N:ℝ) := by unfold printedRaw;positivity
  have quota : (printedRaw N:ℝ)≤exp (2*H N) :=
    (log_le_iff_le_exp rp).mp ((div_lt_iff₀ (by linarith only [high] : 0<H N)).mp raw).le
  have n1 : (1:ℝ)≤n := by dsimp only [n];exact_mod_cast (show 1≤N.size by omega)
  have sl : sqrt (n:ℝ)≤(n:ℝ) := sqrt_le_iff.mpr ⟨np.le,le_self_pow₀ n1 (by decide : (2:ℕ)≠0)⟩
  have smallExp : 3*H N+log 2≤(n:ℝ)*log 2 := by
    have l2:=log_two_gt_d9
    have h2:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have mul:=mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤log 2 from (show (1/2:ℝ)≤0.6931471803 by norm_num).trans l2.le) np.le
    change 8*H N≤sqrt (n:ℝ) at wide
    linarith only [wide,sl,mul,high,h2]
  have ex := exp_le_exp.mpr smallExp
  rw [exp_add,exp_log (by norm_num : (0:ℝ)<2),←log_pow,exp_log (by positivity : (0:ℝ)<2^n)] at ex
  have den : (0:ℝ)<2^n := by positivity
  have pc : 20*n≤2^(127*n) := by
    have little (k : ℕ) : k<2^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ];omega
    have a:=(little n).le
    have b:=Nat.pow_le_pow_right (by decide : 0<2) (show n+5≤127*n by dsimp only [n];omega)
    rw [pow_add] at b
    nlinarith only [Nat.mul_le_mul_left 20 a,b,show (2:ℕ)^5=32 by decide]
  have pc' : 20*(n:ℝ)≤(2:ℝ)^(127*n) := by exact_mod_cast pc
  have first : (20*(n:ℝ))/(2:ℝ)^(128*n) ≤ 1/(2:ℝ)^n := by
    rw [div_le_div_iff₀ (by positivity) den,one_mul,show 128*n=127*n+n by omega,pow_add]
    exact mul_le_mul_of_nonneg_right pc' den.le
  have second : 1/(16*(2:ℝ)^n)≤1/(2:ℝ)^n :=
    one_div_le_one_div_of_le den (by linarith only [den])
  have cost : PrivateOriginalRows.failureBudget N≤2/(2:ℝ)^n := by
    change _+_≤_
    linarith only [le_trans first (le_refl _), second,show 1/(2:ℝ)^n+1/(2:ℝ)^n=2/(2:ℝ)^n by ring]
  calc
    _ ≤ exp (2*H N)*(2/(2:ℝ)^n) := mul_le_mul quota cost (by unfold PrivateOriginalRows.failureBudget;positivity) (exp_nonneg _)
    _ ≤ exp (-H N) := by
      rw [←mul_div_assoc,div_le_iff₀ den,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
      calc
        exp (2*H N)*2*exp (H N) = exp (3*H N)*2 := by
          rw [mul_right_comm,←exp_add];congr 2;ring
        _ ≤ _ := ex

end PrivateRawFailureBudget
