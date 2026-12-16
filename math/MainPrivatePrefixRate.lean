module

public import MainPrivatePrefixEndpoint
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! Astra 6.2. The literal tagged-window prefix loss is its
factorial entropy, uniformly across the actual square cosets. -/
noncomputable section
namespace MainPrivatePrefixRate
open Finset Filter Real IntegerInputScales FifthOwnRationalPopulation
open MainPrivatePrefixCount MainPrivatePrefixMass MainPrivatePrefixEndpoint
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000

private theorem log_factorial (k : ℕ) :
    (k:ℝ)*log (k:ℝ)-(k:ℝ)≤log (k.factorial:ℝ) := by
  by_cases zero : k=0
  · subst k
    simp
  have kp : (0:ℝ)<(k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  have fp : (0:ℝ)<(k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have term : (k:ℝ)^k/(k.factorial:ℝ)≤exp (k:ℝ) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    simpa only [sum_singleton] using
      ((Real.summable_pow_div_factorial (k:ℝ)).sum_le_tsum ({k} : Finset ℕ)
        (fun j _ => by positivity))
  have q := log_le_log (div_pos (pow_pos kp _) fp) term
  rw [log_div (pow_pos kp _).ne' fp.ne',log_pow,log_exp] at q
  linarith only [q]

private theorem price_log (N : ℕ) (j : Fin 5) :
    log (price N j)≤(log 288+1)*(MainRoutedSchedule.count N j:ℝ)-
      (MainRoutedSchedule.count N j:ℝ)*log (MainRoutedSchedule.count N j:ℝ) := by
  unfold price
  rw [log_div (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',log_pow]
  linarith only [log_factorial (MainRoutedSchedule.count N j)]

private theorem normalized_size :
    Tendsto (fun N : ℕ => log (N.size:ℝ)/H N) atTop (𝓝 0) := by
  have w := InputDegreeScale.secondLog.mul scaleTop.inv_tendsto_atTop
  rw [mul_zero] at w
  apply w.congr'
  filter_upwards with N
  change (log (N.size:ℝ)/lam N)*(rootScale N)⁻¹=log (N.size:ℝ)/(rootScale N*lam N)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem normalized_count (j : Fin 5) :
    Tendsto (fun N : ℕ => (MainRoutedSchedule.count N j:ℝ)/H N) atTop (𝓝 0) := by
  have w := (MainPrivateEntropyLimit.countScale j).mul lamTop.inv_tendsto_atTop
  rw [mul_zero] at w
  apply w.congr'
  filter_upwards with N
  change ((MainRoutedSchedule.count N j:ℝ)/rootScale N)*(lam N)⁻¹ =
    (MainRoutedSchedule.count N j:ℝ)/(rootScale N*lam N)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

private def auxLog (N : ℕ) (J : Finset (Fin 5)) : ℝ :=
  log (896*5^5)+5*log (N.size:ℝ)+∑ j∈J,
    ((log 288+1)*(MainRoutedSchedule.count N j:ℝ)-
      (MainRoutedSchedule.count N j:ℝ)*log (MainRoutedSchedule.count N j:ℝ))

private theorem aux_limit (J : Finset (Fin 5)) :
    Tendsto (fun N : ℕ => auxLog N J/H N) atTop (𝓝 (-(J.card:ℝ)*(1077/6875))) := by
  have constant : Tendsto (fun N : ℕ => log (896*5^5)/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using
      (timeTop.inv_tendsto_atTop.const_mul (log (896*5^5)))
  have each (j : Fin 5) :
      Tendsto (fun N : ℕ => ((log 288+1)*(MainRoutedSchedule.count N j:ℝ)-
        (MainRoutedSchedule.count N j:ℝ)*log (MainRoutedSchedule.count N j:ℝ))/H N)
        atTop (𝓝 (-(1077/6875))) := by
    have h := ((normalized_count j).const_mul (log 288+1)).sub (MainPrivateEntropyLimit.windowEntropy j)
    simpa only [mul_zero,zero_sub,sub_div,mul_div_assoc] using h
  have eachSum := tendsto_finsetSum J (fun j _ => each j)
  simp only [sum_const,nsmul_eq_mul,←neg_mul,←mul_neg] at eachSum
  have start := (constant.add (normalized_size.const_mul (5:ℝ))).add eachSum
  simpa only [auxLog,add_div,sum_div,mul_div_assoc,mul_zero,zero_add,mul_neg,neg_mul] using start

private theorem scale_le (N : ℕ) : KalaiOuterAcceptance.scale N≤N.size+2 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  apply (Nat.sqrt_le_self _).trans
  rw [pow_add,show 2^2=4 by decide,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.lt_size_self N).le

private theorem geom_bound {N : ℕ} (Npos : 0<N) (J : Finset (Fin 5)) :
    prefixCost N J ≤ exp (auxLog N J)*(MainPrivateGenusLimit.squareMapCard N:ℝ) := by
  let C := (896:ℝ)*((KalaiOuterAcceptance.scale N:ℝ)+1)^5
  let P := ∏ j∈J,price N j
  let g : ℝ := MainPrivateGenusLimit.squareMapCard N
  have cp : 0<C := by dsimp only [C]; positivity
  have pc (j : Fin 5) : 0<price N j := by unfold price; positivity
  have pp : 0<P := prod_pos (fun j _ => pc j)
  have ns : (0:ℝ)<N.size := Nat.cast_pos.mpr (Nat.size_pos.mpr Npos)
  have fits : ((KalaiOuterAcceptance.scale N:ℝ)+1)≤5*(N.size:ℝ) := by
    have g₀ : (1:ℝ)≤N.size := by exact_mod_cast Nat.size_pos.mpr Npos
    have e := scale_le N
    have g₁ : (KalaiOuterAcceptance.scale N:ℝ)≤(N.size:ℝ)+2 := by exact_mod_cast e
    linarith only [g₀,g₁]
  have coeff : C≤(896*5^5:ℝ)*(N.size:ℝ)^5 := by
    change (896:ℝ)*((KalaiOuterAcceptance.scale N:ℝ)+1)^5≤_
    rw [mul_assoc,←mul_pow]
    gcongr
  have logC := log_le_log cp coeff
  rw [log_mul (by norm_num : (896*5^5:ℝ)≠0) (pow_pos ns _).ne',log_pow] at logC
  have logP := sum_le_sum (s:=J) (fun j _ => price_log N j)
  have actual : log (C*P)≤auxLog N J := by
    rw [log_mul cp.ne' pp.ne',show log P=∑ j∈J,log (price N j) from
      log_prod (s:=J) (f:=price N) (fun j _ => (pc j).ne')]
    exact add_le_add logC logP
  have realBound := (log_le_iff_le_exp (mul_pos cp pp)).mp actual
  have nonneg : 0≤g := by dsimp only [g]; positivity
  change C*g*P ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right realBound nonneg

theorem uniform_rate {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,MainPrivateGenusLimit.Rough N →
      ∀ J : Finset (Fin 5),
        prefixCost N J ≤ exp ((-(J.card:ℝ)*(1077/6875)+ε)*H N) := by
  have eps : 0<ε/2 := by positivity
  have all : ∀ᶠ N : ℕ in atTop,∀ J : Finset (Fin 5),
      auxLog N J/H N < -(J.card:ℝ)*(1077/6875)+ε/2 := by
    apply eventually_all.mpr
    intro J
    exact (aux_limit J).eventually (gt_mem_nhds (by linarith only [eps]))
  filter_upwards [all,MainPrivateGenusLimit.eventualCap eps,timeTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with N limits genus htime np rough J
  have bytime := (div_lt_iff₀ htime).mp (limits J)
  calc
    _ ≤ exp (auxLog N J)*(MainPrivateGenusLimit.squareMapCard N:ℝ) := geom_bound np J
    _ ≤ exp ((-(J.card:ℝ)*(1077/6875)+ε/2)*H N)*exp ((ε/2)*H N) :=
      mul_le_mul (exp_le_exp.mpr bytime.le) (genus rough) (by positivity) (by positivity)
    _ = _ := by rw [←exp_add]; congr 1; ring

end MainPrivatePrefixRate
