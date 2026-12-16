module

public import MainPrivatePrefixRate

@[expose] public section

/-! Astra 6.2. The literal finite private caps absorb all six true
prefix opportunity counts, with a positive explicit reserve. -/
noncomputable section
namespace MainPrivatePrintedScarcity
open Finset Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow MainPrivateStoppedClassLaw
open MainPrivateStoppedDriver MainPrivateEpochSuccess MainPrivatePrefixRate
open MainPrivatePrefixCount MainPrivatePrefixMass MainPrivatePrefixEndpoint
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

private def rounded (a d N : ℕ) := (a*timeBits N+d-1)/d

private theorem rounding {a d N : ℕ} (dp : 0<d) :
    ((a:ℝ)/(d:ℝ))*(timeBits N:ℝ) ≤ rounded a d N ∧
    (rounded a d N:ℝ) ≤ ((a:ℝ)/(d:ℝ))*(timeBits N:ℝ)+1 := by
  let w := a*timeBits N
  have e := Nat.div_add_mod (w+d-1) d
  have lt := Nat.mod_lt (w+d-1) dp
  have dl : w≤d*rounded a d N := by
    change w≤d*((w+d-1)/d)
    omega
  have du : d*rounded a d N≤w+d := by
    have base : d*((w+d-1)/d) ≤ w+d-1 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    exact base.trans (Nat.sub_le _ _)
  have dr : (0:ℝ)<(d:ℝ) := Nat.cast_pos.mpr dp
  have wlow : (a:ℝ)*(timeBits N:ℝ)≤(d:ℝ)*(rounded a d N:ℝ) := by exact_mod_cast dl
  have whigh : (d:ℝ)*(rounded a d N:ℝ)≤(a:ℝ)*(timeBits N:ℝ)+(d:ℝ) := by exact_mod_cast du
  rw [div_mul_eq_mul_div]
  constructor
  · rw [div_le_iff₀ dr,mul_comm (rounded a d N:ℝ)]
    exact wlow
  · have eq : ((a:ℝ)*(timeBits N:ℝ))/(d:ℝ)+1 =
        ((a:ℝ)*(timeBits N:ℝ)+(d:ℝ))/(d:ℝ) := by field_simp [dr.ne']
    rw [eq]
    exact (le_div_iff₀ dr).mpr (by simpa only [mul_comm] using whigh)

private theorem rounded_rate (a d : ℕ) (positive : 0<d) :
    Tendsto (fun N : ℕ => log ((2^rounded a d N:ℕ):ℝ)/H N) atTop
      (𝓝 (((a:ℝ)/(d:ℝ))*(83/100))) := by
  have time : Tendsto (fun N : ℕ => (timeBits N:ℝ)*log 2/H N) atTop (𝓝 (83/100:ℝ)) := by
    simpa only [timeBits,mainDegree,Nat.cast_mul] using (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).2
  have low := time.const_mul ((a:ℝ)/(d:ℝ))
  have tiny : Tendsto (fun N : ℕ => log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have high := low.add tiny
  rw [add_zero] at high
  have each : ∀ᶠ N : ℕ in atTop,
      ((a:ℝ)/(d:ℝ))*((timeBits N:ℝ)*log 2/H N) ≤ log ((2^rounded a d N:ℕ):ℝ)/H N ∧
      log ((2^rounded a d N:ℕ):ℝ)/H N≤
        ((a:ℝ)/(d:ℝ))*((timeBits N:ℝ)*log 2/H N)+log 2/H N := by
    filter_upwards [timeTop.eventually_gt_atTop 0] with N Hpos
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,←mul_div_assoc,←mul_assoc,←add_div]
    have l := rounding (a:=a) (N:=N) positive
    constructor
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l.1 (by positivity)) Hpos.le
    · exact div_le_div_of_nonneg_right (by
        have h := mul_le_mul_of_nonneg_right l.2 (log_nonneg (by norm_num : (1:ℝ)≤2))
        simpa only [add_mul,one_mul] using h) Hpos.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high (each.mono (fun _ h => h.1))
    (each.mono (fun _ h => h.2))

def rawRate : ℝ := 76769986811/44000000000
def counterRate (j : ℕ) : ℝ := 38384993411/22000000000-(j:ℝ)*(1077/6875)
private def reserve : ℝ := 1/32000000000

theorem raw_limit : Tendsto (fun N : ℕ => log (printedRaw N:ℝ)/H N) atTop (𝓝 rawRate) := by
  change Tendsto (fun N : ℕ => log ((2^rounded 76769986811 36520000000 N:ℕ):ℝ)/H N) atTop _
  convert rounded_rate 76769986811 36520000000 (by decide) using 2
  norm_num [rawRate]

theorem counter_limit (j : Fin 6) :
    Tendsto (fun N : ℕ => log (printedCounter N j.val:ℝ)/H N) atTop (𝓝 (counterRate j.val)) := by
  change Tendsto (fun N : ℕ =>
    log ((2^rounded (38384993411-3446400000*j.val) 18260000000 N:ℕ):ℝ)/H N) atTop _
  convert rounded_rate (38384993411-3446400000*j.val) 18260000000 (by decide) using 2
  fin_cases j <;> norm_num [counterRate]

private theorem cutoffs : ∀ᶠ N : ℕ in atTop,
    (printedRaw N:ℝ)≤exp ((rawRate+reserve)*H N) ∧
    ∀ j : Fin 6,exp ((counterRate j.val-reserve)*H N)≤(printedCounter N j.val:ℝ) := by
  have r : 0<reserve := by norm_num [reserve]
  have upper := raw_limit.eventually (gt_mem_nhds (by linarith only [r] :
    rawRate<rawRate+reserve))
  have lower : ∀ᶠ N : ℕ in atTop,∀ j : Fin 6,counterRate j.val-reserve<log (printedCounter N j.val:ℝ)/H N := by
    apply eventually_all.mpr
    intro j
    exact (counter_limit j).eventually (lt_mem_nhds (by linarith only [r]))
  filter_upwards [upper,lower,timeTop.eventually_gt_atTop 0] with N up low Hpos
  have pR : (0:ℝ)<printedRaw N := by unfold printedRaw; positivity
  constructor
  · exact (log_le_iff_le_exp pR).mp ((div_lt_iff₀ Hpos).mp up).le
  · intro j
    have pC : (0:ℝ)<printedCounter N j.val := by unfold printedCounter; positivity
    exact (exp_le_exp.mpr ((lt_div_iff₀ Hpos).mp (low j)).le).trans_eq (exp_log pC)

private theorem count_cancel (x : ℝ) :
    rawRate+reserve+(-x*(1077/6875)+reserve)-(38384993411/22000000000-x*(1077/6875)-reserve) =
      -(5/32000000000:ℝ) := by
  unfold rawRate reserve
  ring

private theorem cancellation {N : ℕ} {j : Fin 6} {p : ℝ} (pn : 0≤p)
    (raw : (printedRaw N:ℝ)≤exp ((rawRate+reserve)*H N))
    (counter : exp ((counterRate j.val-reserve)*H N)≤(printedCounter N j.val:ℝ))
    (prefixBound : p≤exp ((-(j.val:ℝ)*(1077/6875)+reserve)*H N)) :
    (printedRaw N:ℝ)*p/((printedCounter N j.val:ℝ)+1)≤exp (-(5/32000000000:ℝ)*H N) := by
  calc
    _ ≤ (exp ((rawRate+reserve)*H N)*exp ((-(j.val:ℝ)*(1077/6875)+reserve)*H N))/
        exp ((counterRate j.val-reserve)*H N) := by
      apply div_le_div₀ (by positivity) (mul_le_mul raw prefixBound pn (by positivity)) (by positivity)
      exact counter.trans (by linarith)
    _ = _ := by
      rw [←exp_add,←exp_sub,←add_mul,←sub_mul]
      unfold counterRate
      rw [count_cancel]

theorem eventual_scarcity (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) (k : ℕ) (hK : cap (u*v)≤2^k)
        (I : Classes u v),
      ((∑ j,windowDebit hK I j)+launchDebit hK I) ≤ 6*exp (-(5/32000000000:ℝ)*H N) := by
  have rate := uniform_rate (ε:=reserve) (by norm_num [reserve])
  filter_upwards [rate,cutoffs,lower_class_count rh grh,eventual_quota_count,
    eventually_gt_atTop (0:ℕ)] with N a bc cl count np
  intro odd rough u v hu hv eq k hK I
  subst N
  have capPos : 0<cap (u*v) := Nat.sqrt_pos.mpr (by omega)
  have classLow := cl odd
  have nonnegative (event : Classes u v→Prop) : 0≤singleMass hK event := by
    unfold singleMass
    exact sum_nonneg (fun c _ => by
      by_cases h : event c
      · simpa only [if_pos h,MainPrivateJointSign.pointWeight] using
          MainPrivateJointSign.pointWeight_nonneg hK c
      · simp only [if_neg h,le_refl])
  have hWin (j : Fin 5) : windowDebit hK I j ≤ exp (-(5/32000000000:ℝ)*H (u*v)) := by
    have localBound := (window_mass hK I j (count rough (before j)) classLow capPos).trans (a rough (before j))
    rw [before_card] at localBound
    exact cancellation (j:=j.castSucc) (nonnegative _) bc.1 (bc.2 _) localBound
  have hLaunch : launchDebit hK I ≤ exp (-(5/32000000000:ℝ)*H (u*v)) := by
    have localBound := (launch_mass hK I (count rough univ) classLow capPos).trans (a rough univ)
    simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at localBound
    exact cancellation (j:=5) (nonnegative _) bc.1 (bc.2 _) localBound
  have w := sum_le_sum (s:=univ) (fun j _ => hWin j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at w
  linarith only [w,hLaunch]

end MainPrivatePrintedScarcity
