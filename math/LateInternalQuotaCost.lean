module

public import LateInternalCounterQuotas

@[expose] public section

/-! Astra 6.2. Upper charge on the same native inverse-odds counters
used by the stopped search, with all integer ceilings retained. -/
noncomputable section
namespace LateInternalQuotaCost

open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open FifthHighBoxes (E)
open LateInternalCounterQuotas
open MainInternalRationalOddsScale (high)
open scoped Classical Topology
set_option maxRecDepth 17500
set_option maxHeartbeats 5200000

private theorem reserveUpper {k : ℕ} (late : 15≤k) : reserveQ k≤1/100000000 := by
  have z : (32768:ℚ)≤((2^k:ℕ):ℚ) := by
    exact_mod_cast (show (2:ℕ)^15≤2^k from Nat.pow_le_pow_right (by decide) late)
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32768) z
  unfold reserveQ
  exact (pow_le_pow_left₀ (by positivity) u 2).trans (by norm_num)

private theorem small (k : ℕ) (late : 15≤k) :
    (0≤rawHi k ∧ rawHi k≤41/100) ∧ (0≤rawLo k ∧ rawLo k≤1151/1000) ∧
    (0≤algHi k ∧ algHi k≤407/1000) ∧ (0≤algLo k ∧ algLo k≤1151/1000) := by
  have r := reserveUpper late
  have p := (reservePos k).le
  simp only [rawHi,rawLo,algHi,algLo,FifthPrintedRawQuota.high,FifthPrintedRawQuota.delta,
    FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.sourceLoss,FifthPrintedRawQuota.alpha,
    FifthPrintedRawQuota.kappa,FifthPrintedRawQuota.shrink,FifthPrintedRawQuota.theta]
  norm_num
  repeat' constructor
  all_goals linarith only [r,p]

private theorem timeRate :
    Tendsto (fun N : ℕ=>E (timeBits N)/H N) atTop (𝓝 (83/100:ℝ)) := by
  simpa only [E,timeBits,mainDegree,Nat.cast_mul] using
    (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).2

private theorem quota {c d : ℚ} (c0 : 0≤c) (cd : c≤d) {N : ℕ}
    (Hpos : 0≤H N) (scale : E (timeBits N)≤(8301/10000:ℝ)*H N)
    (round : log 2≤H N/10000) :
    (MainInternalCleanQuotas.quota N c:ℝ)≤exp ((((d:ℝ)*(8301/10000)+1/10000))*H N) := by
  have p0 : (0:ℝ)≤c := by exact_mod_cast c0
  have dr : (c:ℝ)≤d := by exact_mod_cast cd
  have x : (⌈c*(timeBits N:ℚ)⌉₊:ℝ)≤(c:ℝ)*(timeBits N:ℝ)+1 := by
    exact_mod_cast (Nat.ceil_lt_add_one (show 0≤c*(timeBits N:ℚ) by positivity)).le
  have y := mul_le_mul_of_nonneg_right x (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [add_mul,one_mul,mul_assoc] at y
  change E (⌈c*(timeBits N:ℚ)⌉₊)≤(c:ℝ)*E (timeBits N)+log 2 at y
  have first := mul_le_mul_of_nonneg_left scale p0
  have second := mul_le_mul_of_nonneg_right dr (mul_nonneg (by norm_num : (0:ℝ)≤8301/10000) Hpos)
  have result : E (⌈c*(timeBits N:ℚ)⌉₊)≤(((d:ℝ)*(8301/10000)+1/10000))*H N :=
    by nlinarith only [y,first,second,round]
  unfold MainInternalCleanQuotas.quota
  rw [Nat.cast_pow,Nat.cast_ofNat,←exp_log (by norm_num : (0:ℝ)<2),←exp_nat_mul]
  exact exp_le_exp.mpr result

theorem actual {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e : ℕ,
      (raw k N e:ℝ)≤exp ((956/1000:ℝ)*H N) ∧
      (alg k N e:ℝ)≤exp ((if high N e then (339/1000:ℝ) else (956/1000:ℝ))*H N) := by
  obtain ⟨hr,lr,ha,la⟩ := small k late
  filter_upwards [timeRate.eventually (gt_mem_nhds (by norm_num : (83/100:ℝ)<8301/10000)),
    timeTop.eventually_ge_atTop (10000*log 2),timeTop.eventually_gt_atTop 0] with N scale rnd hp
  intro e
  have fit := ((div_lt_iff₀ hp).mp scale).le
  have round : log 2≤H N/10000 := (le_div_iff₀ (by norm_num : (0:ℝ)<10000)).mpr (by linarith only [rnd])
  have reach {a b : ℚ} (ap : 0≤a) (ab : a≤b) {u : ℝ} (small : ((b:ℝ)*(8301/10000)+1/10000)≤u) :
      (MainInternalCleanQuotas.quota N a:ℝ)≤exp (u*H N) :=
    (quota ap ab hp.le fit round).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right small hp.le))
  by_cases highCase : high N e
  · simpa only [raw,alg,if_pos highCase] using
      And.intro (reach hr.1 hr.2 (by norm_num : ((41/100:ℚ):ℝ)*(8301/10000)+1/10000≤956/1000))
        (reach ha.1 ha.2 (by norm_num : ((407/1000:ℚ):ℝ)*(8301/10000)+1/10000≤339/1000))
  · simpa only [raw,alg,if_neg highCase] using
      And.intro (reach lr.1 lr.2 (by norm_num : ((1151/1000:ℚ):ℝ)*(8301/10000)+1/10000≤956/1000))
        (reach la.1 la.2 (by norm_num : ((1151/1000:ℚ):ℝ)*(8301/10000)+1/10000≤956/1000))

end LateInternalQuotaCost
set_option linter.hashCommand false in
#print axioms LateInternalQuotaCost.actual
