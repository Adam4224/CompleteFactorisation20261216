module

public import BitTapePanelChance

@[expose] public section

/-! The expensive branch only opens on a cylinder of exactly
reciprocal mass. Sum over eligible schedules before taking the
renewal bound, so no independence between the estimates is needed. -/
noncomputable section
namespace BitTape.Panel
open BitZFair (law readPrefix)
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def gate (P : Engine) (N k : ℕ) := Fair.cylinder (digits N) (List.replicate (width P N k) false)
theorem gate_iff (P : Engine) (N k : ℕ) (w : Stream) : Thin.wins (gateBits P N k w)=true ↔ w ∈ gate P N k := by
  have len : (gateBits P N k w).length=width P N k := by simp [gateBits,readPrefix]
  rw [zeros,len,gate,Fair.cylinder,Set.mem_ofPred,←Nat.add_zero (digits N),←Fair.covers_drop]
  constructor
  · intro h
    rw [←h]
    exact covers _ _
  · intro h
    exact prefix_eq h (by simp)

def loadCost (P : Engine) (N k : ℕ) (w : Stream) : ℝ≥0∞ := extra P N k w
theorem packet (P : Engine) (N k : ℕ) : loadCost P N k =
    (gate P N k).indicator (fun _ => (2:ℝ≥0∞)^width P N k) := by
  funext w
  by_cases h : w ∈ gate P N k
  · simp [loadCost,extra,(gate_iff P N k w).mpr h,h]
  · simp [loadCost,extra,mt (gate_iff P N k w).mp h,h]

theorem expected_packet (P : Engine) (N k : ℕ) : (∫⁻ w, loadCost P N k w ∂law)=1 := by
  rw [packet,lintegral_indicator (show MeasurableSet (gate P N k) from Fair.measurable_cylinder _ _),
    setLIntegral_const,gate,←ofReal_measureReal,Fair.cylinder_mass,List.length_replicate]
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
    ←ENNReal.ofReal_mul (by positivity),←mul_pow]
  norm_num

theorem averaged (P : Engine) (N : ℕ) :
    Measurable (fun w => (factor P N w:ℝ≥0∞)) ∧
      (∫⁻ w, (factor P N w:ℝ≥0∞) ∂law) = 1+count N := by
  have H (k : ℕ) : Measurable (loadCost P N k) := by
    rw [packet]
    exact measurable_const.indicator (Fair.measurable_cylinder _ _)
  have eq (w : Stream) : (factor P N w:ℝ≥0∞)=1+∑ k ∈ Finset.range (count N),loadCost P N k w := by
    simp [factor,loadCost]
  simp_rw [eq]
  constructor
  · exact measurable_const.add (Finset.measurable_sum _ fun i _ => H i)
  · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_finsetSum _ (fun i _ => H i)]
    simp [expected_packet]

def meanPrice (P : Engine) (N : ℕ) := 2*base P N*(1+count N)+1
theorem average (P : Engine) {N : ℕ} (pos : 0<N) :
    (Restart.trial (sample P) .flag).meanCap
      (Restart.initial (sample P) (start N)) (2*cap P N+1) ≤ (meanPrice P N:ℝ≥0∞) := by
  let f := fun w => (factor P N w:ℝ≥0∞)
  have m : Measurable f := (averaged P N).1
  calc
    _ ≤ ∫⁻ w, (↑(2*base P N):ℝ≥0∞)*f w+1 ∂law := by
      apply lintegral_mono
      intro w
      obtain ⟨a,b⟩ := sample_exec P N pos w
      obtain ⟨stop,t,h,eq,_⟩ := Status.halts_tag _ (.inl Compact.Stack.flag)
        (Status.Program.paid _ a b)
      change (Restart.trial (sample P) .flag).after (Restart.initial (sample P) (start N)) t w=_ at eq
      have e := Watch.ticks_min (n:=2*cap P N+1) (Restart.trial (sample P) .flag) w
        (Restart.initial (sample P) (start N)) (t:=t) (by rw [eq];exact stop)
      have le : t ≤ 2*base P N *factor P N w+1 := by
        rw [mul_assoc]
        exact h.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (charge P pos w)))
      simpa only [Machine.truncated,Nat.cast_add,Nat.cast_mul,Nat.cast_one,f] using
        (Nat.cast_le.mpr (e.trans le) : (_:ℝ≥0∞) ≤ _)
    _ = _ := by
      rw [lintegral_add_left (show Measurable (fun w => (↑(2*base P N):ℝ≥0∞)*f w) from measurable_const.mul m),lintegral_const_mul _ m,
        lintegral_const,measure_univ,mul_one]
      simp only [f,(averaged P N).2,meanPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_one]

end BitTape.Panel
#print axioms BitTape.Panel.average
