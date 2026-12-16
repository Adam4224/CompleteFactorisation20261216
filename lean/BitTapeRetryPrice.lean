module

public import BitTapeRetryLaw
public import BitTapeRetryRun
public import BitTapeRetryMean

@[expose] public section

/-! Integrate each truncated deadline before solving the retry inequality.
This uses the exact stopping-time clock of one attempt on every input
stream. It does not multiply a worst-case cap by the retry count. -/
noncomputable section
namespace BitTape.Retry
open MeasureTheory BitZFair
open scoped ENNReal
open Watch (start ticks cost)
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool)
    (x : Watch.Inner I Q) (n : ℕ)

def trial := machine M accept x.control

def success := law.real {w | good M accept x n w}

theorem split : success M accept x n + law.real (failure M accept x n) = 1 := by
  have e := measureReal_add_measureReal_compl (μ:=law) (good_measurable M accept x n)
  rw [probReal_univ] at e
  exact e

theorem pointwise (zero : x.cursor=0) (d : ℕ) (w : Stream) :
    (trial M accept x).truncated (start x n) d w ≤
      (4*M.truncated x n w+3) + (failure M accept x n).indicator
        (fun v => (trial M accept x).truncated (start x n) d (nextStream M x n v)) w := by
  change (duration M accept x n w d : ℝ≥0∞) ≤ _
  have price : 4*M.truncated x n w+3 = ((cost (ticks M w x n)+1:ℕ):ℝ≥0∞) := by
    unfold Machine.truncated cost
    push_cast
    ring
  rw [price]
  by_cases a : good M accept x n w
  · rw [Set.indicator_of_notMem (show w∉failure M accept x n from fun e => e a),add_zero]
    exact Nat.cast_le.mpr ((wins M accept x n w a d).trans (Nat.le_succ _))
  · rw [Set.indicator_of_mem (show w∈failure M accept x n from a)]
    have b := Nat.cast_le (α:=ℝ≥0∞) |>.mpr (losses M accept x n zero w a d)
    rw [Nat.cast_add] at b
    exact b

theorem cap_inequality (zero : x.cursor=0) (d : ℕ) :
    (trial M accept x).meanCap (start x n) d ≤
      4*M.meanCap x n+3 + law (failure M accept x n) * (trial M accept x).meanCap (start x n) d := by
  have a := M.truncated_measurable x n
  have b := (trial M accept x).truncated_measurable (start x n) d
  have h := lintegral_mono (μ:=law) (pointwise M accept x n zero d)
  have fm : Measurable (fun v => 4*M.truncated x n v) := measurable_const.mul a
  have gm : Measurable (fun v => 4*M.truncated x n v+3) := fm.add measurable_const
  rw [lintegral_add_left gm,
    lintegral_add_left fm, lintegral_const_mul _ a,
    lintegral_const, measure_univ,mul_one,lintegral_indicator (failure_measurable M accept x n),
    fail_charge M accept x n b] at h
  exact h

theorem cap_real (zero : x.cursor=0) (d : ℕ) :
    success M accept x n * ((trial M accept x).meanCap (start x n) d).toReal ≤
      4*(M.meanCap x n).toReal+3 := by
  have a := M.meanCap_ne_top x n
  have b := (trial M accept x).meanCap_ne_top (start x n) d
  have c := measure_ne_top law (failure M accept x n)
  have h := ENNReal.toReal_mono (by finiteness) (cap_inequality M accept x n zero d)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_mul,←measureReal_def] at h
  norm_num at h
  have e := split M accept x n
  rw [show success M accept x n = 1-law.real (failure M accept x n) by linarith]
  linarith

end BitTape.Retry
#print axioms BitTape.Retry.cap_real
