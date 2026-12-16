module

public import BitPrivateNumberSchedule
public import BitPrivateSinglePrimePrice
public import LateInternalChargedWork

@[expose] public section

/-! The descendant work allowance is a numerical schedule operation. It
uses the largest reached frame quota and the actual depth-first budget. -/
namespace BitPrivateChildAllowance

open Filter Real IntegerInputScales
open AuxiliaryExecutedCounters (Calls)
open LateInternalChargedWork (poly localWork mainLimit)
open LateInternalGatePrices (genus elliptic)
open BitScreenArithmeticGenusPrefix (Trial)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open scoped Topology
set_option maxHeartbeats 2450000
set_option maxRecDepth 9500

def localDebit (N C d : ℕ) (cfg : BitPrivateInternalInput.Params) (u : Calls) : ℕ :=
  let a := if cfg.high then genus (2^cfg.lower)+elliptic (2^cfg.cut) else genus (2^cfg.cut)
  poly N C d*(u.raw*genus cfg.rational+u.algebraic*a+u.candidates)

theorem local_eq {N : ℕ} (pos : 0 < N) (k C d e : ℕ) (u : Calls) :
    localDebit N C d (BitPrivateNumberSchedule.frame k N e) u = localWork k N C d e u := by
  classical
  rw [BitPrivateNumberSchedule.frame_eq pos]
  by_cases hi : MainInternalRationalOddsScale.high N e
  · simp only [localDebit, localWork, BitPrivateInternalInput.reference, decide_eq_true hi, if_true, if_pos hi]
  · simp only [localDebit, localWork, BitPrivateInternalInput.reference, decide_eq_false hi,
      Bool.false_eq_true, if_false, if_neg hi]

def frameDebit (N C d : ℕ) (cfg : BitPrivateInternalInput.Params) : ℕ :=
  poly N C d + localDebit N C d cfg ⟨cfg.raw,cfg.algebraic,cfg.candidates⟩

def maxFrames (k N C d : ℕ) : ℕ → ℕ
  | 0 => poly N C d
  | j+1 => max (maxFrames k N C d j)
      (frameDebit N C d (BitPrivateNumberSchedule.frame k N (BitPrivateNumberSchedule.level k N (j+1))))

theorem maxFrames_within {k N C d one : ℕ} (pos : 0 < N)
    (limits : LateInternalRecursiveWork.LocalBudget k N one (poly N C d) (localWork k N C d)) (j : ℕ) :
    maxFrames k N C d j ≤ one := by
  induction j with
  | zero => exact limits.edgeLe
  | succ j ih =>
    rw [maxFrames]
    apply max_le ih
    unfold frameDebit
    rw [local_eq pos, BitPrivateNumberSchedule.level_eq pos k (j+1), BitPrivateNumberSchedule.frame_eq pos]
    exact limits.frame j _ le_rfl le_rfl le_rfl

def bound (k N C d : ℕ) : ℕ :=
  (maxFrames k N C d (N.size.size+5)+poly N C d)*LateInternalOverhead.multiplier N

theorem exponential {k : ℕ} (late : 15 ≤ k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, (bound k N C d:ℝ) ≤ exp ((958/1000:ℝ)*H N) := by
  filter_upwards [LateInternalChargedWork.localBudget late C d, eventually_gt_atTop (0:ℕ),
    LateInternalOverhead.multiplierRate (1/2000) (by norm_num),
    LateInternalOverhead.polynomial (1/2000) 2 (by norm_num) (by norm_num) 0] with N limit pos mulCap factor
  have initial : (poly N C d:ℝ) ≤ (mainLimit N:ℝ) := by exact_mod_cast limit.edgeLe
  have frames : (maxFrames k N C d (N.size.size+5):ℝ) ≤ (mainLimit N:ℝ) := by
    exact_mod_cast maxFrames_within pos limit (N.size.size+5)
  have unit : (mainLimit N:ℝ) ≤ exp ((957/1000:ℝ)*H N) := Nat.floor_le (exp_pos _).le
  have double : (2:ℝ) ≤ exp ((1/2000:ℝ)*H N) := by simpa only [pow_zero,mul_one] using factor
  unfold bound
  push_cast
  calc
    _ ≤ (exp ((957/1000:ℝ)*H N)+exp ((957/1000:ℝ)*H N))*exp ((1/2000:ℝ)*H N) :=
      mul_le_mul (add_le_add (frames.trans unit) (initial.trans unit)) mulCap (by positivity) (by positivity)
    _ = (2:ℝ)*exp ((957/1000:ℝ)*H N)*exp ((1/2000:ℝ)*H N) := by ring
    _ ≤ exp ((1/2000:ℝ)*H N)*exp ((957/1000:ℝ)*H N)*exp ((1/2000:ℝ)*H N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right double (by positivity)) (by positivity)
    _ = _ := by rw [←exp_add, ←exp_add]; congr 1; ring

theorem actual_source {k : ℕ} (late : 15 ≤ k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (g : Trial)
      (p Q r : ℕ) (i : Fin 5) {n : ℕ} (f : FieldIncidences.Form (n+2))
      (xs : List (Option ℤ)) (bad : ℤ) (bits tail : List Bool) (paid : ℕ) (out : Outcome N Word),
      BitPrivateSinglePrimePrice.metered rh grh g N p Q r C d (bound k N C d) i
        (BitPrivateNumberSchedule.top k N i) (BitPrivateNumberSchedule.schedule k N) f xs bad bits =
        some ((paid,out),tail) → (paid:ℝ) ≤ exp ((960/1000:ℝ)*H N) := by
  filter_upwards [exponential late C d,BitPrivateSinglePrimePrice.path_bounded late C d,
    eventually_gt_atTop (0:ℕ)] with N child source pos
  intro rh grh g p Q r i n f xs bad bits tail paid out hit
  rw [BitPrivateNumberSchedule.top_eq pos k i, BitPrivateNumberSchedule.schedule_eq pos k] at hit
  exact source rh grh g p Q r (bound k N C d) i f xs bad bits tail paid out child hit

end BitPrivateChildAllowance

set_option linter.hashCommand false in
#print axioms BitPrivateChildAllowance.actual_source
