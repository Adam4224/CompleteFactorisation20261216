module

public import ReachedFloorCounterDraft
public import SmallFactorStreamedTrials

@[expose] public section

/-! Execute the three stopped quotas on the actual reached suffix. The finite
proper-factor test checks the unique value already present in the report. -/
namespace BitPrivateFrameInput

open AuxiliaryExecutedCounters (Calls)
open FifthRecursiveSourceTransaction (Result)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FairStoppedSuffix (Reader)
open SmallFactorStreamedTrials (Input ret thenRead transform)

def properMark (N : ℕ) : Option ℕ → Bool
  | none => false
  | some d => decide (1 < d ∧ d < N ∧ d ∣ N)

theorem proper_mark (N : ℕ) (val : Option ℕ) :
    properMark N val = @decide (∃ d, val = some d ∧ 1 < d ∧ d < N ∧ d ∣ N)
      (Classical.propDecidable _) := by
  classical
  cases val with
  | none => simp [properMark]
  | some d =>
    have hd : (∃ e, (some d : Option ℕ) = some e ∧ 1 < e ∧ e < N ∧ e ∣ N) ↔
        (1 < d ∧ d < N ∧ d ∣ N) := by
      constructor
      · rintro ⟨e, he, h⟩
        cases Option.some.inj he
        exact h
      · exact fun h => ⟨d, rfl, h⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [properMark, decide_eq_true_iff] using hd.symm

def charge {N : ℕ} (z : Result N Unit) : Calls :=
  let found := properMark N z.attempt.globalDivisor
  ⟨1, CommonField.flag (found || z.attempt.invoked),
      CommonField.flag (found || z.attempt.verified)⟩

theorem charge_eq {N : ℕ} (z : Result N Unit) :
    charge z = AuxiliaryExecutedCounters.charge z := by
  unfold charge AuxiliaryExecutedCounters.charge
  rw [proper_mark]
  by_cases h : ∃ d, z.attempt.globalDivisor = some d ∧ 1 < d ∧ d < N ∧ d ∣ N
  · simp [h]
  · simp [h]

def zeroCalls : Calls := ⟨0, 0, 0⟩

def drive {N : ℕ} (once : Input (Result N Unit)) :
    ℕ → ℕ → ℕ → Input (Calls × Outcome N Word)
  | 0, _, _ => ret (zeroCalls, .failed)
  | _+1, 0, _ => ret (zeroCalls, .failed)
  | _+1, _+1, 0 => ret (zeroCalls, .failed)
  | raw+1, alg+1, cand+1 => thenRead once fun z =>
      let c := charge z
      if z.outcome.failedFlag then
        transform (drive once raw (alg+1-c.algebraic) (cand+1-c.candidates))
          (fun v => (c.add v.1, v.2))
      else ret (c, z.outcome)

theorem drive_eq {N : ℕ} (once : Reader (Result N Unit))
    (raw alg cand : ℕ) :
    drive once.read raw alg cand = (ReachedFloorCounterDraft.drive once raw alg cand).read := by
  induction raw generalizing alg cand with
  | zero => rfl
  | succ raw ih =>
    cases alg with
    | zero => rfl
    | succ alg =>
      cases cand with
      | zero => rfl
      | succ cand =>
        rw [drive, ReachedFloorCounterDraft.drive, SmallFactorStreamedTrials.read_bind]
        apply congrArg (thenRead once.read)
        funext z
        rw [charge_eq]
        by_cases failed : z.outcome.failedFlag = true
        · simp only [if_pos failed, SmallFactorStreamedTrials.read_bind, ←ih]
          rfl
        · simp only [if_neg failed]
          rfl

end BitPrivateFrameInput
