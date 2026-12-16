module

public import Batteries.Tactic.OpenPrivate
public import BitAuxiliaryTrialCursor
public import ReachedAuxiliarySource

@[expose] public section

/-! Astra 6.2. Interpret the three auxiliary counters and decreasing
schedule directly on the unread bit suffix. -/
noncomputable section
namespace BitAuxiliarySourceCursor

open FairStoppedSuffix FairStoppedSuffix.Reader SmallFactorStreamedTrials
open FifthRecursiveSourceTransaction (Result)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedCounters (Calls charge)
open AuxiliaryExecutedFrame (Mode restore)
open FifthIncoming (fieldPrimes offsets)
open FifthPrintedStoppedSource (rawFromInverse)
open LateAuxiliarySchedule (Row first baseCut parentAt childAt fieldHeight)
open LateAuxiliaryExecutedSchedule (rest)
open LateAuxiliaryExecutedTree (Key pointMode childData)
open LateAuxiliaryRawQuota (inverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open ReachedFloorCounterDraft (zeroCalls)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open ReachedAuxiliarySource (withChild)

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000

def properFlag (N : ℕ) : Option ℕ→Bool
  | none => false
  | some d => decide (1<d ∧ d<N ∧ d∣N)

def numericCharge {N : ℕ} {H : Type*} (r : Result N H) : Calls :=
  let factor := properFlag N r.attempt.globalDivisor
  ⟨1,CommonField.flag (factor || r.attempt.invoked),CommonField.flag (factor || r.attempt.verified)⟩

private theorem properFlag_true (N : ℕ) (d : Option ℕ) :
    properFlag N d=true ↔ ∃p : ℕ,d=some p ∧ 1<p ∧ p<N ∧ p∣N := by
  cases d with
  | none => simp [properFlag]
  | some d => simp [properFlag]

theorem numericCharge_value {N : ℕ} {H : Type*} (r : Result N H) : numericCharge r=charge r := by
  classical
  have same : properFlag N r.attempt.globalDivisor =
      decide (∃d,r.attempt.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact properFlag_true _ _
  simp only [numericCharge,charge,same]

def drive {N : ℕ} (once : Input (Result N Unit)) :
    ℕ → ℕ → ℕ → Input (Calls × Outcome N Word)
  | 0,_,_ => ret (zeroCalls,.failed)
  | _+1,0,_ => ret (zeroCalls,.failed)
  | _+1,_+1,0 => ret (zeroCalls,.failed)
  | raw+1,alg+1,cand+1 => thenRead once fun z =>
    let c := numericCharge z
    if z.outcome.failedFlag then
      transform (drive once raw (alg+1-c.algebraic) (cand+1-c.candidates)) fun r =>
        (c.add r.1,r.2)
    else ret (c,z.outcome)

theorem drive_value {N : ℕ} (ref : Reader (Result N Unit)) (once : Input (Result N Unit))
    (same : ref.read=once) (raw alg cand : ℕ) :
    (ReachedFloorCounterDraft.drive ref raw alg cand).read=drive once raw alg cand := by
  induction raw generalizing alg cand with
  | zero => rfl
  | succ raw ih =>
    cases alg with
    | zero => rfl
    | succ alg =>
      cases cand with
      | zero => rfl
      | succ cand =>
        simp only [ReachedFloorCounterDraft.drive,drive,read_bind,same,numericCharge_value]
        apply congrArg (thenRead once)
        funext z
        by_cases hit : z.outcome.failedFlag=true
        · simp only [if_pos hit,read_bind,ih,transform]
          rfl
        · simp only [if_neg hit]
          rfl

def frame (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Input (Outcome N Word)) : Input (Calls×Outcome N Word) :=
  transform (drive (BitAuxiliaryTrialCursor.trial rh grh j N R m Q r F bad child)
      (rawFromInverse (inverse j N) N) (algebraicCap N (inverse j N)) (candidateCap N))
    (fun z => (z.1,restore m z.2))

theorem frame_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (ref : ∀q : ℕ,ZMod q→Reader (Outcome N Word)) (child : ∀q : ℕ,ZMod q→Input (Outcome N Word))
    (same : ∀q s,(ref q s).read=child q s) (qp : 0<m.prime)
    (hq : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N)) :
    (ReachedAuxiliaryFrame.frame rh grh j N R m Q r F bad ref).read =
      frame rh grh j N R m Q r F bad child := by
  simp only [ReachedAuxiliaryFrame.frame,read_bind,frame,transform,
    drive_value _ _ (BitAuxiliaryTrialCursor.trial_value rh grh j N R m Q r F bad ref child same qp hq hr)]
  rfl

private theorem withChild_value {A : Type*} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N q : ℕ) (s : ZMod q) (missing : Reader A)
    (ref : Key j N→Reader A) (use : Key j N→Input A) (same : ∀key,(ref key).read=use key) :
    (withChild rh grh j N q s missing ref).read =
      withChild rh grh j N q s missing.read use := by
  unfold withChild
  split
  · apply same
  · rfl

def internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    List Row → Key j N → Input (Outcome N Word)
  | [],_ => ret .failed
  | R::rs,key =>
    if key.1.val≤parentAt j R N then
      if key.1.val≤childAt j R N then internal rh grh j N Q r F bad rs key
      else
        let child := fun (q : ℕ) (s : ZMod q) =>
          withChild rh grh j N q s (ret .failed) (internal rh grh j N Q r F bad rs)
        transform (frame rh grh j N R (pointMode key) Q r F bad child) Prod.snd
    else ret .failed

theorem internal_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (hq : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N))
    (rows : List Row) (key : Key j N) :
    (ReachedAuxiliarySource.internal rh grh j N Q r F bad rows key).read =
      internal rh grh j N Q r F bad rows key := by
  induction rows generalizing key with
  | nil => rfl
  | cons R rs ih =>
    by_cases bound : key.1.val≤parentAt j R N
    · by_cases carry : key.1.val≤childAt j R N
      · simpa only [ReachedAuxiliarySource.internal,internal,if_pos bound,if_pos carry] using ih key
      · simp only [ReachedAuxiliarySource.internal,internal,if_pos bound,if_neg carry,read_bind,transform]
        have next (q : ℕ) (s : ZMod q) : (withChild rh grh j N q s (Reader.done (.failed : Outcome N Word))
            (ReachedAuxiliarySource.internal rh grh j N Q r F bad rs)).read =
            withChild rh grh j N q s (ret .failed) (internal rh grh j N Q r F bad rs) :=
          withChild_value rh grh j N q s _ _ _ ih
        have qp : 0<(pointMode key).prime := (childData key.1).1.pos
        rw [frame_value _ _ _ _ _ _ _ _ _ _ _ _ next qp hq hr]
        rfl
    · simp only [ReachedAuxiliarySource.internal,internal,if_neg bound]
      rfl

def down (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (rows : List Row) (q : ℕ) (s : ZMod q) : Input (Outcome N Word) :=
  withChild rh grh j N q s (ret .failed) (internal rh grh j N Q r F bad rows)

theorem down_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (hq : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N))
    (rows : List Row) (q : ℕ) (s : ZMod q) :
    (ReachedAuxiliarySource.down rh grh j N Q r F bad rows q s).read =
      down rh grh j N Q r F bad rows q s :=
  withChild_value rh grh j N q s _ _ _ (internal_value rh grh j N Q r F bad hq hr rows)

def source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) : Input (Outcome N Word) :=
  if inPrimeInterval (baseCut j N) (parentAt j (first j) N) p=true then
    transform (frame rh grh j N (first j) (.source p) Q r F bad
      (down rh grh j N Q r F bad (rest j))) Prod.snd
  else ret .failed

theorem source_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (hq : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N)) :
    (ReachedAuxiliarySource.source rh grh j N Q r p F bad).read =
      source rh grh j N Q r p F bad := by
  by_cases hit : inPrimeInterval (baseCut j N) (parentAt j (first j) N) p=true
  · have qp : 0<p := ((interval_iff rh grh _ _ _).mp hit).1.pos
    simp only [ReachedAuxiliarySource.source,source,if_pos hit,read_bind,transform,
      frame_value rh grh j N (first j) (Mode.source p) Q r F bad _ _
        (down_value rh grh j N Q r F bad hq hr (rest j)) qp hq hr]
    rfl
  · simp only [ReachedAuxiliarySource.source,source,if_neg hit]
    rfl

end BitAuxiliarySourceCursor

set_option linter.hashCommand false in
#print axioms BitAuxiliarySourceCursor.source_value
