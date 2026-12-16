module

public import ReachedFloorTrialDraft
public import SmallFactorStreamedTrials
public import LiteralPublicFlags
public import Batteries.Tactic.OpenPrivate
import all FifthRecursiveSourceTransaction

@[expose] public section

/-! The source point opens each report and child only after its checks.
Rejected points preserve the counter flags and the exact unused suffix. -/
namespace BitPrivatePointInput

open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthPrintedGateWiring (Report accepts rawChecks globalFactor globalFactorSound reject)
open FifthRecursiveSourceTransaction (Result point)
open FifthRecursiveSourceExecution (sourceCommit)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input ret thenRead transform)
open private factorAt_eq from FifthRecursiveSourceTransaction
set_option maxHeartbeats 900000

def rawTest (v : ℕ × ℕ) : Bool :=
  NativeLiteralPrimeTest.test v.2 && decide (v.1.Coprime v.2)

theorem raw_test (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (v : ℕ × ℕ) :
    rawTest v = true ↔ rawChecks v := by
  simp only [rawTest, Bool.and_eq_true, NativeLiteralPrimeTest.correct rh grh,
    decide_eq_true_iff, rawChecks]

def value : SmallPart.Factors → ℕ
  | [] => 1
  | (p,e) :: tail => LiteralPublicFlags.binaryPow p e * value tail

theorem value_eq (L : SmallPart.Factors) : value L = SmallPart.value L := by
  induction L with
  | nil => rfl
  | cons pe L ih =>
    rcases pe with ⟨p,e⟩
    simp only [value, SmallPart.value, LiteralPublicFlags.binary_pow, ih]

def labels (y : ℕ) (L : SmallPart.Factors) : Bool :=
  L.all fun pe => NativeLiteralPrimeTest.test pe.1 && decide (pe.1 ≤ y ∧ 0 < pe.2)

theorem labels_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (y : ℕ) (L : SmallPart.Factors) :
    labels y L = true ↔ ∀ pe ∈ L, pe.1.Prime ∧ pe.1 ≤ y ∧ 0 < pe.2 := by
  simp only [labels, List.all_eq_true, Bool.and_eq_true,
    NativeLiteralPrimeTest.correct rh grh, decide_eq_true_iff]

def acceptTest (y n : ℕ) (L : SmallPart.Factors) : Bool :=
  decide (0 < n) && (labels y L && decide (value L = n))

theorem accept_test (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (y n : ℕ) (L : SmallPart.Factors) :
    acceptTest y n L = true ↔ accepts y n L := by
  simp only [acceptTest, Bool.and_eq_true, decide_eq_true_iff,
    labels_eq rh grh, value_eq, accepts]

def reportedFactor (N : ℕ) (a : Report) : Option { d : ℕ // 1 < d ∧ d < N ∧ d ∣ N } :=
  match a.gcdInput with
  | none => none
  | some x =>
    let d := Nat.gcd N x
    if h : 1 < d ∧ d < N then some ⟨d, h.1, h.2, Nat.gcd_dvd_left N x⟩ else none

theorem reported_factor (N : ℕ) (a : Report) :
    (reportedFactor N a).map Subtype.val = globalFactor N a := by
  cases ha : a.gcdInput with
  | none => simp only [reportedFactor, globalFactor, ha, Option.bind, Option.map]
  | some x =>
    by_cases info : 1 < N.gcd x ∧ N.gcd x < N
    · simp only [reportedFactor, globalFactor, ha, Option.bind, dif_pos info, if_pos info, Option.map]
    · simp only [reportedFactor, globalFactor, ha, Option.bind, dif_neg info, if_neg info, Option.map]

def afterAlg (N p Y b : ℕ) (v : ℕ × ℕ) (rat alg : Report)
    (children : Report → Input (Outcome N (List Word))) : Input (Result N Unit) :=
  match reportedFactor N alg with
  | some d => ret ⟨⟨some d.val, true, false, false⟩, (), .factor d.val d.property⟩
  | none =>
    if acceptTest Y b alg.factors then
      transform (children alg) fun child =>
        let out := sourceCommit N p v rat alg child
        ⟨⟨none, true, true, !out.failedFlag⟩, (), out⟩
    else ret ⟨⟨none, true, false, false⟩, (), .failed⟩

def afterRat (N p y Y a b : ℕ) (v : ℕ × ℕ) (rat : Report)
    (algebraic : Input Report) (children : Report → Input (Outcome N (List Word))) :
    Input (Result N Unit) :=
  match reportedFactor N rat with
  | some d => ret ⟨⟨some d.val, false, false, false⟩, (), .factor d.val d.property⟩
  | none =>
    if acceptTest y a rat.factors then
      thenRead algebraic fun alg => afterAlg N p Y b v rat alg children
    else ret ⟨reject, (), .failed⟩

def run (N p y Y a b : ℕ) (v : ℕ × ℕ) (rational algebraic : Input Report)
    (children : Report → Input (Outcome N (List Word))) : Input (Result N Unit) :=
  if rawTest v then thenRead rational fun rat => afterRat N p y Y a b v rat algebraic children
  else ret ⟨reject, (), .failed⟩

private theorem after_alg (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N p y Y a b : ℕ) (v : ℕ × ℕ) (rat alg : Report)
    (children : Report → Reader (Outcome N (List Word)))
    (raw : rawChecks v) (rf : globalFactor N rat = none) (rp : accepts y a rat.factors) :
    afterAlg N p Y b v rat alg (fun r => (children r).read) =
      (ReachedFloorTrialDraft.afterAlg N p y Y a b v rat alg children).read := by
  have rmiss : ¬ globalFactor N rat ≠ none := not_not_intro rf
  cases checked : reportedFactor N alg with
  | none =>
    have af : globalFactor N alg = none := by rw [←reported_factor N alg, checked]; rfl
    have amiss : ¬ globalFactor N alg ≠ none := not_not_intro af
    by_cases ap : accepts Y b alg.factors
    · have ok := (accept_test rh grh Y b alg.factors).mpr ap
      simp only [afterAlg, checked, if_pos ok, ReachedFloorTrialDraft.afterAlg, if_neg amiss,
        if_pos ap, SmallFactorStreamedTrials.read_bind, transform]
      apply congrArg (thenRead (children alg).read)
      funext child
      simp only [ReachedFloorTrialDraft.fixed, point, if_pos raw, dif_neg rmiss, if_pos rp,
        dif_neg amiss, if_pos ap, ret, Reader.read]; rfl
    · have no := fun yes => ap ((accept_test rh grh Y b alg.factors).mp yes)
      simp only [afterAlg, checked, if_neg no, ReachedFloorTrialDraft.afterAlg, if_neg amiss,
        if_neg ap, ReachedFloorTrialDraft.fixed, point, if_pos raw, dif_neg rmiss, if_pos rp,
        dif_neg amiss, ret, Reader.read]; rfl
  | some d =>
    have af : globalFactor N alg = some d.val := by rw [←reported_factor N alg, checked]; rfl
    have hit : globalFactor N alg ≠ none := by simp [af]
    simp only [afterAlg, checked, ReachedFloorTrialDraft.afterAlg, if_pos hit,
      ReachedFloorTrialDraft.fixed, point, if_pos raw, dif_neg rmiss, if_pos rp, dif_pos hit,
      factorAt_eq N alg hit d.val af, ret, Reader.read]
    rw [af]; rfl

private theorem after_rat (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N p y Y a b : ℕ) (v : ℕ × ℕ) (rat : Report) (algebraic : Reader Report)
    (children : Report → Reader (Outcome N (List Word))) (raw : rawChecks v) :
    afterRat N p y Y a b v rat algebraic.read (fun r => (children r).read) =
      (ReachedFloorTrialDraft.afterRat N p y Y a b v rat algebraic children).read := by
  cases checked : reportedFactor N rat with
  | none =>
    have rf : globalFactor N rat = none := by rw [←reported_factor N rat, checked]; rfl
    have miss : ¬ globalFactor N rat ≠ none := not_not_intro rf
    by_cases rp : accepts y a rat.factors
    · have ok := (accept_test rh grh y a rat.factors).mpr rp
      simp only [afterRat, checked, if_pos ok, ReachedFloorTrialDraft.afterRat, if_neg miss,
        if_pos rp, SmallFactorStreamedTrials.read_bind]
      apply congrArg (thenRead algebraic.read)
      funext alg
      exact after_alg rh grh N p y Y a b v rat alg children raw rf rp
    · have no := fun yes => rp ((accept_test rh grh y a rat.factors).mp yes)
      simp only [afterRat, checked, if_neg no, ReachedFloorTrialDraft.afterRat, if_neg miss,
        if_neg rp, ReachedFloorTrialDraft.fixed, point, if_pos raw, dif_neg miss, ret, Reader.read]; rfl
  | some d =>
    have rf : globalFactor N rat = some d.val := by rw [←reported_factor N rat, checked]; rfl
    have hit : globalFactor N rat ≠ none := by simp [rf]
    simp only [afterRat, checked, ReachedFloorTrialDraft.afterRat, if_pos hit,
      ReachedFloorTrialDraft.fixed, point, if_pos raw, dif_pos hit,
      factorAt_eq N rat hit d.val rf, ret, Reader.read]
    rw [rf]; rfl

theorem run_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N p y Y a b : ℕ) (v : ℕ × ℕ) (rational algebraic : Reader Report)
    (children : Report → Reader (Outcome N (List Word))) :
    run N p y Y a b v rational.read algebraic.read (fun r => (children r).read) =
      (ReachedFloorTrialDraft.pointReader N p y Y a b v rational algebraic children).read := by
  by_cases raw : rawChecks v
  · have ok := (raw_test rh grh v).mpr raw
    simp only [run, if_pos ok, ReachedFloorTrialDraft.pointReader, if_pos raw,
      SmallFactorStreamedTrials.read_bind]
    apply congrArg (thenRead rational.read)
    funext rat
    exact after_rat rh grh N p y Y a b v rat algebraic children raw
  · have no := fun yes => raw ((raw_test rh grh v).mp yes)
    simp only [run, if_neg no, ReachedFloorTrialDraft.pointReader, if_neg raw,
      ReachedFloorTrialDraft.fixed, point, ret, Reader.read]; rfl

end BitPrivatePointInput

set_option linter.hashCommand false in
#print axioms BitPrivatePointInput.run_eq
