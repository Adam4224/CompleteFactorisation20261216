module

public import LateInternalFloorMachine
public import LateInternalReachedWork

@[expose] public section

/-! Astra 6.2. Descendant charges belong to the actual attempted path,
including paths whose candidate is later discarded. The loop never
charges unreachable suffix children or unreachable frame blocks. -/
noncomputable section
namespace LateInternalFloorWork

open FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry
open FifthPrintedStoppedSource (Point Block)
open LateInternalReachedWork (children childrenBound)
open MainInternalChildLoop (Outcome ordered Tape)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open AuxiliaryExecutedCounters (Calls charge counted)
open LateInternalRanked (domain LocalBlock)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open scoped Classical
set_option maxHeartbeats 8500000
set_option maxRecDepth 25000
universe u

def trialWork {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (go : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word) (work : Unit→(q : ℕ)→ZMod q→C→ℕ)
    (h : Unit) (b : LocalBlock k N e Q r p s GR GA C) : ℕ :=
  if (LateInternalFloorTrial.trial k e p s R bad go h b).attempt.verified then
    (PhysicalStripRank.decode p (M N) (width k N e) Q r s.val b.1.val).elim 0 fun v=>
      let alg := (R.algebraic e p h v b.2.1 b.2.2.1).report (2^cut k N e)
      let start := R.enter e p h v b.2.1 b.2.2.1
      children (fun z q c=>go z q (FifthSourceIncidence.pointSlope q v) c)
        (fun z q c=>work z q (FifthSourceIncidence.pointSlope q v) c)
        (childrenRoom N) (ordered (2^lower k N) bad alg.factors) b.2.2.2 start
  else 0

theorem trialBound {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (go : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word) (work : Unit→(q : ℕ)→ZMod q→C→ℕ)
    (bound : ℕ) (limited : ∀h q s c,work h q s c≤bound)
    (h : Unit) (b : LocalBlock k N e Q r p s GR GA C) :
    trialWork k e p s R bad go work h b≤childrenRoom N*bound*
      (charge (LateInternalFloorTrial.trial k e p s R bad go h b)).candidates := by
  let out := LateInternalFloorTrial.trial k e p s R bad go h b
  by_cases yes : out.attempt.verified=true
  · have one : (charge out).candidates=1 := by
      simp only [charge,yes,Bool.or_true]
      rfl
    change trialWork k e p s R bad go work h b≤childrenRoom N*bound*(charge out).candidates
    rw [one,Nat.mul_one]
    unfold trialWork
    rw [show LateInternalFloorTrial.trial k e p s R bad go h b=out from rfl,if_pos yes]
    cases PhysicalStripRank.decode p (M N) (width k N e) Q r s.val b.1.val with
    | none => exact Nat.zero_le _
    | some v =>
      apply childrenBound
      intro z q c
      exact limited z q _ c
  · unfold trialWork
    rw [show LateInternalFloorTrial.trial k e p s R bad go h b=out from rfl,if_neg yes]
    exact Nat.zero_le _

def frameWork {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (g : Calls→ℕ) (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (go : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word) (work : Unit→(q : ℕ)→ZMod q→C→ℕ)
    (bits : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : Unit) : ℕ :=
  g (LateInternalFloorTrial.frame k e p s R bad go bits h).1 +
    AuxiliaryExecutionWork.sumReached (LateInternalFloorTrial.trial k e p s R bad go)
      (trialWork k e p s R bad go work) (MainInternalFreshTape.toList (rawCount k N e) bits)
      (algCount k N e) (candCount N) h

def branches (N : ℕ) := childrenRoom N*candCount N

theorem frameBound {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (g : Calls→ℕ) (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (go : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word) (work : Unit→(q : ℕ)→ZMod q→C→ℕ)
    (own bound : ℕ) (localPrice : ∀u : Calls,u.raw≤rawCount k N e→u.algebraic≤algCount k N e→u.candidates≤candCount N → g u≤own)
    (limited : ∀h q s c,work h q s c≤bound)
    (bits : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : Unit) :
    frameWork g k e p s R bad go work bits h≤own+branches N*bound := by
  have cap := AuxiliaryExecutedCounters.within (LateInternalFloorTrial.trial k e p s R bad go)
    (MainInternalFreshTape.toList (rawCount k N e) bits) (algCount k N e) (candCount N) h
  rw [MainInternalFreshTape.toListLength] at cap
  obtain ⟨raw,alg,cand⟩ := cap
  have part := localPrice _ raw alg cand
  have via := AuxiliaryExecutionWork.sumReachedBound (LateInternalFloorTrial.trial k e p s R bad go)
    (trialWork k e p s R bad go work) (childrenRoom N*bound)
    (trialBound k e p s R bad go work bound limited) (MainInternalFreshTape.toList (rawCount k N e) bits)
    (algCount k N e) (candCount N) h
  have chargeBound : (childrenRoom N*bound)*(LateInternalFloorTrial.frame k e p s R bad go bits h).1.candidates≤
      branches N*bound := calc
    _ ≤ (childrenRoom N*bound)*candCount N := Nat.mul_le_mul_left _ cand
    _ = _ := by unfold branches;ac_rfl
  exact Nat.add_le_add part (via.trans chargeBound)

end LateInternalFloorWork
set_option linter.hashCommand false in
#print axioms LateInternalFloorWork.frameBound
