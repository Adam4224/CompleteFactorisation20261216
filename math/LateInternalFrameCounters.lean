module

public import LateInternalActualTrial
import all LateInternalTrialBridge

@[expose] public section

/-! Astra 6.2. Exact stopped frame counters for the cached transaction.
The final attempted block is included, whether it fails, returns a
relation, or finds a proper divisor. -/
noncomputable section
namespace LateInternalFrameCounters

open FifthWindowCase FifthIncoming FifthPrintedStoppedSource
open FifthIncomingNormalization (y)
open LateInternalGeometry LateInternalRanked
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRecursiveExecution (Recognizers)
open MainInternalRequestLoop (Word execute)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report)
open AuxiliaryExecutedCounters (Calls charge counted)
open private countedEq from LateInternalTrialBridge
open scoped Classical
set_option maxHeartbeats 7300000
set_option maxRecDepth 19000
universe u

private theorem charging {N : ℕ} {H G : Type u} (D : Finset Point)
    (trial : H→Block D G→Result N H) (gate : H→Block D G→Attempt)
    (attempt : ∀h u,(trial h u).attempt=gate h u) (h : H) (u : Block D G) :
    (charge (trial h u)).algebraic=CommonField.flag (observe N D ∅ gate h u).invocationMark ∧
    (charge (trial h u)).candidates=CommonField.flag (observe N D ∅ gate h u).candidateMark := by
  simp only [charge,observe,Trial.invocationMark,Trial.candidateMark,attempt,and_self]

private theorem meteredEq {N : ℕ} {H G : Type u} (D : Finset Point)
    (trial : H→Block D G→Result N H) (gate : H→Block D G→Attempt)
    (after : H→Block D G→H) (finish : H→Point→G→H×Outcome N Word)
    (view : ∀ h u,(trial h u).attempt=gate h u ∧
      ((trial h u).next,(trial h u).outcome)=execute D gate after finish h u) :
    ∀(us : List (Block D G)) (a c : ℕ) (h : H),(counted trial us a c h).2 =
      MainInternalRequestLoop.search (observe N D ∅ gate) (execute D gate after finish) us a c h := by
  intro us
  induction us with
  | nil => intro a c h; rfl
  | cons u us ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        have eq := (view h u).2
        have tags := charging D trial gate (fun z b=>(view z b).1) h u
        simp only [counted,MainInternalRequestLoop.search,←eq,tags.1,tags.2]
        split
        · exact ih _ _ _
        · rfl

def metered {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (coins : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : H) :
    Calls×(H×Outcome N Word) :=
  counted (LateInternalActualTrial.trial k e p s R fieldBad child)
    (MainInternalFreshTape.toList (rawCount k N e) coins) (algCount k N e) (candCount N) h

theorem exact {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (coins : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : H) :
    let spent := metered k e p s R fieldBad child coins h
    spent.2=LateInternalRanked.run k e p s R fieldBad child coins h ∧
    spent.1.raw≤rawCount k N e ∧ spent.1.algebraic≤algCount k N e ∧ spent.1.candidates≤candCount N := by
  intro spent
  refine ⟨?_,?_⟩
  · unfold LateInternalRanked.run LateInternalTrialBridge.run
    rw [countedEq]
    exact meteredEq _ _ _ _ _ (LateInternalActualTrial.trialView k e p s R fieldBad child) _ _ _ _
  · have caps := AuxiliaryExecutedCounters.within (LateInternalActualTrial.trial k e p s R fieldBad child)
      (MainInternalFreshTape.toList (rawCount k N e) coins) (algCount k N e) (candCount N) h
    rw [MainInternalFreshTape.toListLength] at caps
    exact caps

end LateInternalFrameCounters
set_option linter.hashCommand false in
#print axioms LateInternalFrameCounters.exact
