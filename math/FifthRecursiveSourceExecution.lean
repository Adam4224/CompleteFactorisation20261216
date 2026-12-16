module

public import FifthRecursiveSourceChildren

@[expose] public section

/-! Astra 6.2. The fifth source keeps its verified rational and algebraic
factor lists, then appends the completed words from that same field. -/
noncomputable section
namespace FifthRecursiveSourceExecution
open Finset FifthWindowCase FifthOwnRationalPopulation MainRoutedSchedule
open FifthPrintedStoppedSource FifthRecursiveSourceChildren MainInternalChildLoop
open FifthPrintedGateWiring (Report TreeResult rationalArgument algebraicArgument)
open MainInternalRequestLoop (Word)
open MainParentChildIncidences (tapeForm)
open MainInternalRecursiveExecution (Recognizers)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
universe u

abbrev SourceTape (N Q r : ℕ) (GR GA : Type u) := Tape (ChildTape N Q r GR GA) (childY N)
abbrev SourceBlock (N p Q r : ℕ) (GR GA : Type u) :=
  Block (MainRoutedRaw.domain N 4 p Q r) (GR×(GA×SourceTape N Q r GR GA))

structure SourceRecognizers (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (H GR GA : Type u) where
  rational : H→(v : Point)→GR→TreeResult (rationalArgument p Q r v)
  algebraic : H→(v : Point)→GR→GA→TreeResult (algebraicArgument n Q r f xs v)
  enter : H→Point→GR→GA→H
  resume : H→SourceBlock N p Q r GR GA→H

/-- The source's first atom records the tag, while its norm list is
unchanged. Only internal continuations restore their incoming prime. -/
def sourceCommit (N p : ℕ) (v : Point) (rat alg : Report) : Outcome N (List Word)→Outcome N Word
  | .failed => .failed
  | .factor d proper => .factor d proper
  | .row words => .row (⟨p,v,rat.factors,alg.factors⟩::words.flatten)

@[simp] theorem sourceCommitFlag (N p : ℕ) (v : Point) (rat alg : Report) (out : Outcome N (List Word)) :
    (sourceCommit N p v rat alg out).failedFlag=out.failedFlag := by cases out <;> rfl

def rationalReport {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (state : H) (v : Point) (g : GR) : Report :=
  (S.rational state v g).report (rationalCutoff N)

def algebraicReport {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (state : H) (v : Point) (g : GR) (a : GA) : Report :=
  (S.algebraic state v g a).report (childCeiling N 4)

def complete {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (v : Point) (bits : GR×(GA×SourceTape N Q r GR GA)) : H×Outcome N Word :=
  let rat := rationalReport S state v bits.1
  let alg := algebraicReport S state v bits.1 bits.2.1
  let children := descendants R fieldBad v alg.factors (S.enter state v bits.1 bits.2.1) bits.2.2
  (children.1,sourceCommit N p v rat alg children.2)

def call {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) :
    H→SourceBlock N p Q r GR GA→Attempt :=
  MainRoutedGate.rankCall (MainRoutedRaw.domain N 4 p Q r) N (rationalCutoff N) (childCeiling N 4)
    (rationalArgument p Q r) (algebraicArgument n Q r f xs) (rationalReport S)
    (fun state v g a=>algebraicReport S state v g a.1)
    (fun state v g a=>!(complete S R fieldBad state v (g,a)).2.failedFlag)

def runTrial {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) :
    H→SourceBlock N p Q r GR GA→H×Outcome N Word :=
  MainInternalRequestLoop.execute (MainRoutedRaw.domain N 4 p Q r) (call S R fieldBad)
    S.resume (complete S R fieldBad)

theorem runTrialFlag {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (u : SourceBlock N p Q r GR GA) :
    (runTrial S R fieldBad state u).2.failedFlag=
      !(observe N (MainRoutedRaw.domain N 4 p Q r) ∅ (call S R fieldBad) state u).win := by
  unfold runTrial call
  exact MainInternalRequestLoop.executeFlag _ _ _ _ _ _ _ _ _ state u

def run {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (reserve : ℚ)
    (bits : List (SourceBlock N p Q r GR GA)) (initial : H) : H×Outcome N Word :=
  MainInternalRequestLoop.search (observe N (MainRoutedRaw.domain N 4 p Q r) ∅ (call S R fieldBad))
    (runTrial S R fieldBad) bits (4096*algebraicInverse reserve N*FifthPrintedRawQuota.repeats N)
    (128*FifthPrintedRawQuota.repeats N) initial

theorem runFlag {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (reserve : ℚ)
    (bits : List (SourceBlock N p Q r GR GA)) (initial : H) :
    (run S R fieldBad reserve bits initial).2.failedFlag=
      aborts (observe N (MainRoutedRaw.domain N 4 p Q r) ∅ (call S R fieldBad))
        (fun k b=>(runTrial S R fieldBad k b).1) bits
        (4096*algebraicInverse reserve N*FifthPrintedRawQuota.repeats N)
        (128*FifthPrintedRawQuota.repeats N) initial := by
  unfold run
  exact MainInternalRequestLoop.searchFlag _ _ (runTrialFlag S R fieldBad) _ _ _ _

end FifthRecursiveSourceExecution
#print axioms FifthRecursiveSourceExecution.runTrialFlag
#print axioms FifthRecursiveSourceExecution.runFlag
