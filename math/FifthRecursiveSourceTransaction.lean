module

public import FifthRecursiveSourceExecution

@[expose] public section

/-! Astra 6.2. One transaction keeps the checked reports, counter flags
and row result from the same consumed source block. -/
noncomputable section
namespace FifthRecursiveSourceTransaction
open Finset FifthWindowCase FifthOwnRationalPopulation MainRoutedSchedule FifthPrintedStoppedSource MainInternalChildLoop
open FifthOwnRawSearch (ranks)
open FifthRecursiveSourceChildren FifthRecursiveSourceExecution
open FifthPrintedGateWiring (Report globalFactor globalFactorSound accepts rawChecks reject rationalArgument algebraicArgument)
open MainInternalRequestLoop (Word)
open MainParentChildIncidences (tapeForm)
open MainInternalRecursiveExecution (Recognizers)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
universe u

structure Result (N : ℕ) (H : Type u) where
  attempt : Attempt
  next : H
  outcome : Outcome N Word

def factorAt {N : ℕ} (report : Report) (h : globalFactor N report≠none) : Outcome N Word :=
  match e : globalFactor N report with
  | none => (h e).elim
  | some d => .factor d (globalFactorSound e)

private theorem factorAt_eq (N : ℕ) (report : Report) (has : globalFactor N report≠none) (d : ℕ)
    (proper : globalFactor N report=some d) : factorAt report has=.factor d (globalFactorSound proper) := by
  unfold factorAt
  split
  · rename_i impossible
    rw [proper] at impossible
    contradiction
  · rename_i d' hd
    have eq := Option.some.inj (hd.symm.trans proper)
    subst d'
    rfl

def point {H : Type u} (N p y Y a b : ℕ) (v : Point)
    (rejectState : Unit→H) (rational algebraic : Unit→Report)
    (continueWith : Report→H×Outcome N (List Word)) : Result N H :=
  if rawChecks v then
    let rat := rational ()
    if has : globalFactor N rat≠none then
      ⟨⟨globalFactor N rat,false,false,false⟩,rejectState (),factorAt rat has⟩
    else if accepts y a rat.factors then
      let alg := algebraic ()
      if has : globalFactor N alg≠none then
        ⟨⟨globalFactor N alg,true,false,false⟩,rejectState (),factorAt alg has⟩
      else if accepts Y b alg.factors then
        let children := continueWith alg
        let out := sourceCommit N p v rat alg children.2
        ⟨⟨none,true,true,!out.failedFlag⟩,children.1,out⟩
      else ⟨⟨none,true,false,false⟩,rejectState (),.failed⟩
    else ⟨reject,rejectState (),.failed⟩
  else ⟨reject,rejectState (),.failed⟩

private def gateView (N y Y a b : ℕ) (v : Point)
    (rat : Report) (alg : Unit→Report) (finish : Unit→Bool) : Attempt :=
  if rawChecks v then
    if globalFactor N rat≠none then ⟨globalFactor N rat,false,false,false⟩
    else if accepts y a rat.factors then
      let B := alg ()
      if globalFactor N B≠none then ⟨globalFactor N B,true,false,false⟩
      else if accepts Y b B.factors then ⟨none,true,true,finish ()⟩
      else ⟨none,true,false,false⟩
    else reject
  else reject

private theorem pointView {H : Type u} (N p y Y a b : ℕ) (v : Point)
    (rejectState : Unit→H) (rat alg : Unit→Report) (cont : Report→H×Outcome N (List Word)) :
    (point N p y Y a b v rejectState rat alg cont).attempt=
      gateView N y Y a b v (rat ()) alg (fun _=>!(sourceCommit N p v (rat ()) (alg ()) (cont (alg ())).2).failedFlag) := by
  by_cases raw : rawChecks v
  · by_cases rf : globalFactor N (rat ())≠none
    · simp only [point,gateView,if_pos raw,dif_pos rf,if_pos rf]
    · by_cases rp : accepts y a (rat ()).factors
      · by_cases af : globalFactor N (alg ())≠none
        · simp only [point,gateView,if_pos raw,dif_neg rf,if_neg rf,if_pos rp,dif_pos af,if_pos af]
        · by_cases ap : accepts Y b (alg ()).factors
          all_goals simp only [point,gateView,if_pos raw,dif_neg rf,if_neg rf,if_pos rp,dif_neg af,if_neg af,
            ap,if_true,if_false]
      · simp only [point,gateView,if_pos raw,dif_neg rf,if_neg rf,if_neg rp]
  · simp only [point,gateView,if_neg raw]

def trial {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) : Result N H :=
  let rejectState := fun _ : Unit => S.resume state bits
  (ranks (MainRoutedRaw.domain N 4 p Q r) bits.1).elim ⟨reject,rejectState (),.failed⟩ (fun v=>
    point N p (rationalCutoff N) (childCeiling N 4) (rationalArgument p Q r v)
      (algebraicArgument n Q r f xs v) v rejectState
      (fun _=>rationalReport S state v bits.2.1) (fun _=>algebraicReport S state v bits.2.1 bits.2.2.1)
      (fun alg=>descendants R fieldBad v alg.factors (S.enter state v bits.2.1 bits.2.2.1) bits.2.2.2))

theorem trialView {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) :
    (trial S R fieldBad state bits).attempt=call S R fieldBad state bits := by
  unfold trial call MainRoutedGate.rankCall
  cases ranks (MainRoutedRaw.domain N 4 p Q r) bits.1 with
  | none => rfl
  | some v =>
    exact pointView N p (rationalCutoff N) (childCeiling N 4) (rationalArgument p Q r v)
      (algebraicArgument n Q r f xs v) v (fun _=>S.resume state bits)
      (fun _=>rationalReport S state v bits.2.1)
      (fun _=>algebraicReport S state v bits.2.1 bits.2.2.1)
      (fun alg=>descendants R fieldBad v alg.factors (S.enter state v bits.2.1 bits.2.2.1) bits.2.2.2)

private theorem chooseOnReport {N : ℕ} (report : Report) (has : globalFactor N report≠none) :
    ∃d, globalFactor N report=some d ∧ 1<d ∧ d<N ∧ d∣N := by
  cases e : globalFactor N report with
  | none => exact (has e).elim
  | some d => exact ⟨d,rfl,globalFactorSound e⟩

private theorem pointOutcome {H : Type u} (N p y Y a b : ℕ) (v : Point)
    (rejectState : Unit→H) (rat alg : Unit→Report) (cont : Report→H×Outcome N (List Word)) :
    let out := point N p y Y a b v rejectState rat alg cont
    let finish := (fun _ : Unit=>let children := cont (alg ())
      (children.1,sourceCommit N p v (rat ()) (alg ()) children.2))
    (out.next,out.outcome) =
      if proper : ∃ d, out.attempt.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N then
        (rejectState (),.factor (Classical.choose proper) (Classical.choose_spec proper).2)
      else if out.attempt.verified then finish () else (rejectState (),.failed) := by
  dsimp only
  by_cases raw : rawChecks v
  · by_cases rf : globalFactor N (rat ())≠none
    · simp only [point,if_pos raw,dif_pos rf]
      have hit := chooseOnReport (rat ()) rf
      rw [dif_pos hit]
      exact congrArg (fun out=> (rejectState (),out))
        (factorAt_eq N (rat ()) rf (Classical.choose hit) (Classical.choose_spec hit).1)
    · simp only [point,if_pos raw,dif_neg rf]
      by_cases rp : accepts y a (rat ()).factors
      · simp only [if_pos rp]
        by_cases af : globalFactor N (alg ())≠none
        · simp only [dif_pos af]
          have hit := chooseOnReport (alg ()) af
          rw [dif_pos hit]
          exact congrArg (fun out=> (rejectState (),out))
            (factorAt_eq N (alg ()) af (Classical.choose hit) (Classical.choose_spec hit).1)
        · simp only [dif_neg af]
          by_cases ap : accepts Y b (alg ()).factors
          · simp [ap]
          · simp [ap]
      · simp [rp,reject]
  · simp [point,raw,reject]

theorem resultView {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) :
    ((trial S R fieldBad state bits).next,(trial S R fieldBad state bits).outcome)=runTrial S R fieldBad state bits := by
  let resolve (a : Attempt) : H×Outcome N Word :=
    if proper : ∃ d,a.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N then
      (S.resume state bits,.factor (Classical.choose proper) (Classical.choose_spec proper).2)
    else if a.verified then
      (ranks (MainRoutedRaw.domain N 4 p Q r) bits.1).elim (S.resume state bits,.failed)
        (fun v=>complete S R fieldBad state v bits.2)
    else (S.resume state bits,.failed)
  change _ = resolve (call S R fieldBad state bits)
  have eq : resolve (trial S R fieldBad state bits).attempt = resolve (call S R fieldBad state bits) :=
    congrArg resolve (trialView S R fieldBad state bits)
  rw [←eq]
  dsimp only [resolve]
  unfold trial
  cases ranks (MainRoutedRaw.domain N 4 p Q r) bits.1 with
  | none => simp [reject]
  | some v =>
    exact pointOutcome N p (rationalCutoff N) (childCeiling N 4) (rationalArgument p Q r v)
      (algebraicArgument n Q r f xs v) v (fun _=>S.resume state bits)
      (fun _=>rationalReport S state v bits.2.1)
      (fun _=>algebraicReport S state v bits.2.1 bits.2.2.1)
      (fun alg=>descendants R fieldBad v alg.factors (S.enter state v bits.2.1 bits.2.2.1) bits.2.2.2)

def search {N : ℕ} {H U : Type u} (step : H→U→Result N H) :
    List U→ℕ→ℕ→H→H×Outcome N Word
  | [],_,_,state => (state,.failed)
  | _::_,0,_,state => (state,.failed)
  | _::_,_+1,0,state => (state,.failed)
  | bits::tail,a+1,c+1,state =>
    let result := step state bits
    if result.outcome.failedFlag then
      let flag := decide (∃d,result.attempt.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N)
      search step tail (a+1-CommonField.flag (flag || result.attempt.invoked))
        (c+1-CommonField.flag (flag || result.attempt.verified)) result.next
    else (result.next,result.outcome)

private theorem searchProjection {N : ℕ} {H U : Type u} (step : H→U→Result N H)
    (read : H→U→Trial) (go : H→U→H×Outcome N Word)
    (effects : ∀state bits, ((step state bits).next,(step state bits).outcome)=go state bits)
    (counts : ∀state bits,
      let o := (step state bits).attempt
      let factor := decide (∃d,o.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N)
      (read state bits).invocationMark=(factor || o.invoked) ∧ (read state bits).candidateMark=(factor || o.verified)) :
    ∀(blocks : List U) (a c : ℕ) (state : H),
      search step blocks a c state = MainInternalRequestLoop.search read go blocks a c state := by
  intro blocks
  induction blocks with
  | nil => intro a c state; rfl
  | cons bits tail ih =>
    intro a c state
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        have v := effects state bits
        have fst := congrArg Prod.fst v
        have snd := congrArg Prod.snd v
        simp only [Prod.fst,Prod.snd] at fst snd
        have bd := counts state bits
        dsimp only at bd
        by_cases hit : (step state bits).outcome.failedFlag=true
        · have next : (go state bits).2.failedFlag=true := snd ▸ hit
          simp only [search,MainInternalRequestLoop.search,if_pos hit,if_pos next]
          rw [←bd.1,←bd.2]
          exact (ih _ _ _).trans (congrArg (MainInternalRequestLoop.search read go tail _ _) fst)
        · have next : ¬(go state bits).2.failedFlag=true := fun h=>hit (snd.symm ▸ h)
          simpa only [search,MainInternalRequestLoop.search,if_neg hit,if_neg next] using v

theorem searchView {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) :
    ∀(blocks : List (SourceBlock N p Q r GR GA)) (a c : ℕ) (state : H),
      search (trial S R fieldBad) blocks a c state =
        MainInternalRequestLoop.search (observe N (MainRoutedRaw.domain N 4 p Q r) ∅ (call S R fieldBad))
          (runTrial S R fieldBad) blocks a c state := by
  refine searchProjection (trial S R fieldBad)
    (observe N (MainRoutedRaw.domain N 4 p Q r) ∅ (call S R fieldBad))
    (runTrial S R fieldBad) (resultView S R fieldBad) ?_
  intro state bits
  let od := fun (o : Attempt) => decide (∃d,o.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N)
  let A := (trial S R fieldBad state bits).attempt
  let B := call S R fieldBad state bits
  have eq : B=A := (trialView S R fieldBad state bits).symm
  dsimp only [observe,Trial.invocationMark,Trial.candidateMark]
  exact ⟨congrArg (fun a=>od a || a.invoked) eq,congrArg (fun a=>od a || a.verified) eq⟩
def run {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (reserve : ℚ)
    (bits : List (SourceBlock N p Q r GR GA)) (initial : H) : H×Outcome N Word :=
  search (trial S R fieldBad) bits (4096*algebraicInverse reserve N*FifthPrintedRawQuota.repeats N)
    (128*FifthPrintedRawQuota.repeats N) initial

theorem runView {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (reserve : ℚ)
    (bits : List (SourceBlock N p Q r GR GA)) (initial : H) :
    run S R fieldBad reserve bits initial=FifthRecursiveSourceExecution.run S R fieldBad reserve bits initial :=
  searchView S R fieldBad bits _ _ initial

end FifthRecursiveSourceTransaction
#print axioms FifthRecursiveSourceTransaction.trialView
#print axioms FifthRecursiveSourceTransaction.runView
