module

public import LateInternalRanked
public import AuxiliaryExecutionWork
import all FifthRecursiveSourceTransaction
import all LateInternalTrialBridge

@[expose] public section

/-! Astra 6.2. The physically ordered main trial decodes once, verifies
the rational report before drawing the algebraic report, and passes the
two cached reports into the child transaction. -/
noncomputable section
namespace LateInternalActualTrial

open Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry
open FifthPrintedGateWiring (Report accepts rawChecks globalFactor globalFactorSound reject)
open FifthPrintedStoppedSource (Point Block Attempt observe)
open FifthOwnRawSearch (ranks)
open MainInternalChildLoop (Outcome ordered Tape)
open MainInternalRequestLoop (Word commit execute)
open MainInternalRecursiveExecution (Recognizers)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls charge counted)
open LateInternalRanked (domain LocalBlock complete)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open MainRoutedGate (atPoint)
open private factorAt_eq from FifthRecursiveSourceTransaction
open FifthRecursiveSourceTransaction (factorAt)
open private countedEq from LateInternalTrialBridge
open scoped Classical
set_option maxHeartbeats 6400000
set_option maxRecDepth 20000
universe u

def point {H : Type u} (N y Y a b : ℕ) (v : Point)
    (after : Unit→H) (rat alg : Unit→Report) (down : Report→Report→H×Outcome N Word) : Result N H :=
  if rawChecks v then
    let rat := rat ()
    if h : globalFactor N rat≠none then
      ⟨⟨globalFactor N rat,false,false,false⟩,after (),factorAt rat h⟩
    else if accepts y a rat.factors then
      let alg := alg ()
      if h : globalFactor N alg≠none then
        ⟨⟨globalFactor N alg,true,false,false⟩,after (),factorAt alg h⟩
      else if accepts Y b alg.factors then
        let out := down rat alg
        ⟨⟨none,true,true,false⟩,out.1,out.2⟩
      else ⟨⟨none,true,false,false⟩,after (),.failed⟩
    else ⟨reject,after (),.failed⟩
  else ⟨reject,after (),.failed⟩

private theorem factorSame {N : ℕ} (r : Report) (h : globalFactor N r≠none)
    (f : ∃d,globalFactor N r=some d ∧ 1<d ∧ d<N ∧ d∣N) :
    factorAt r h=.factor (Classical.choose f) (Classical.choose_spec f).2 :=
  factorAt_eq N r h _ (Classical.choose_spec f).1

theorem reportView {H : Type u} (N y Y a b : ℕ) (v : Point)
    (after : Unit→H) (rat alg : Unit→Report) (down : Report→Report→H×Outcome N Word) :
    let A := atPoint N y Y a b (rawChecks v) (rat ()) alg (fun _=>false)
    let S := point N y Y a b v after rat alg down
    S.attempt=A ∧
    (S.next,S.outcome)=(if h : ∃d,A.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N then
      (after (),.factor (Classical.choose h) (Classical.choose_spec h).2)
      else if A.verified then down (rat ()) (alg ()) else (after (),.failed)) := by
  dsimp only
  by_cases raw : rawChecks v
  · by_cases rf : globalFactor N (rat ())≠none
    · have proper : ∃d,globalFactor N (rat ())=some d ∧ 1<d ∧ d<N ∧ d∣N := by
        cases h : globalFactor N (rat ()) with
        | none => exact (rf h).elim
        | some d => exact ⟨d,rfl,globalFactorSound h⟩
      simp only [point,atPoint,if_pos raw,dif_pos rf,if_pos rf,dif_pos proper]
      exact ⟨trivial,congrArg (fun t=>((after ()),t)) (factorSame (rat ()) rf proper)⟩
    · by_cases rp : accepts y a (rat ()).factors
      · by_cases af : globalFactor N (alg ())≠none
        · have proper : ∃d,globalFactor N (alg ())=some d ∧ 1<d ∧ d<N ∧ d∣N := by
            cases h : globalFactor N (alg ()) with
            | none => exact (af h).elim
            | some d => exact ⟨d,rfl,globalFactorSound h⟩
          simp only [point,atPoint,if_pos raw,dif_neg rf,if_neg rf,if_pos rp,dif_pos af,if_pos af,dif_pos proper]
          exact ⟨trivial,congrArg (fun t=>((after ()),t)) (factorSame (alg ()) af proper)⟩
        · have no : ¬∃d,(none : Option ℕ)=some d ∧ 1<d ∧ d<N ∧ d∣N := by simp
          by_cases ap : accepts Y b (alg ()).factors
          · simp [point,atPoint,raw,rf,rp,af,ap,no]
          · simp [point,atPoint,raw,rf,rp,af,ap,no]
      · simp [point,atPoint,raw,rf,rp,reject]
  · simp [point,atPoint,raw,reject]

def finish {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (h : H) (v : Point) (coins : GR×(GA×Tape C (childrenRoom N)))
    (rat alg : Report) : H×Outcome N Word :=
  let out:=MainInternalChildLoop.run (fun h' q bits=>child h' q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits)
    (childrenRoom N) (ordered (2^lower k N) fieldBad alg.factors) coins.2.2 (R.enter e p h v coins.1 coins.2.1)
  (out.1,commit N p v rat alg out.2)

def trial {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (h : H) (u : LocalBlock k N e Q r p s GR GA C) : Result N H :=
  let after := fun _ : Unit=>R.resume e p h u.1.val u.2.1 u.2.2.1
  match ranks (domain k N e Q r p s) u.1 with
  | none => ⟨reject,after (),.failed⟩
  | some v =>
    point N (y N) (2^cut k N e) (r*v.2-Q*v.1) (FieldIncidences.norm F v/p) v after
      (fun _=>(R.rational e p h v u.2.1).report (y N))
      (fun _=>(R.algebraic e p h v u.2.1 u.2.2.1).report (2^cut k N e))
      (finish k e p R fieldBad child h v u.2)

theorem trialView {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (h : H) (u : LocalBlock k N e Q r p s GR GA C) :
    let D:=domain k N e Q r p s
    let rr := fun z v g=>(R.rational e p z v g).report (y N)
    let aa := fun z v g (j : GA×Tape C (childrenRoom N))=>(R.algebraic e p z v g j.1).report (2^cut k N e)
    let gate := MainRoutedGate.rankCall D N (y N) (2^cut k N e) (fun v=>r*v.2-Q*v.1)
      (fun v=>FieldIncidences.norm F v/p) rr aa (fun _ _ _ _=>false)
    let after := fun z (b : LocalBlock k N e Q r p s GR GA C)=>R.resume e p z b.1.val b.2.1 b.2.2.1
    let S := trial k e p s R fieldBad child h u
    S.attempt=gate h u ∧ (S.next,S.outcome)=execute D gate after (complete k e p R fieldBad child) h u := by
  intro D rr aa gate after S
  unfold execute
  cases decode : ranks D u.1 with
  | none =>
    simp [S,trial,show ranks (domain k N e Q r p s) u.1=none from decode,decode,gate,MainRoutedGate.rankCall,after,reject]
  | some v =>
    have g : gate h u=atPoint N (y N) (2^cut k N e) (r*v.2-Q*v.1) (FieldIncidences.norm F v/p)
        (rawChecks v) (rr h v u.2.1) (fun _=>aa h v u.2.1 u.2.2) (fun _=>false) := by
      simp only [gate,MainRoutedGate.rankCall,decode,Option.elim]
    have view := reportView N (y N) (2^cut k N e) (r*v.2-Q*v.1) (FieldIncidences.norm F v/p) v
      (fun _=>after h u) (fun _=>rr h v u.2.1) (fun _=>aa h v u.2.1 u.2.2)
      (finish k e p R fieldBad child h v u.2)
    simp only [S,trial,show ranks (domain k N e Q r p s) u.1=some v from decode,decode,g,Option.elim]
    exact view

end LateInternalActualTrial
