module

public import PhysicalStripRankLaw
public import LateInternalFrameCounters

@[expose] public section

/-! Astra 6.2. Replace the proof-side ordering of the actual internal
box by the executable floor-sum unranker. The stopped transaction,
including every failed candidate and child result, is unchanged after
an explicit fair-tape permutation. -/
noncomputable section
namespace LateInternalFloorTrial

open Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry
open LateInternalActualTrial (point finish)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open LateInternalRanked (domain LocalBlock)
open FifthPrintedStoppedSource (Block)
open FifthPrintedGateWiring (reject)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls counted)
open FifthChildRationalPopulation (rawBox rankSpace)
open FifthOwnRawSearch (ranks)
open scoped Classical
set_option maxHeartbeats 13000000
set_option maxRecDepth 27000
universe u

def trial {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (child : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word)
    (h : Unit) (u : LocalBlock k N e Q r p s GR GA C) : Result N Unit :=
  match PhysicalStripRank.decode p (M N) (width k N e) Q r s.val u.1.val with
  | none => ⟨reject,(),.failed⟩
  | some v =>
    point N (y N) (2^cut k N e) (r*v.2-Q*v.1) (FieldIncidences.norm F v/p) v (fun _=>())
      (fun _=>(R.rational e p h v u.2.1).report (y N))
      (fun _=>(R.algebraic e p h v u.2.1 u.2.2.1).report (2^cut k N e))
      (finish k e p R bad child h v u.2)

private theorem trial_eq {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (child : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word)
    (E : Equiv.Perm (Fin (rankSpace (domain k N e Q r p s).card)))
    (eq : ∀i,ranks (domain k N e Q r p s) (E i)=PhysicalStripRank.decode p (M N) (width k N e) Q r s.val i.val)
    (h : Unit) (u : LocalBlock k N e Q r p s GR GA C) :
    trial k e p s R bad child h u=LateInternalActualTrial.trial k e p s R bad child h (E u.1,u.2) := by
  unfold trial LateInternalActualTrial.trial
  simp only [eq]
  have after : (fun _ : Unit=>R.resume e p h (E u.1).val u.2.1 u.2.2.1)=(fun _ : Unit=>()) :=
    Subsingleton.elim _ _
  cases PhysicalStripRank.decode p (M N) (width k N e) Q r s.val u.1.val with
  | none =>
    exact congrArg (fun z=>({attempt:=reject,next:=z,outcome:=.failed} : Result N Unit)) (Subsingleton.elim _ _)
  | some _ => rw [after]
private def liftTape {A B : Type u} (E : A≃B) : ∀d,Tape A d ≃ Tape B d
  | 0 => Equiv.refl PUnit
  | d+1 => Equiv.prodCongr E (liftTape E d)

private theorem unpack {A B : Type u} (E : A≃B) :
    ∀d (x : Tape A d),MainInternalFreshTape.toList d (liftTape E d x)=
      (MainInternalFreshTape.toList d x).map E := by
  intro d
  induction d with
  | zero => intro x; rfl
  | succ d ih =>
    intro x
    obtain ⟨head,tail⟩:=x
    exact congrArg (List.cons (E head)) (ih tail)

private theorem countedMap {N : ℕ} {A B : Type} (E : A→B) (old : Unit→B→Result N Unit)
    (new : Unit→A→Result N Unit) (agree : ∀h x,new h x=old h (E x)) :
    ∀xs a c h,counted new xs a c h=counted old (xs.map E) a c h := by
  intro xs
  induction xs with
  | nil => intros;rfl
  | cons x xs ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        simp only [counted,List.map_cons,agree]
        split
        · rw [ih]
        · rfl

def frame {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (child : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word)
    (bits : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : Unit) :
    Calls×(Unit×Outcome N Word) :=
  counted (trial k e p s R bad child) (MainInternalFreshTape.toList (rawCount k N e) bits) (algCount k N e) (candCount N) h

theorem exactFrame {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (child : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word)
    (pp : 0<p) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (box : 16≤M N*width k N e) :
    let T := Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)
    ∃ perm : Equiv.Perm T,∀ bits h,frame k e p s R bad child bits h =
      LateInternalFrameCounters.metered k e p s R bad child (perm bits) h := by
  intro T
  have fit : PhysicalStripFibres.low (M N) (width k N e)≤PhysicalStripFibres.high (M N) (width k N e) :=
    PhysicalStripRank.stripFits box
  obtain ⟨e',eq,_⟩ := PhysicalStripRankLaw.permutation s pp hQ hr fit
  let B : Equiv.Perm (LocalBlock k N e Q r p s GR GA C) := Equiv.prodCongr e' (Equiv.refl _)
  let E : Equiv.Perm T := liftTape B (rawCount k N e)
  refine ⟨E,fun bits h=>?_⟩
  unfold frame LateInternalFrameCounters.metered
  rw [show E=liftTape B (rawCount k N e) from rfl,unpack]
  exact countedMap B _ _ (trial_eq k e p s R bad child e' eq) _ _ _ h

end LateInternalFloorTrial
set_option linter.hashCommand false in
#print axioms LateInternalFloorTrial.exactFrame
