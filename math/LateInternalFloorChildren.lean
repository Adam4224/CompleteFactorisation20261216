module

public import LateInternalFloorTrial
import all LateInternalFloorTrial

@[expose] public section

/-! Astra 6.2. The same dyadic relabeling can be composed with a
bijection on each deferred child tape, without inspecting it before
the physical child call is reached. -/
noncomputable section
namespace LateInternalFloorChildren

open Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry
open LateInternalActualTrial (point finish)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open LateInternalRanked (domain LocalBlock)
open FifthPrintedStoppedSource (Block)
open FifthPrintedGateWiring (Report reject)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open FifthRecursiveSourceTransaction (Result)
open scoped Classical
open private liftTape unpack countedMap from LateInternalFloorTrial
set_option maxHeartbeats 11800000
set_option maxRecDepth 26000
universe u

private theorem loop_mapped {N : ℕ} {H C W : Type u} (E : Equiv.Perm C)
    (old new : H→ℕ→C→H×Outcome N W) (same : ∀h q t,new h q t=old h q (E t)) :
    ∀d qs (u : Tape C d) h,MainInternalChildLoop.run new d qs u h =
      MainInternalChildLoop.run old d qs (liftTape E d u) h := by
  intro d
  induction d with
  | zero => intro qs u h; cases qs <;> rfl
  | succ d ih =>
    intro qs u h
    cases qs with
    | nil => rfl
    | cons q qs =>
      obtain ⟨t,ts⟩:=u
      change MainInternalChildLoop.run new (d+1) (q::qs) (t,ts) h =
        MainInternalChildLoop.run old (d+1) (q::qs) (E t,liftTape E d ts) h
      simp only [MainInternalChildLoop.run,same]
      rcases e : old h q (E t) with ⟨g,out⟩
      cases out <;> simp only [ih]

theorem frameMapped {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA C : Type}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ)
    (old new : Unit→(q : ℕ)→ZMod q→C→Unit×Outcome N Word)
    (E : Equiv.Perm C) (same : ∀h q t c,new h q t c=old h q t (E c))
    (pp : 0<p) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (box : 16≤M N*width k N e) :
    let T := Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)
    ∃ perm : Equiv.Perm T,∀ bits h,LateInternalFloorTrial.frame k e p s R bad new bits h =
      LateInternalFrameCounters.metered k e p s R bad old (perm bits) h := by
  intro T
  obtain ⟨P,eq⟩ := LateInternalFloorTrial.exactFrame k e p s R bad new pp hQ hr box
  let BlockPerm : Equiv.Perm (LocalBlock k N e Q r p s GR GA C) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (liftTape E (childrenRoom N))))
  let Whole : Equiv.Perm T := liftTape BlockPerm (rawCount k N e)
  refine ⟨P.trans Whole,fun t h=>?_⟩
  rw [eq t h]
  have stepEq (z : Unit) (u : LocalBlock k N e Q r p s GR GA C) :
      LateInternalActualTrial.trial k e p s R bad new z u=
        LateInternalActualTrial.trial k e p s R bad old z (BlockPerm u) := by
    have shaped : BlockPerm u=(u.1,u.2.1,u.2.2.1,liftTape E (childrenRoom N) u.2.2.2) := rfl
    unfold LateInternalActualTrial.trial
    simp only [shaped,Prod.fst,Prod.snd]
    cases FifthOwnRawSearch.ranks (domain k N e Q r p s) u.1 with
    | none => rfl
    | some v =>
      have e' : finish k e p R bad new z v u.2=
          finish k e p R bad old z v (u.2.1,u.2.2.1,liftTape E (childrenRoom N) u.2.2.2) := by
        funext r a
        unfold finish
        rw [loop_mapped E (fun h q t=>old h q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) t)
          (fun h q t=>new h q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) t) (fun h q t=>same h q _ t)]
      exact congrArg (point N (y N) (2^cut k N e) (r*v.2-Q*v.1) (FieldIncidences.norm F v/p) v
        (fun _=>R.resume e p z u.1.val u.2.1 u.2.2.1)
        (fun _=>(R.rational e p z v u.2.1).report (y N))
        (fun _=>(R.algebraic e p z v u.2.1 u.2.2.1).report (2^cut k N e))) e'
  unfold LateInternalFrameCounters.metered
  change _=AuxiliaryExecutedCounters.counted _
    (MainInternalFreshTape.toList (rawCount k N e) (liftTape BlockPerm (rawCount k N e) (P t))) _ _ _
  rw [unpack]
  exact countedMap BlockPerm _ _ stepEq _ _ _ h

end LateInternalFloorChildren
set_option linter.hashCommand false in
#print axioms LateInternalFloorChildren.frameMapped
