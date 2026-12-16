module

public import LateInternalFrameCounters
public import LateInternalRecursiveMachine

@[expose] public section

/-! Astra 6.2. The recursive main machine executes the cached local
transaction. Its outcomes agree tape by tape with the proof-side
stopped model used for the finite probability calculation. -/
noncomputable section
namespace LateInternalPhysicalMachine

open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open MainInternalRecursiveExecution (Recognizers)
open LateInternalRecursiveMachine (Key FamilyTape legal)
open LateInternalRecursiveMachine (keyAt)
open scoped Classical
set_option maxRecDepth 21000
set_option maxHeartbeats 7700000
universe u

def run {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) :
    (fuel j : ℕ)→Key k N→FamilyTape k N Q r GR GA fuel j→H→H×Outcome N Word
  | 0,_,_,_,h => (h,.failed)
  | fuel+1,j,key,bits,h =>
    let e:=levelBits k N (j+1)
    if key.1.val≤2^e then
      if key.1.val≤2^cut k N e then run R bad fuel (j+1) key (bits key).1 h
      else
        let go := fun z q (t : ZMod q) u=>
          if ok : legal k N q then run R bad fuel (j+1) (keyAt ok t) u z
          else (z,.failed)
        (LateInternalFrameCounters.metered k e key.1.val key.2 R bad go (bits key).2 h).2
    else (h,.failed)

theorem runEq {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) :
    ∀fuel j (key : Key k N) (bits : FamilyTape k N Q r GR GA fuel j) h,
      run R bad fuel j key bits h=LateInternalRecursiveMachine.run R bad fuel j key bits h := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro j key bits h
    let e:=levelBits k N (j+1)
    by_cases cap : key.1.val≤2^e
    · by_cases carry : key.1.val≤2^cut k N e
      · simpa only [run,LateInternalRecursiveMachine.run,e,if_pos cap,if_pos carry] using ih (j+1) key (bits key).1 h
      · let C:=FamilyTape k N Q r GR GA fuel (j+1)
        let old := fun (z : H) q (t : ZMod q) (u : C)=>
          if ok : legal k N q then LateInternalRecursiveMachine.run R bad fuel (j+1) (keyAt ok t) u z
          else (z,.failed)
        let active := fun (z : H) q (t : ZMod q) (u : C)=>
          if ok : legal k N q then run R bad fuel (j+1) (keyAt ok t) u z else (z,.failed)
        have same : active=old := by
          funext z q t u
          by_cases ok : legal k N q
          · simpa only [active,old,dif_pos ok] using ih (j+1) (keyAt ok t) u z
          · simp only [active,old,dif_neg ok]
        have step := (LateInternalFrameCounters.exact k e key.1.val key.2 R bad active (bits key).2 h).1
        rw [same] at step
        simp only [run,LateInternalRecursiveMachine.run,e,if_pos cap,if_neg carry]
        exact (congrArg (fun go=>(LateInternalFrameCounters.metered k e key.1.val key.2 R bad go (bits key).2 h).2)
          same).trans step
    · simp only [run,LateInternalRecursiveMachine.run,e,if_neg cap]

def launch {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) (fuel j q : ℕ)
    (s : ZMod q) (bits : FamilyTape k N Q r GR GA fuel j) (h : H) : H×Outcome N Word :=
  if q≤2^lower k N then (h,.row [])
  else if ok : legal k N q then run R bad fuel j (keyAt ok s) bits h
  else (h,.failed)

theorem launchMatches {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) (fuel j q : ℕ)
    (s : ZMod q) (bits : FamilyTape k N Q r GR GA fuel j) (h : H) :
    launch R bad fuel j q s bits h=LateInternalRecursiveMachine.launch R bad fuel j q s bits h := by
  by_cases base : q≤2^lower k N
  · simp only [launch,LateInternalRecursiveMachine.launch,if_pos base]
  · by_cases ok : legal k N q
    · simpa only [launch,LateInternalRecursiveMachine.launch,if_neg base,dif_pos ok] using
        runEq R bad fuel j (keyAt ok s) bits h
    · simp only [launch,LateInternalRecursiveMachine.launch,if_neg base,dif_neg ok]

end LateInternalPhysicalMachine
set_option linter.hashCommand false in
#print axioms LateInternalPhysicalMachine.launchMatches
