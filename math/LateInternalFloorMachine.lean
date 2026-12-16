module

public import LateInternalFloorChildren
public import LateInternalPhysicalMachine
public import LateInternalNormArguments

@[expose] public section

/-! Astra 6.2. The executable rank decoder runs throughout the actual
late internal tree. Its independent finite tape is coupled to the
checked restart and candidate experiment at every depth. -/
noncomputable section
namespace LateInternalFloorMachine

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthHighBoxes (E)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open MainInternalRecursiveExecution (Recognizers)
open LateInternalRecursiveMachine (Key FamilyTape NodeTape legal)
open LateInternalRanked (LocalBlock)
open LateInternalStopped (rawCount)
open LateInternalRecursiveMachine (keyAt)
open scoped Classical Topology
set_option maxHeartbeats 19000000
set_option maxRecDepth 30000
universe u

structure Fit (k N Q r : ℕ) : Prop where
  Qdraw : Q∈fieldPrimes (M N)
  rdraw : r∈offsets (M N)
  boxes : ∀j,16≤M N*width k N (levelBits k N (j+1))

theorem fits {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ Q∈fieldPrimes (M N),∀ r∈offsets (M N),Fit k N Q r := by
  filter_upwards [LateInternalNormArguments.scales late,LateInternalGeometry.reserveReady late,
    LateInternalDepths.all late] with N scales ready levels
  intro Q hQ r hr
  refine ⟨hQ,hr,?_⟩
  intro j
  let e:=levelBits k N (j+1)
  have widthLower := LateInternalGeometry.baseWidth (levels j).1
  have logBound : log (16:ℝ)≤log (width k N e:ℝ) := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    have base : E 64≤E (lower k N) := Emono ready.2.2.1
    have log2 : 0≤log 2 := log_nonneg (by norm_num)
    unfold E at base widthLower
    norm_num only [Nat.cast_ofNat] at base
    linarith only [base,widthLower,log2]
  have wide : 16≤width k N e := by
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<16)
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp logBound
  have m1 : 1≤M N := (by decide : 1≤5).trans scales.1
  exact wide.trans ((Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ m1))

def run {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA : Type}
    (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ) :
    (fuel j : ℕ)→Key k N→FamilyTape k N Q r GR GA fuel j→Unit→Unit×Outcome N Word
  | 0,_,_,_,h => (h,.failed)
  | fuel+1,j,key,bits,h =>
    let e:=levelBits k N (j+1)
    if key.1.val≤2^e then
      if key.1.val≤2^cut k N e then run R bad fuel (j+1) key (bits key).1 h
      else
        let go := fun z q (t : ZMod q) u=>
          if ok : legal k N q then run R bad fuel (j+1) (keyAt ok t) u z
          else (z,.failed)
        (LateInternalFloorTrial.frame k e key.1.val key.2 R bad go (bits key).2 h).2
    else (h,.failed)

theorem coupled {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA : Type}
    (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ) (fit : Fit k N Q r) :
    ∀fuel j,∃ perm : Equiv.Perm (FamilyTape k N Q r GR GA fuel j),∀key bits h,
      run R bad fuel j key bits h=LateInternalPhysicalMachine.run R bad fuel j key (perm bits) h := by
  intro fuel
  induction fuel with
  | zero =>
    intro j
    exact ⟨Equiv.refl _,fun _ _ _=>rfl⟩
  | succ fuel ih =>
    intro j
    obtain ⟨childPerm, childEq⟩ := ih (j+1)
    let e:=levelBits k N (j+1)
    let C:=FamilyTape k N Q r GR GA fuel (j+1)
    let old := fun (z : Unit) (q : ℕ) (t : ZMod q) (u : C)=>
      if ok : legal k N q then LateInternalPhysicalMachine.run R bad fuel (j+1) (keyAt ok t) u z else (z,.failed)
    let new := fun (z : Unit) (q : ℕ) (t : ZMod q) (u : C)=>
      if ok : legal k N q then run R bad fuel (j+1) (keyAt ok t) u z else (z,.failed)
    have matchChild (z : Unit) (q : ℕ) (t : ZMod q) (u : C) : new z q t u=old z q t (childPerm u) := by
      by_cases ok : legal k N q
      · simpa only [old,new,dif_pos ok] using childEq (keyAt ok t) u z
      · simp only [old,new,dif_neg ok]
    have frames (key : Key k N) := LateInternalFloorChildren.frameMapped k e key.1.val key.2 R bad old new
      childPerm matchChild (incomingData key.1).1.pos fit.Qdraw fit.rdraw (fit.boxes j)
    choose FPerm FEq using frames
    let block (key : Key k N) : Equiv.Perm (NodeTape k N Q r e GR GA C key) :=
      Equiv.prodCongr childPerm (FPerm key)
    let panel : Equiv.Perm (FamilyTape k N Q r GR GA (fuel+1) j) := Equiv.piCongrRight block
    refine ⟨panel,fun key bits h=>?_⟩
    have carryMap : (panel bits key).1=childPerm (bits key).1 := rfl
    have frameMap : (panel bits key).2=FPerm key (bits key).2 := rfl
    by_cases legal : key.1.val≤2^e
    · by_cases carry : key.1.val≤2^cut k N e
      · simpa only [run,LateInternalPhysicalMachine.run,e,if_pos legal,if_pos carry,carryMap] using
          childEq key (bits key).1 h
      · have frameEq := congrArg Prod.snd (FEq key (bits key).2 h)
        simpa only [run,LateInternalPhysicalMachine.run,e,if_pos legal,if_neg carry,frameMap,old,new] using frameEq
    · simp only [run,LateInternalPhysicalMachine.run,e,if_neg legal]

theorem sameLaw {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA : Type}
    (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ) (fit : Fit k N Q r)
    (fuel j : ℕ) (key : Key k N) (state : Unit) (P : Unit×Outcome N Word→Prop) :
    Nat.card {t : FamilyTape k N Q r GR GA fuel j // P (run R bad fuel j key t state)} =
      Nat.card {t : FamilyTape k N Q r GR GA fuel j // P (LateInternalPhysicalMachine.run R bad fuel j key t state)} := by
  obtain ⟨e,eq⟩:=coupled R bad fit fuel j
  exact Nat.card_congr (e.subtypeEquiv (fun t=>by rw [eq key t state]))

end LateInternalFloorMachine
set_option linter.hashCommand false in
#print axioms LateInternalFloorMachine.coupled
set_option linter.hashCommand false in
#print axioms LateInternalFloorMachine.sameLaw
