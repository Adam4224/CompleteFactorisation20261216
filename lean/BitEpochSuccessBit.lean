module

public import Batteries.Tactic.OpenPrivate
public import BitEpochSuccessDisintegration
public import ReachedOrderedBooks
public import ReachedEveryProbeTable
import all KalaiBinaryClassCursor

@[expose] public section

/-! Astra 6.2. The numeric post-probe mean retains half of the old
class-and-public factor mass before sampler retention is applied. -/
noncomputable section
namespace BitEpochSuccessBit
open FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw
open ReachedProductMeanDraft ReachedPublicAverage BitEpochSuccessDisintegration
open LateAddressedSlots KalaiClassLaw KalaiCompositeRow KalaiOuterAcceptance
open PrivateCanonicalProduct PrivateCompletedTape PrivateChronological
open Filter
open private cast_code from KalaiBinaryClassCursor
open scoped Classical Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 8500
set_option autoImplicit false

private theorem avg_head_tail {X : Type*} [Fintype X] {r : ℕ} (p : X→(Fin r→X)→ℝ) :
    avg (fun t : Fin (r+1)→X=>p (t 0) (fun i=>t i.succ))=avg (fun x=>avg (p x)) := by
  let e := (NativeProbeFirstSuccess.splitTape (A:=X) r).symm
  calc
    _=avg (fun t : X×(Fin r→X)=>p ((e t) 0) (fun i=>(e t) i.succ)) := (avg_equiv e _).symm
    _=_ := by exact avg_prod p

section Fixed
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (A : LateOpenedEpoch.Tuple k (u*v) n m)

def baseWork : WorkMap A := fun rows=>Classical.choice (show Nonempty (LiteralLatePivotPhase.Work A rows) from inferInstance)

theorem half_mass (base : WorkMap A) (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v))
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    (1:ℝ)/2*LateOpenedEpoch.factorMass A≤
      avg (fun b : LateOpenedEpoch.Pre A=>avg (fun t : Fin (LatePrivateCutoffs.raw k (u*v)+1)→Classes u v=>
        classCapture A b (t 0) rh grh (fun i=>t i.succ))) := by
  rw [ReachedOriginalMass.original,ReachedPivotMass.half_avg]
  apply PrivateVirtualUniform.avg_mono
  intro b
  rw [avg_head_tail (fun I t=>ReachedOriginalMass.success A b I t),
    avg_head_tail (fun I t=>classCapture A b I rh grh t),ReachedPivotMass.half_avg]
  apply PrivateVirtualUniform.avg_mono
  intro I
  exact shared A b I base arg odd cop rh grh

private theorem canonical_code (x : Reduced (u*v)) :
    PairCode.ofAccepted (canonPair (classEquiv x))=PairCode.ofAccepted x := by
  rw [canonPair,Equiv.symm_apply_apply]
  exact cast_code (show disc (u*v)=PrivateChronological.orderDisc u v by
    dsimp [disc,PrivateChronological.orderDisc]; push_cast; ring) x

private theorem packet (t : Fin (LatePrivateCutoffs.raw k (u*v)+1)→Reduced (u*v)) :
    PrivateCompletedTape.pack (canonPair (classEquiv (t 0)))
        (fun i : Fin (LatePrivateCutoffs.raw k (u*v))=>canonPair (classEquiv (t i.succ))) []=
      List.ofFn (fun i=>PairCode.ofAccepted (t i)) := by
  rw [PrivateCompletedTape.pack,List.ofFn_succ,List.append_nil]
  simp only [canonical_code]

theorem numeric (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v))
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    (1:ℝ)/2*LateOpenedEpoch.factorMass A≤
      avg (fun t : Fin (LatePrivateCutoffs.raw k (u*v)+1)→Reduced (u*v)×SlotBook k A.source=>
        let book : ArrayBook k A.source (LatePrivateCutoffs.raw k (u*v)) := fun i=>(t i.succ).2
        let packet := List.ofFn fun i=>PairCode.ofAccepted (t i).1
        let c:=LiteralFusedFinish.capture (raw:=LatePrivateCutoffs.raw k (u*v)) PrivateCompletedTape.read
          (LateNumericPrivateDriver.attemptNat (u:=u) (v:=v) A.source book A.limits) A.limits packet
        (ReachedPrivatePlan.finish (ReachedNativePublicReader.run A rh grh) c.1 c.2.1).mean score) := by
  apply (half_mass A (baseWork A) arg odd cop rh grh).trans_eq
  rw [←ReachedOrderedBooks.original (fun b t=>classCapture A b (t 0) rh grh (fun i=>t i.succ))]
  apply congrArg avg
  funext t
  unfold classCapture
  dsimp only
  rw [packet (k:=k) (u:=u) (v:=v) (fun i=>(t i).1)]

end Fixed

end BitEpochSuccessBit

set_option linter.hashCommand false in
#print axioms BitEpochSuccessBit.numeric
