module

public import LatePublicContinuation
public import LateCertifiedMatrix
public import LateAuxiliaryRoutedPool

@[expose] public section

/-! Astra 6.2. A retained log requests precisely its own auxiliary words.
Only the returned rows choose the matrix and its fresh mark. -/
noncomputable section
namespace LateReachedMarkedPost
open Finset NativeMixedLedger NativeMixedPrepared NativeObservedArchive NativeFixedLedger
open MainPrivatePostQuota MainPrivateEpochProbability MainPrivateObservedLedger MainPrivateStoppedDriver
open MainPrivateScreenScan MainPrivateJointSign
open KalaiCompositeRow KalaiCompositeHalving KalaiCompositeAmbient KalaiAdaptiveTranscript KalaiClassLaw
open MainInternalChildLoop (Outcome)
open LateAddressedSlots (Source ArrayBook tapes)
open LateCertifiedMatrix (action)
open LatePublicContinuation (MatrixBook finish)
open PhysicalNativeGate (Usable Output)
open PhysicalPublicContinuation (Hist)
open PublicPivotFinishLaw (Pivots)
open scoped Classical BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096

variable {u v raw s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) s) (G : NativeMixedPrepared.Family.Guards F)
    (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable {Addr : Type} (pack : Pivots Addr→PivotRows s)
    (W : Hist u v raw→Type) [∀L,Fintype (W L)] [∀L,Nonempty (W L)]
    (get : ∀L : Hist u v raw,W L→Outcome (u*v) (Pivots Addr))

abbrev Solver (L : Hist u v raw) (ws : Pivots Addr) := (action idx F G T use L (pack ws)).Tape
abbrev Coins (L : Hist u v raw) := W L×MatrixBook (get L) (Solver idx F G T use pack L)

def localRun (L : Hist u v raw) (bits : Coins idx F G T use pack W get L) : Reply (u*v) (Output F L) :=
  finish (get L) (Solver idx F G T use pack L) (fun w=>(action idx F G T use L (pack w)).run) bits

variable (X : Source (u*v)) (C : Caps) (pre : ArrayBook idx X raw)
abbrev Toss := LatePublicContinuation.Coins X C pre (Coins idx F G T use pack W get)
def post (t : Toss idx F G T use pack W get X C pre) :=
  LatePublicContinuation.post X C pre (Coins idx F G T use pack W get) (localRun idx F G T use pack W get) t

theorem reached (I : Classes u v) (ends : Fin raw→Classes u v)
    (L : Hist u v raw) (seen : L=recorded raw C (tapes X pre) I (endpointClasses I ends)) (ε : ℝ)
    (exhausted : PrivateVirtualUniform.prob (fun a : W L=>(get L a).failedFlag=true)≤ε)
    (solver : ∀a ws,get L a=.row ws →
      (105/128:ℝ)≤PhysicalPublicAction.mass (action idx F G T use L (pack ws)) ReplySuccess) :
    (1-ε)*(105/128:ℝ)≤∑b : Toss idx F G T use pack W get X C pre,
      if ReplySuccess (post idx F G T use pack W get X C pre b L) then PublicReachedCoinLaw.weight b else 0 := by
  let S:=Solver idx F G T use pack L
  let act:=fun w=>(action idx F G T use L (pack w)).run
  have hold:=LatePublicContinuation.afterRate (get L) S act ε (105/128) (by norm_num) (by norm_num) exhausted solver
  subst L
  unfold post
  exact hold.trans_eq (LatePublicContinuation.actual X C pre (Coins idx F G T use pack W get)
    (localRun idx F G T use pack W get) I ends).symm

end LateReachedMarkedPost
set_option linter.hashCommand false in
#print axioms LateReachedMarkedPost.reached
