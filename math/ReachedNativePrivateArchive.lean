module

public import ReachedChargedPrivateSlot
public import ReachedClassSlotPairs
import all ReachedPrivatePlanAgreement

@[expose] public section

/-! Astra 6.2. Integrate actual numerical screens and all reached
main-field descendants over the same classes that produce the private
archive. The public reader receives that archive with its chronological
scalars. The frozen slot books on the right enter only the proof. -/
noncomputable section
namespace ReachedNativePrivateArchive
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open AdaptiveClassDraw KalaiClassLaw PrivateCanonicalProduct
open MainPrivateStoppedDriver MainPrivateScreenScan PrivateWordProduct
open LateAddressedSlots ReachedPrivatePlan ReachedPrivatePlanAgreement
open ReachedClassSlotPairs
open private at_terminal from ReachedPrivatePlanAgreement
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8000
set_option maxRecDepth 22000

def readSlot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N n Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) : Screen N := fun _ used a =>
  ReachedNumericalSlot.run caps (ReachedNativeFiveScreens.gate rh grh k N)
    (ReachedChargedPrivateSlot.readSource rh grh k N n Q r f xs bad C d) used a

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {k raw pub : ℕ} (X : Source (u*v)) (caps : Caps)
variable (post : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public (u*v) pub))

private theorem archive (t : Fin (raw+1)→Reduced (u*v) × SlotBook k X) :
    let book : ArrayBook k X raw := fun j=>(t j.succ).2
    let packet:=List.ofFn fun i=>PairCode.ofAccepted (t i).1
    let keep:=LiteralFusedFinish.capture (raw:=raw) PrivateCompletedTape.read
      (LateNumericPrivateDriver.attemptNat X book caps) caps packet
    fixed (together (fun _ c a z=>ReachedNumericalSlot.localReply X caps c a z) caps post) t =
      finish post keep.1 keep.2.1 := by
  dsimp only
  let book : ArrayBook k X raw := fun j=>(t j.succ).2
  let loc : Local (u*v) (SlotBook k X) := fun _ c a z=>ReachedNumericalSlot.localReply X caps c a z
  have same : LateNumericPrivateDriver.attemptNat X book caps =
      fun i c a=>loc i c a (fetch book i) := by
    funext i c a
    have one : fetch (fun _ : Fin 1=>fetch book i) 0 = fetch book i := fetch_known _ (0 : Fin 1)
    simp only [loc,ReachedNumericalSlot.localReply,LateNumericPrivateDriver.attemptNat,one]
  rw [show LateNumericPrivateDriver.attemptNat X (fun j=>(t j.succ).2) caps=_ from same]
  simp only [together,fixed,LiteralFusedFinish.capture,List.ofFn_succ,PrivateCompletedTape.read]
  cases _h : PrivateChronological.guard (u*v) (PairCode.ofAccepted (t 0).1).a with
  | some d => apply at_terminal
  | none =>
    have align (j : Fin raw) : fetch book (0+j.val)=(t j.succ).2 := by
      simpa only [Nat.zero_add] using fetch_known book j
    have eq:=replay loc (fetch book) caps (PairCode.ofAccepted (t 0).1) raw 0 zeroCounts
      (finish post (PairCode.ofAccepted (t 0).1).a) (fun j=>t j.succ) [] align
    rw [List.append_nil] at eq
    exact eq

variable {n Q r : ℕ}
variable (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
local notation "E" => LatePrivateRowTrace.engine k (u*v) n Q r f xs bad

theorem original [Nonempty (Reduced (u*v))] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fit : LateInternalFloorMachine.Fit k (u*v) Q r)
    (boxes : ∀j : Fin 5,16≤FifthIncomingNormalization.M (u*v)*NativeLateMainSchedule.sourceWidth k (u*v) j)
    (C d : ℕ) :
    ideal (plan (readSlot rh grh k (u*v) n Q r f xs bad C d caps) caps post) =
      avg (fun t : Fin (raw+1)→Reduced (u*v)×SlotBook k E =>
        let book : ArrayBook k E raw:=fun j=>(t j.succ).2
        let packet:=List.ofFn fun i=>PairCode.ofAccepted (t i).1
        let keep:=LiteralFusedFinish.capture (raw:=raw) PrivateCompletedTape.read
          (LateNumericPrivateDriver.attemptNat E book caps) caps packet
        (finish post keep.1 keep.2.1).mean score) := by
  let loc : Local (u*v) (SlotBook k E) := fun _ c a z=>ReachedNumericalSlot.localReply E caps c a z
  rw [together_mean (readSlot rh grh k (u*v) n Q r f xs bad C d caps) loc
    (fun _ c a pay=>ReachedChargedPrivateSlot.original f xs bad rh grh
    fit boxes C d caps c a pay) caps post,←ReachedPrivatePlanMean.fixed_mean]
  apply congrArg avg
  funext t
  rw [show fixed (together loc caps post) t=_ from archive E caps post t]

end ReachedNativePrivateArchive
set_option linter.hashCommand false in
#print axioms ReachedNativePrivateArchive.original
