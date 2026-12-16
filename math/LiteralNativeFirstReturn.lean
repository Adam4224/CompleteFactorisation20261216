module

public import LiteralDeferredArchive
public import LiteralLatePivotPhase
public import LiteralLateFibre
public import LiteralFusedPacket

@[expose] public section

/-! Astra 6.2. A real late pivot reply and a certified fair sparse reply
feed the exact first-return comparison on the actual physical class
stream. No stage runs on an omitted private slot. -/
namespace LiteralNativeFirstReturn
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open NativeMixedLedger NativeObservedArchive NativeSparseReady
open MainPrivateStoppedDriver PhysicalPublicContinuation PhysicalNativeGate
open PrivateCanonicalProduct PrivateChronological PrivateCompletedTape
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open LateAddressedSlots
open scoped Classical
set_option maxHeartbeats 7900000
set_option maxRecDepth 26500
set_option synthInstance.maxSize 8192

section Current
variable {u v raw k s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : MainPrivateScreenScan.Caps)
variable (I : Classes u v) (ends : Fin raw→Classes u v)
variable (idx : ℕ) (F : Family (u*v) s) (w : PivotRows s)
variable (G : NativeMixedPrepared.Family.Guards F)
variable (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable (h : LateCertifiedMatrix.Valid idx F (observed X book caps I ends) w)

theorem attained
    (coin : (LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).Tape)
    (out : Output F (observed X book caps I ends))
    (returned : ((LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).run coin).output=some out)
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome (u*v) (Family (u*v) s×Payload s))
    (got : (observed X book caps I ends).result=.rows)
    (ready : let L := observed X book caps I ends
      afterRows L.retained=.row (F,w,LatePublicSparseErasure.selectedPayload (codedData F L w G h.pu h.au h.rows) out))
    (odd : Odd (u*v)) (r : RawFibre (canonical I) (canonical ∘ ends)) (tail : List PairCode) :
    (fibreResult (checkedPlan X book caps I ends F out) I r).isSome →
      (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical X book caps I)
        (privatePacket I ends r tail) afterRows).isSome := by
  intro yes
  let L := observed X book caps I ends
  let body := LatePublicSparseErasure.selectedPayload (codedData F L w G h.pu h.au h.rows) out
  have eq := LiteralDeferredArchive.physical X book caps I ends F w body afterRows got ready r tail
  dsimp only at eq
  rw [eq]
  let «public» := fun _ : Unit=>LatePublicSparseTape.compute idx F L w
    (LatePublicSparseTape.fairEquiv idx F L w G T use h coin)
  have bits : (fun _ : Unit=>some body)=«public» := by
    funext _
    change some body=LatePublicSparseTape.compute idx F L w (LatePublicSparseTape.fairEquiv idx F L w G T use h coin)
    rw [LatePublicSparseTape.compute_payload idx F L w G T use h coin,returned]
    rfl
  rw [bits]
  exact LiteralLateFibre.pointwise X book caps I ends idx F w G T use h coin out returned odd r tail yes

theorem half
    (coin : (LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).Tape)
    (out : Output F (observed X book caps I ends))
    (returned : ((LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).run coin).output=some out)
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome (u*v) (Family (u*v) s×Payload s))
    (got : (observed X book caps I ends).result=.rows)
    (ready : let L := observed X book caps I ends
      afterRows L.retained=.row (F,w,LatePublicSparseErasure.selectedPayload (codedData F L w G h.pu h.au h.rows) out))
    (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    [Fintype (RawFibre (canonical I) (canonical ∘ ends))] [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]
    (tail : List PairCode) :
    (1:ℝ)/2≤PrivateVirtualUniform.prob
      (fun r : RawFibre (canonical I) (canonical ∘ ends) =>
        (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical X book caps I)
          (privatePacket I ends r tail) afterRows).isSome) := by
  have coupling := PrivateVirtualUniform.prob_mono
    (fun r=>attained X book caps I ends idx F w G T use h coin out returned afterRows got ready odd r tail)
  exact (half_of_count _ _ (checked_fibre_half (checkedPlan X book caps I ends F out) I cop)).trans coupling

end Current

end LiteralNativeFirstReturn
set_option linter.hashCommand false in
#print axioms LiteralNativeFirstReturn.half
