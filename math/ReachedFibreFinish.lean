module

public import ReachedPublicAverage
public import ReachedVerifiedFactorOutput

@[expose] public section

/-! Astra 6.2. On the actual canonical class packet, the Boolean payoff
of captured records with a fixed public reply is exactly the proper-factor
event used in the private sign-fibre comparison. -/
noncomputable section
namespace ReachedFibreFinish
open LiteralLateEpochComparison LiteralLateFibre ReachedPrivatePlan
open PrivateCanonicalProduct PrivateChronological PrivateCompletedTape
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open LateAddressedSlots MainPrivateScreenScan FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw
open KalaiCompositeAmbient
open scoped Classical
set_option maxRecDepth 20000
set_option synthInstance.maxSize 6500
set_option maxHeartbeats 1200000

theorem original {k u v raw pub : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
    (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps) (I : Classes u v)
    (ends : Fin raw→Classes u v) (fibre : RawFibre (canonical I) (canonical ∘ ends))
    (suffix : List PairCode) (publicReply : NativePhysicalPrepared.Returned raw→ReachedPublicCursor.Public (u*v) pub) :
    let packet:=privatePacket I ends fibre suffix
    let keep:=LiteralFusedFinish.capture (raw:=raw) PrivateCompletedTape.read
      (LateNumericPrivateDriver.attemptNat X book caps) caps packet
    (ReachedPrivatePlan.finish (fun rows=>.done (publicReply rows)) keep.1 keep.2.1).mean score =
    score (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical X book caps I) packet publicReply).isSome := by
  dsimp only
  rw [←ReachedVerifiedFactorOutput.finish_project,ReachedVerifiedFactorOutput.finish_exact,
    ReachedPublicCursor.output]
  have lit:=LiteralFusedFinish.compare X book caps PrivateCompletedTape.read
    (privatePacket I ends fibre suffix) (PairCode.ofAccepted (canonPair I)) rfl publicReply
  exact congrArg (fun p=>score p.1.isSome) lit

end ReachedFibreFinish
set_option linter.hashCommand false in
#print axioms ReachedFibreFinish.original
