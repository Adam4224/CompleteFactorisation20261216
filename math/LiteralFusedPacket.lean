module

public import LiteralFusedFinish
public import LiteralLatePacket

@[expose] public section

/-! Astra 6.2. A binary class reader with the actual accepted outputs
has exactly the same final factor reply as a completed physical class
packet. Unread suffixes may be different. -/
namespace LiteralFusedPacket
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open PrivateCanonicalProduct PrivateChronological PrivateCompletedTape
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open LateAddressedSlots MainPrivateScreenScan NativeMixedLedger
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 23000
set_option synthInstance.maxSize 8192

variable {u v raw k s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)
variable (I : Classes u v) (ends : Fin raw→Classes u v)

theorem same {S : Type*} (draw : S→Option PairCode×S) (state : S)
    (r : RawFibre (canonical I) (canonical ∘ ends))
    (first : (draw state).1=some (PairCode.ofAccepted (canonPair I)))
    (all : ∀i : Fin raw,PrivateChronologicalLinear.tapeAt draw i.val (draw state).2=
      some (PairCode.ofAccepted (canonPair (r i).val)))
    (tail : List PairCode)
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome (u*v) (Family (u*v) s×Payload s)) :
    (LiteralFusedFinish.run draw (LateNumericPrivateDriver.attemptNat X book caps) caps state afterRows).1=
      LiteralArchiveLazy.drive PrivateCompletedTape.read (physical X book caps I)
        (privatePacket I ends r tail) afterRows := by
  let code := PairCode.ofAccepted (canonPair I)
  let packet := privatePacket I ends r tail
  let D := physical X book caps I
  have known := PrivateCompletedTape.codes I (fun i=>(r i).val) tail
  have changeCode : (PrivateCompletedTape.read packet).1=(draw state).1 := known.1.trans first.symm
  have after (i : Fin raw) : PrivateChronologicalLinear.tapeAt PrivateCompletedTape.read i.val (PrivateCompletedTape.read packet).2 =
      PrivateChronologicalLinear.tapeAt draw i.val (draw state).2 := (known.2 i).trans (all i).symm
  have norm : code.a=(canonical I).norm := canonPair_norm I
  have coins :
      (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D packet).1 =
        (PrivateChronologicalLinear.execute (N:=u*v) draw D state).1 := by
    rw [PrivateChronologicalLinear.execute_matches,PrivateChronologicalLinear.execute_matches,changeCode,funext after]
  have fus := congrArg Prod.fst (LiteralFusedFinish.compare X book caps draw state code first afterRows)
  dsimp only at fus
  rw [norm] at fus
  rw [fus]
  have a := congrArg Prod.fst (LiteralChronologicalBackend.remember_trace (N:=u*v) draw D state)
  have q := congrArg Prod.fst (LiteralChronologicalBackend.remember_trace (N:=u*v) PrivateCompletedTape.read D packet)
  have xa := LiteralChronologicalBackend.remember_initial (N:=u*v) draw D state code first
  have xq := LiteralChronologicalBackend.remember_initial (N:=u*v) PrivateCompletedTape.read D packet code known.1
  change LiteralArchiveLazy.drive draw D state afterRows=
    LiteralArchiveLazy.drive PrivateCompletedTape.read D packet afterRows
  unfold LiteralArchiveLazy.drive
  dsimp only
  rw [a,q,coins,xa,xq]

end LiteralFusedPacket
set_option linter.hashCommand false in
#print axioms LiteralFusedPacket.same
