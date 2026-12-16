module

public import LiteralArchiveHalt
public import LiteralLatePacket
public import LatePrivatePhysicalTranscript

@[expose] public section

/-! Astra 6.2. The executable consumes the archive actually returned by
the chronological driver. A terminal proper-factor output is never
converted into a failed sparse trial. -/
namespace LiteralReachedArchive
open LiteralLateFibre LiteralLateEpochComparison LiteralChronologicalBackend
open LiteralSelectedRows LiteralCompletedBackend
open LatePrivatePhysicalTranscript LateAddressedSlots MainPrivateStoppedDriver
open NativeMixedLedger NativeObservedArchive PrivateWordProduct
open PhysicalPublicContinuation PhysicalNativeGate MainInternalChildLoop
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation KalaiCompositeAmbient
open PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear PrivateCompletedTape
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option synthInstance.maxSize 8192

variable {u v raw k s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : MainPrivateScreenScan.Caps)
variable (I : Classes u v) (ends : Fin raw→Classes u v)
variable (F : Family (u*v) s)

section Physical
variable (r : RawFibre (canonical I) (canonical ∘ ends)) (tail : List PairCode)

theorem actual_log :
    let L := observed X book caps I ends
    let D := physical X book caps I
    match (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D (privatePacket I ends r tail)).1 with
    | .factor d _ => proper (u*v) d
    | .exhausted _ => False
    | .returned _ kept result _ => readSlots kept=some L.retained ∧ result=L.result := by
  intro L D
  have eq := LatePrivatePhysicalTranscript.transcript X book caps I (fun i=>(r i).val) tail
  dsimp only at eq
  rw [show (LatePrivatePhysicalTranscript.record X book caps I (fun i=>(r i).val))=L by
    change MainPrivateStoppedDriver.recorded raw caps (tapes X book) I (endpointClasses I (fun i=>(r i).val)) =
      MainPrivateStoppedDriver.recorded raw caps (tapes X book) I ends
    rw [ends_are_raw I ends r]] at eq
  change (match (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D (privatePacket I ends r tail)).1 with
    | .factor d tested => _
    | .exhausted _ => False
    | .returned obs kept result rows => _) at eq
  cases seen : (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D (privatePacket I ends r tail)).1 with
  | factor d tested =>
    rw [seen] at eq
    exact eq.1
  | exhausted tested =>
    rw [seen] at eq
    exact eq
  | returned obs kept result rows =>
    rw [seen] at eq
    obtain ⟨_,keep,halt,_,_,_,_,_⟩ := eq
    change kept=L.retained.map (PrivateChronologicalLinear.absolute 0) at keep
    change readSlots kept=some L.retained ∧ result=L.result
    exact ⟨keep ▸ readSlots_exact L.retained,halt⟩

theorem early_numeric (continuePublic : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome (u*v) (Payload s))
    {obs kept result scalars}
    (returns : (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read (physical X book caps I)
      (privatePacket I ends r tail)).1=.returned obs kept (.factor result) scalars) :
    drive F PrivateCompletedTape.read (physical X book caps I) (privatePacket I ends r tail) continuePublic=
      some result := by
  have e := congrArg Prod.fst (remember_trace (N:=u*v) PrivateCompletedTape.read (physical X book caps I) (privatePacket I ends r tail))
  unfold drive
  dsimp only
  rw [e,returns]

end Physical
end LiteralReachedArchive
set_option linter.hashCommand false in
#print axioms LiteralReachedArchive.actual_log
