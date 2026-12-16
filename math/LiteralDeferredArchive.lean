module

public import LiteralReachedArchive
public import LiteralArchiveLazy

@[expose] public section

/-! Astra 6.2. Compare the deferred argument to a fixed archive on the
one reached row branch. Private gcd and exhaustion are left as the
actual chronological output on both sides. -/
namespace LiteralDeferredArchive
open LiteralChronologicalBackend LiteralReachedArchive LiteralCompletedBackend
open NativeMixedLedger NativeObservedArchive MainPrivateStoppedDriver PrivateWordProduct
open PrivateCanonicalProduct PrivateCompletedTape
open LiteralLateEpochComparison LiteralLateFibre
open PhysicalPublicContinuation LateAddressedSlots
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open scoped Classical
set_option maxHeartbeats 5300000
set_option maxRecDepth 17500
set_option synthInstance.maxSize 5500

theorem drive_eq {N raw k : ℕ} [NeZero N] {State : Type*}
    (F : Family N k) (draw : State→Option PairCode×State)
    (D : KalaiAdaptiveTranscript.Driver ℕ Records (Halt N) raw) (s : State)
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Family N k×Payload k))
    (rows : NativePhysicalPrepared.Returned raw) (w : PivotRows k) (bits : List (ℕ×ZMod 2))
    (read : ∀obs kept result scalars,
      (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept result scalars →
      result=.rows ∧ readSlots kept=some rows)
    (reply : afterRows rows=.row (F,w,bits)) :
    LiteralArchiveLazy.drive draw D s afterRows=
      LiteralChronologicalBackend.drive ⟨rows,w⟩ F draw D s (fun _=>some bits) := by
  have eq := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold LiteralArchiveLazy.drive LiteralChronologicalBackend.drive
  dsimp only
  rw [eq]
  cases seen : (PrivateChronologicalLinear.execute (N:=N) draw D s).1 with
  | factor d tested => rfl
  | exhausted tested => rfl
  | returned obs kept result scalars =>
    obtain ⟨done,safe⟩ := read obs kept result scalars seen
    subst result
    dsimp only
    rw [safe]
    dsimp only
    rw [reply]
    dsimp only [Option.bind]

variable {u v raw k g : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : MainPrivateScreenScan.Caps)
variable (I : Classes u v) (ends : Fin raw→Classes u v)

theorem physical (F : Family (u*v) g) (w : PivotRows g) (bits : List (ℕ×ZMod 2))
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome (u*v) (Family (u*v) g×Payload g))
    (got : (observed X book caps I ends).result=.rows)
    (reply : afterRows (observed X book caps I ends).retained=.row (F,w,bits))
    (r : RawFibre (canonical I) (canonical ∘ ends)) (tail : List PairCode) :
    let L := observed X book caps I ends
    let D := LiteralLateEpochComparison.physical X book caps I
    let s := privatePacket I ends r tail
    LiteralArchiveLazy.drive PrivateCompletedTape.read D s afterRows =
      LiteralChronologicalBackend.drive (LiteralSelectedRows.A L w) F PrivateCompletedTape.read D s (fun _=>some bits) := by
  intro L D s
  let archived : Archive raw g := ⟨L.retained,w⟩
  have eq : LiteralSelectedRows.A L w=archived := rfl
  rw [eq]
  apply drive_eq _ _ _ _ _ _ _ _ _ reply
  intro obs kept result scalars hit
  have trace := LiteralReachedArchive.actual_log X book caps I ends r tail
  dsimp only at trace
  rw [show (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
    (LiteralLateEpochComparison.physical X book caps I) (privatePacket I ends r tail)).1=_ from hit] at trace
  exact ⟨trace.2.trans got,trace.1⟩

end LiteralDeferredArchive
set_option linter.hashCommand false in
#print axioms LiteralDeferredArchive.physical
