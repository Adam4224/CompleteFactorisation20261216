module

public import LiteralLateEpochComparison
public import PrivateCompletedTape

@[expose] public section

/-! Astra 6.2. The completed private class packets are consumed by the
chronological reader, with an arbitrary unread suffix. A fair fixed
attained fibre retains the certified half-success lower bound. -/
namespace LiteralLateFibre
open LiteralLateEpochComparison LiteralChronologicalBackend LiteralSelectedRows
open NativeMixedLedger NativeFixedLedger NativeObservedArchive
open PhysicalPublicContinuation PhysicalNativeGate
open LateAddressedSlots MainPrivateStoppedDriver
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PrivateCanonicalProduct PrivateChronological PrivateCompletedTape
open scoped Classical BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option synthInstance.maxSize 8192

variable {u v raw k s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : MainPrivateScreenScan.Caps)
variable (I : Classes u v) (ends : Fin raw→Classes u v)
variable (idx : ℕ) (F : Family (u*v) s) (w : PivotRows s)
variable (G : NativeMixedPrepared.Family.Guards F) (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable (h : LateCertifiedMatrix.Valid idx F (observed X book caps I ends) w)

noncomputable def privatePacket (r : RawFibre (canonical I) (canonical ∘ ends)) (tail : List PairCode) : List PairCode :=
  PrivateCompletedTape.pack (canonPair I) (fun i=>canonPair (r i).val) tail

theorem pointwise (coin : (LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).Tape)
    (out : Output F (observed X book caps I ends))
    (returned : ((LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).run coin).output=some out)
    (odd : Odd (u*v)) (r : RawFibre (canonical I) (canonical ∘ ends)) (tail : List PairCode) :
    let L := observed X book caps I ends
    let D := physical X book caps I
    let P := checkedPlan X book caps I ends F out
    let bits := fun _ : Unit => LatePublicSparseTape.compute idx F L w
      (LatePublicSparseTape.fairEquiv idx F L w G T use h coin)
    (fibreResult P I r).isSome →
      (drive (LiteralSelectedRows.A L w) F PrivateCompletedTape.read D (privatePacket I ends r tail) bits).isSome := by
  intro L D P bits old
  have codes := PrivateCompletedTape.codes I (fun i=>(r i).val) tail
  have hyp := actual X book caps I ends PrivateCompletedTape.read (privatePacket I ends r tail)
    r codes.1 codes.2 idx F w G T use h coin out returned odd
  dsimp only at hyp
  cases e : (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D (privatePacket I ends r tail)).1 with
  | factor d tested =>
    rw [e] at hyp
    obtain ⟨good,eq⟩ := hyp
    rw [eq]
    rfl
  | exhausted _ =>
    rw [e] at hyp
    exact hyp.elim
  | returned _ _ _ _ =>
    rw [e] at hyp
    exact hyp.mpr old

end LiteralLateFibre
set_option linter.hashCommand false in
#print axioms LiteralLateFibre.pointwise
