module

public import LiteralLatePacket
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

theorem half_of_count {X : Type*} [Fintype X] [Nonempty X] (p : X→Prop) (dec : DecidablePred p)
    (h : Fintype.card X≤2*((@Finset.filter X p dec Finset.univ).card)) :
    (1:ℝ)/2≤PrivateVirtualUniform.prob p := by
  have pos : (0:ℝ)<Fintype.card X := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card X)
  have co : (Fintype.card X:ℝ) ≤ 2*((@Finset.filter X p dec Finset.univ).card:ℝ) := by exact_mod_cast h
  have bound : (1:ℝ)/2*(Fintype.card X:ℝ)≤((@Finset.filter X p dec Finset.univ).card:ℝ) := by
    linarith only [co]
  rw [PrivateVirtualUniform.prob_card,le_div_iff₀ pos]
  convert bound using 2
  apply congrArg Finset.card
  exact congrArg (fun dd => @Finset.filter X p dd Finset.univ) (Subsingleton.elim _ _)

theorem half (coin : (LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).Tape)
    (out : Output F (observed X book caps I ends))
    (returned : ((LateCertifiedMatrix.native idx F G T use (observed X book caps I ends) w h).run coin).output=some out)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    [Fintype (RawFibre (canonical I) (canonical ∘ ends))] [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]
    (tail : List PairCode) :
    let L := observed X book caps I ends
    let D := physical X book caps I
    let bits := fun _ : Unit => LatePublicSparseTape.compute idx F L w
      (LatePublicSparseTape.fairEquiv idx F L w G T use h coin)
    (1:ℝ)/2≤PrivateVirtualUniform.prob
      (fun r : RawFibre (canonical I) (canonical ∘ ends) =>
        (drive (LiteralSelectedRows.A L w) F PrivateCompletedTape.read D (privatePacket I ends r tail) bits).isSome) := by
  intro L D bits
  have mono := PrivateVirtualUniform.prob_mono
    (fun r => pointwise X book caps I ends idx F w G T use h coin out returned odd r tail)
  apply le_trans _ mono
  exact half_of_count _ _ (checked_fibre_half (checkedPlan X book caps I ends F out) I cop)

end LiteralLateFibre
set_option linter.hashCommand false in
#print axioms LiteralLateFibre.half
