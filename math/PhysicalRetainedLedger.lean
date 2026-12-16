module

public import RetainedPivotQueue
public import PrivateAddressedReached

@[expose] public section

/-! Astra 6.2. Every row and pivot demand in the stopped physical
private log has an arithmetic certificate from that slot's true word. -/
noncomputable section
namespace PhysicalRetainedLedger
open Finset Filter FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open OriginalMainLocalCount (fieldForm)
open MainParentChildIncidences (tapeForm)
open PrivatePhysicalColumns (RowFacts)
open MainPrivateStoppedDriver MainPrivateScreenScan KalaiAdaptiveTranscript
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PrivateAddressedSlots
open scoped Classical Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 3300000

def admissible {N : ℕ} (X : Context N) : Prop :=
  X.Q∈fieldPrimes (M N) ∧ X.r∈offsets (M N) ∧ IsUnit (X.Q:ZMod N) ∧
    X.coefficients.length=X.level+2 ∧ none∉X.coefficients ∧
    tapeForm X.Q X.r (fieldForm X.fieldData X.Q X.r) X.coefficients (Fin.last (X.level+2))∣X.bad

def attached {N : ℕ} (X : Context N) (a : ℕ) (ws : PrivateWordProduct.Records) :=
  ∃ s : MainPrivateScreenReports.State a,MainPrivateScreenReports.launchable N s ∧
    RowFacts N X.Q X.r a (tapeForm X.Q X.r (fieldForm X.fieldData X.Q X.r) X.coefficients) X.bad s.factors ws

theorem all_returns : ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] (_eq : u*v=N),
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(X : Context (u*v)),admissible X → ∀(n : ℕ) (caps : Caps) (book : ArrayBook X n)
      (I : Classes u v) (ends : Fin n→Classes u v),
    let L:=recorded n caps (tapes X book) I ends
    (∀i ws,(i,ws)∈L.retained → attached X (canonical (ends i)).norm ws) ∧
      (RetainedPivotQueue.demanded N L).length≤rationalCutoff N ∧
      (∀p∈RetainedPivotQueue.demanded N L,p.Prime ∧ 2^baseBits N<p ∧
        p≤AuxiliaryPrintedProfile.parentCap AuxiliaryPrintedFieldSupply.first N) := by
  filter_upwards [PrivatePhysicalColumns.returned] with N rows
  intro u v hu hv eq rough X hx n caps book I ends L
  subst N
  letI : NeZero (u*v) := ⟨(positive (u:=u) (v:=v)).ne'⟩
  obtain ⟨hQ,hr,qu,size,complete,lead⟩ := hx
  have sound (hist) (z : NormRep u v) (s : MainPrivateScreenReports.State z.norm) (pf) (ws)
      (reply : (tapes X book).descend hist z s pf=.completed ws) : attached X z.norm ws := by
    obtain ⟨bits,trace⟩ := PrivateAddressedReached.descend_completed_source X book hist z s pf ws reply
    exact ⟨s,pf,rows X.level X.fieldData rough X.Q hQ X.r hr qu X.coefficients size complete z.norm s pf
      X.bad lead X.reserve bits ws trace⟩
  have all := MainPrivateRecordedRows.retained_sound caps (tapes X book) I ends
    (fun z w=>attached X z.norm w) sound
  have valid (r) (h : r∈L.retained) : ∀w∈r.2,PrivatePhysicalColumns.coveredRational (u*v) w.2 := by
    obtain ⟨_,_,facts⟩ := all r.1 r.2 h
    exact facts.rational
  exact ⟨all,RetainedPivotQueue.size (u*v) L valid,RetainedPivotQueue.in_range (u*v) L valid⟩

end PhysicalRetainedLedger
