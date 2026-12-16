module

public import PrivateAddressedArray

@[expose] public section

/-! Astra 6.2. The prequota debit for the actual printed raw cap,
with a normalized independent public coin book on each supported
original field draw. -/
noncomputable section
namespace PrivateAddressedPrintedDebit
open Filter Finset Real
open FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateStoppedDriver MainPrivateEpochSuccess MainPrivateJointSign
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalPrivateRow KalaiAdaptiveTranscript
open PrivateAddressedSlots PrivateAddressedArray PrivateAddressedSlotPrices
open PrivateWindowMinimum (represented)
open MainExecutedNormHeight (Supported)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096

theorem original_printed_prequota (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : PublishedTriples c)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N)
      {n : ℕ} (degree : n+2=mainDegree (u*v)),
      0<u*v → ¬(u*v).Prime → (∀q : ℕ,q.Prime → q≤2^topBits (u*v) → ¬q∣u*v) →
      ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily (u*v) n (M (u*v)) b),
      let A := asInternal degree mo ir bd base
      ∀Q∈fieldPrimes (M (u*v)),∀r∈offsets (M (u*v)),IsUnit (Q:ZMod (u*v)) →
      ∀xs : List (Option ℤ),xs.length=n+2 → Supported (u*v) xs →
      ∀(bad : ℤ)(k : ℕ)(hK : cap (u*v)≤2^k)(I : Classes u v),
      let X : Context (u*v) := ⟨n,A,Q,r,xs,bad,reserve⟩
      let S := represented (MainFivePrivateClasses.mask A base.form Q r xs)
      (∑ book : ArrayBook X (printedRaw (u*v)),physicalWeight X book*
        physicalEventMass hK (prequotaFailure X S I book))≤exp (-IntegerInputScales.H N) := by
  filter_upwards [physical_prices rh grh lpp cp models reserve positive,
    PrivateRawFailureBudget.affordable] with N prices raw
  intro u v hu hv eq n degree np comp rough b mo ir bd base A Q goodQ r goodr unit xs len sup bad k hK I X S
  subst N
  letI : NeZero (u*v) := ⟨np.ne'⟩
  have h := prices degree np comp rough b mo ir bd base Q goodQ r goodr unit xs len sup bad
  exact (original_law_debit hK X S I h).trans raw

section Join
variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] {FieldIndex Aux B : Type*}
    {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

theorem literal_left_disjunct (X : Context (u*v)) (S : Finset (Reduced (u*v))) (pages : ℕ)
    (book : ArrayBook X (printedRaw (u*v))) (I : Classes u v)
    (halves : Fin (printedRaw (u*v))→Classes u v)
    (solver : CheckedSolver (u:=u) (v:=v) (Payload:=PrivateWordProduct.Records) (Aux:=Aux) (B:=B)
      (K:=K) (Atom:=Atom) (Probe:=Probe) (printedRaw (u*v))) :
    publicFailure pages (tapes X book) solver S I halves ↔
      let L := recorded (printedRaw (u*v)) (printedCaps (u*v) pages) (tapes X book) I
        (endpointClasses I halves)
      prequotaFailure X S I book halves ∨ (L.result=.rows ∧ (solver L).isNone) :=
  Iff.rfl

end Join
end PrivateAddressedPrintedDebit
