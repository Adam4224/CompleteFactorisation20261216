module

public import NativeRetainedField
public import NativeProbeHeight
public import NativePhysicalBox
public import PhysicalRetainedLedger
public import ProbeRootEnumeration

@[expose] public section

/-! Astra 6.2. Instantiate the public main-field problem over every atom
actually retained in the stopped private-row log. Probe sizes are certified
from the pre-row boxes and the actual prime and root-index draws. -/
noncomputable section
namespace NativePhysicalPrepared

open NativeInitializedField NativeRetainedField
open NativeReturnedBox NativeProbeHeight
open GuardedPublicDependency
open FifthIncoming (fieldPrimes offsets)
open FifthIncomingNormalization (M)
open FifthWindowCase (topBits)
open MainPrivateStoppedDriver MainPrivateRecordedRows
open MainPrivateScreenScan (Caps)
open KalaiCompositeHalving KalaiCompositeRow PrivateAddressedSlots
open Polynomial Filter Finset
open scoped NumberField Classical Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000

variable {N : ℕ} (X : Context N)

abbrev proposal
    (hQ : X.Q ∈ fieldPrimes (M N)) (hr : X.r ∈ offsets (M N)) :=
  Proposal.ofMain X.fieldData hQ hr X.coefficients

structure Setup : Prop where
  admitted : PhysicalRetainedLedger.admissible X
  leading : ∀ hQ hr, IsUnit ((proposal X hQ hr).A : ZMod N)
  derivative : ∀ hQ hr, IsUnit (aeval (proposal X hQ hr).m (derivative (proposal X hQ hr).f))

def probeHeight
    (hQ : X.Q ∈ fieldPrimes (M N)) (hr : X.r ∈ offsets (M N)) :=
  printedNormHeight (proposal X hQ hr) (mainWidth N)

theorem probe_band {N n : ℕ} (P : Proposal N n) {T : ℕ}
    {q : SignedCertificates.Probe P.f}
    (e : ∃ s ∈ ProbePopulation.trials (ProbePrintedWindow.xNat T) (n+2),
      ProbePopulation.proposal (ProbeRootEnumeration.roots P.f) s = some q) :
    q.p ∈ Ioc (ProbePrintedWindow.xNat T/2) (ProbePrintedWindow.xNat T) := by
  obtain ⟨s, hs, hit⟩ := e
  exact (ProbeSamplerWeights.proposal_sound _ (ProbeRootEnumeration.prime_label P.f) hs hit).1

abbrev Returned (n : ℕ) := List (Fin n × PrivateWordProduct.Records)
abbrev AtomIndex {n : ℕ} (rs : Returned n) := Σ j : Fin rs.length, RecordIndex (rs.get j).2

def atomAt {n : ℕ} (rs : Returned n) (i : AtomIndex rs) := recordAtom (rs.get i.1).2 i.2

def keep (bad : ℤ) (p : ℕ) := ¬ (p:ℤ) ∣ bad

theorem retained_width {u v n : ℕ} [Fact (2<u)] [Fact (2<v)] (X : Context (u*v))
    (caps : Caps) (book : ArrayBook X n) (I : Classes u v) (ends : Fin n → Classes u v) :
    let L := recorded n caps (tapes X book) I ends
    ∀ j ws, (j, ws) ∈ L.retained → ∀ w ∈ ws, Within (mainWidth (u*v)) w.2 := by
  apply retained_sound caps (tapes X book) I ends (fun _ ws => ∀ w ∈ ws, Within (mainWidth (u*v)) w.2)
  intro hist endpoint st ready ws ret
  obtain ⟨bits, actual⟩ := PrivateAddressedReached.descend_completed_source X book hist endpoint st ready ws ret
  exact NativePhysicalBox.private_records X.fieldData X.Q X.r X.coefficients X.bad X.reserve st.factors bits ws actual

theorem prepared_all : ∀ᶠ N : ℕ in atTop, ∀ u v [Fact (2<u)] [Fact (2<v)], u*v = N →
    (∀q : ℕ, q.Prime → q ≤ 2^topBits N → ¬ q∣N) →
    ∀ (X : Context (u*v)) (S : Setup X)
      (hQ : X.Q ∈ fieldPrimes (M (u*v))) (hr : X.r ∈ offsets (M (u*v)))
      {J : Type} (probes : J → SignedCertificates.Probe (proposal X hQ hr).f)
      (T : ℕ) (ten : 10 ≤ T) (height : ProbeClassAllowance.bits (2*probeHeight X hQ hr) ≤ T)
      (_band : ∀ j, ∃ s ∈ ProbePopulation.trials (ProbePrintedWindow.xNat T) (X.level+2),
        ProbePopulation.proposal (ProbeRootEnumeration.roots (proposal X hQ hr).f) s = some (probes j))
      (n : ℕ) (caps : Caps) (book : ArrayBook X n) (I : Classes u v) (ends : Fin n → Classes u v),
    let L := recorded n caps (tapes X book) I ends
    letI : NeZero (u*v) := ⟨Nat.mul_ne_zero (by have h := ‹Fact (2<u)›.out; omega)
      (by have h := ‹Fact (2<v)›.out; omega)⟩
    SelectedFieldColumns.Prepared
      (problem (proposal X hQ hr) Finset.univ (atomAt L.retained) (keep X.bad) probes) := by
  filter_upwards [PhysicalRetainedLedger.all_returns] with N real
  intro u v hu hv eq rough X S hQ hr J probes T ten height sampled n caps book I ends L
  letI : NeZero (u*v) := ⟨Nat.mul_ne_zero (by have h := hu.out; omega) (by have h := hv.out; omega)⟩
  let P := proposal X hQ hr
  have actual := (real u v eq rough X S.admitted n caps book I ends).1
  have within := retained_width X caps book I ends
  have hi : ∀ j, probeHeight X hQ hr < (probes j).p := by
    intro j
    exact (ProbePrintedWindow.smaller_than_window ten height).trans
      ((mem_Ioc.mp (probe_band P (sampled j))).1)
  refine prepared P Finset.univ (atomAt L.retained) (keep X.bad) probes S.admitted.2.2.1
    (S.leading hQ hr) (S.derivative hQ hr) ?_ ?_ ?_ ?_
  · intro i _
    let row := L.retained.get i.1
    let w := row.2.get i.2.1
    have rowMem : row ∈ L.retained := List.get_mem _ ⟨_,i.1.isLt⟩
    obtain ⟨_,_,cert⟩ := actual row.1 row.2 rowMem
    exact cert.norms w (List.get_mem _ ⟨_,i.2.1.isLt⟩) _ (List.get_mem _ ⟨_,i.2.2.isLt⟩)
  · intro i _
    let row := L.retained.get i.1
    let w := row.2.get i.2.1
    have rowMem : row ∈ L.retained := List.get_mem _ ⟨_,i.1.isLt⟩
    obtain ⟨_,_,cert⟩ := actual row.1 row.2 rowMem
    exact cert.units w (List.get_mem _ ⟨_,i.2.1.isLt⟩) _ (List.get_mem _ ⟨_,i.2.2.isLt⟩)
  · intro j
    exact (leading_le P _).trans_lt (hi j)
  · intro j i _
    let row := L.retained.get i.1
    let w := row.2.get i.2.1
    have rowMem : row ∈ L.retained := List.get_mem _ ⟨_,i.1.isLt⟩
    have bounds := within row.1 row.2 rowMem w (List.get_mem _ ⟨_,i.2.1.isLt⟩)
      (atomAt L.retained i) (List.get_mem _ ⟨_,i.2.2.isLt⟩)
    exact (norm_le P _ _ bounds.1 bounds.2).trans_lt (hi j)

end NativePhysicalPrepared
