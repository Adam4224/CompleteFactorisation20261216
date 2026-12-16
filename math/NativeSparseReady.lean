module

public import NativeSparseRows
public import NativeObservedArchive
public import RetainedSparseAssembly
public import RetainedLogSolver
public import RetainedColumnCodes

@[expose] public section

/-! Astra 6.2. The actual observed row archive supplies the sparse solver's
input, materialized pattern and all of its public readiness witnesses. -/
noncomputable section
namespace NativeSparseReady

open NativeMixedLedger NativeMixedPrepared NativeFixedLedger NativeObservedArchive
open NativePrintedExtras NativeSparseIdealEntries RetainedSparseAssembly RetainedMatrixCompact
open KalaiAdaptiveTranscript KalaiCompositeHalving
open Finset PublicDependencyLedger
open scoped Classical NumberField BigOperators
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 4096

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] {Result : Type*}
variable (F : Family (u*v) k) (L : PublicLog u v raw Result) (pivots : PivotRows k)
    (G : NativeMixedPrepared.Family.Guards F) (T : NativeMixedPrepared.Family.ProbeBook F)
    (pu : (L.retained.map Prod.fst).Nodup) (au : (pivots.map (Prod.fst ∘ Prod.fst)).Nodup)
    (rows : EvalRows F L pivots)

abbrev A := archive L pivots
abbrev D := NativeObservedArchive.ledger F L pivots pu au
abbrev rowID := NativeFixedLedger.Archive.rowEmbed (archive L pivots) pu au

include rows in
theorem local_norms (r : (A L pivots).Row) (j : FieldSlot k) :
    ∀ w ∈ (A L pivots).fieldRecord j r, ∀ a∈w.2,
      MainReturnedNormFactors.ValidNorm (F.proposal j).form a := by
  intro w hw a ha
  by_cases h : (A L pivots).origin r=j
  · have mem : w ∈ (A L pivots).record r := (if_pos h : (A L pivots).fieldRecord j r = _) ▸ hw
    have known := (rows r).normAtoms w mem a ha
    rw [h] at known
    exact known
  · have empty : (A L pivots).fieldRecord j r = [] := if_neg h
    rw [empty] at hw
    simp at hw

def data (code : MatrixKey F→ℕ) (inj : Function.Injective code) :
    RetainedSparseAssembly.Data (N:=u*v) (F:=FieldSlot k) (B:=FifthSignedSourceWord.RationalKey)
      (K:=F.K) (Atom:=fun _=>AtomKey raw) (Probe:=F.Probe) (Aux:=ℕ) L := by
  let X := A L pivots
  let E := rowID L pivots pu au
  let Q := D F L pivots pu au
  let extra := NativePrintedExtras.extra X F pu au
  let emit := NativeFixedProblem.extend E (fun r => NativeSparseCertificate.row X F r pu au) []
  refine ⟨Q,extra,pivots.map (Prod.fst ∘ Prod.fst),au,pu,?_,code,inj,emit,?_,?_⟩
  · have same (xs : List (RowKey raw)) (d e : DecidableEq (RowKey raw)) :
        @List.toFinset _ d xs = @List.toFinset _ e xs := by
      rw [Subsingleton.elim d e]
    refine Eq.trans ?_ (NativeObservedArchive.retained F L pivots G pu au rows).symm
    exact same _ _ _
  · intro q valid entry mem
    obtain ⟨r,_,rfl⟩ := mem_map.mp (mem_filter.mp valid).1
    change entry ∈ (emit (E r)) at mem
    have here : entry ∈ NativeSparseCertificate.row X F r pu au := by
      simpa only [emit,NativeFixedProblem.extend_image] using mem
    exact NativeSparseRows.listed X F (observedValue L) r pu au
      (local_norms F L pivots rows r) entry here
  · intro q valid c mem
    obtain ⟨r,_,rfl⟩ := mem_map.mp (mem_filter.mp valid).1
    change atKey (emit (E r)) c = _
    rw [show emit (E r) = NativeSparseCertificate.row X F r pu au from NativeFixedProblem.extend_image _ _ _ _]
    have unchanged : PrintedPublicMatrixLayout.bit Q (extraFromLog extra) (E r) c =
        PrintedPublicMatrixLayout.bit Q extra (E r) c := by
      cases c <;> first | rfl | cases (E r) <;> rfl
    rw [unchanged]
    exact NativeSparseRows.on_keys X F (observedValue L) r pu au
      (local_norms F L pivots rows r) c mem

def ready (code : MatrixKey F→ℕ) (inj : Function.Injective code)
    (seen : L.retainedIDs ⊆ L.visited)
    (usable : ∀ j, SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
      (NativePhysicalPrepared.keep (F.bad j)) (F.probes j)) :
    (data F L pivots G pu au rows code inj).compact.Ready := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j _
    exact NativeMixedPrepared.Archive.fixed_prepared (A L pivots) F G T (observedValue L) rows pu au j
  · intro j _
    exact usable j
  · intro i hi
    obtain ⟨z,hz,hval⟩ := NativeObservedArchive.value_seen L i (seen hi)
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨s,found⟩ := List.mem_iff_get.mp hp
    have rawID : (L.retained.get s).1=i := (congrArg Prod.fst found).trans eq
    have key : rowID L pivots pu au (Sum.inl s) = Sum.inl i := congrArg Sum.inl rawID
    refine ⟨z,hz,?_⟩
    change ((D F L pivots pu au).value (Sum.inl i) : ZMod (u*v)) = z.norm
    rw [← key, NativeObservedArchive.rowValue F L pivots G pu au rows]
    change observedValue L (L.retained.get s).1 = (z.norm : ZMod (u*v))
    rw [rawID,hval]
  · intro p hp
    change p ∈ pivots.map (Prod.fst ∘ Prod.fst) at hp
    obtain ⟨item,has,eq⟩ := List.mem_map.mp hp
    obtain ⟨s,read⟩ := List.mem_iff_get.mp has
    have key : rowID L pivots pu au (Sum.inr s) = Sum.inr p := by
      change Sum.inr (pivots.get s).1.1 = Sum.inr p
      rw [read]
      exact congrArg Sum.inr eq
    change ((D F L pivots pu au).value (Sum.inr p) : ZMod (u*v)) = 1
    rw [← key]
    exact NativeObservedArchive.rowValue F L pivots G pu au rows (Sum.inr s)

def run (code : MatrixKey F→ℕ) (inj : Function.Injective code)
    (seen : L.retainedIDs ⊆ L.visited)
    (usable : ∀ j, SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
      (NativePhysicalPrepared.keep (F.bad j)) (F.probes j)) (pages : ℕ)
    (len : L.retained.length = 2^Nat.clog 2 (8*pages))
    (coins : RetainedLogSolver.Coins (data F L pivots G pu au rows code inj).compact pages) :=
  RetainedLogSolver.run (data F L pivots G pu au rows code inj).compact
    (ready F L pivots G T pu au rows code inj seen usable)
    (data F L pivots G pu au rows code inj).pattern pages len coins

def codedData := data F L pivots G pu au rows
  (RetainedColumnCodes.code F.probeCount) (RetainedColumnCodes.injective F.probeCount)

def codedReady (seen : L.retainedIDs ⊆ L.visited)
    (usable : ∀ j, SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
      (NativePhysicalPrepared.keep (F.bad j)) (F.probes j)) :
    (codedData F L pivots G pu au rows).compact.Ready :=
  ready F L pivots G T pu au rows _ _ seen usable

def codedRun (seen : L.retainedIDs ⊆ L.visited)
    (usable : ∀ j, SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
      (NativePhysicalPrepared.keep (F.bad j)) (F.probes j))
    (pages : ℕ) (len : L.retained.length = 2^Nat.clog 2 (8*pages))
    (coins : RetainedLogSolver.Coins (codedData F L pivots G pu au rows).compact pages) :=
  RetainedLogSolver.run (codedData F L pivots G pu au rows).compact
    (codedReady F L pivots G T pu au rows seen usable)
    (codedData F L pivots G pu au rows).pattern pages len coins

end NativeSparseReady
