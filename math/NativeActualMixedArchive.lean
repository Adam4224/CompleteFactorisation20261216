module

public import NativeMixedDraws
public import NativeObservedArchive

@[expose] public section

/-! Astra 6.2. Assemble the fixed public ledger from the stopped private log
and the actual ordered auxiliary pivot execution. -/
noncomputable section
namespace NativeActualMixedArchive

open NativeInitializedField NativeMixedLedger NativeMixedPrepared NativeRetainedField
open NativePhysicalPrepared (proposal retained_width)
open MainPrivateStoppedDriver MainPrivateScreenScan
open PrivateAddressedSlots KalaiCompositeRow KalaiCompositeHalving
open PhysicalPivotPool AuxiliaryPrintedScales AuxiliaryPrintedProfile
open FifthWindowCase (topBits)
open FifthIncoming (fieldPrimes offsets)
open FifthIncomingNormalization (M)
open Polynomial Finset Filter
open scoped Classical NumberField Topology BigOperators
set_option maxHeartbeats 18000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 4096

theorem actual_rows : ∀ᶠ N : ℕ in atTop, ∀ u v [Fact (2<u)] [Fact (2<v)] (_eq : u*v=N),
    (∀ q : ℕ, q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀ (X : Context (u*v)) (_admitted : PhysicalRetainedLedger.admissible X)
      (hQ : X.Q ∈ fieldPrimes (M (u*v))) (hr : X.r ∈ offsets (M (u*v)))
      (raw : ℕ) (caps : Caps) (b : ArrayBook X raw) (I : Classes u v) (ends : Fin raw → Classes u v),
    let L := recorded raw caps (tapes X b) I ends
    ∀ (n k : ℕ) (aux : Fin k → AuxDraw (u*v) n)
      (count : FieldSlot k → ℕ)
      (probes : (j : FieldSlot k) → Fin (count j) →
        SignedCertificates.Probe (combinedProposal (proposal X hQ hr) aux j).f),
    let F := combined (proposal X hQ hr) X.bad aux count probes
    let data : Fin k → FieldData := fun f => (aux f).data
    ∀ (_G : NativeMixedPrepared.Family.Guards F)
      (fields : List (Fin k))
      (book : PhysicalPivotPool.Book data (u*v) L) (pivots)
      (_ret : PhysicalPivotPool.execute data (u*v) fields L book = .row pivots),
    let A : Archive raw k := ⟨L.retained,pivots⟩
    ∀ r, NativeMixedPrepared.Archive.RowData A F r (A.target (NativeObservedArchive.observedValue L) r) := by
  filter_upwards [PhysicalRetainedLedger.all_returns, FifthOwnSource.prices] with N returns cutoff
  intro u v hu hv eq rough X admitted hQ hr raw caps b I ends L n k aux count probes F data G fields book pivots ret A
  letI : NeZero (u*v) := ⟨Nat.mul_ne_zero (by have h := hu.out; omega) (by have h := hv.out; omega)⟩
  have privateRows := (returns u v eq rough X admitted raw caps b I ends).1
  have privateBox := retained_width X caps b I ends
  have roughHere : ∀ q : ℕ, q.Prime → q≤2^topBits (u*v) → ¬q∣u*v := by
    simpa only [eq] using rough
  have capHere : FifthOwnRationalPopulation.rationalCutoff (u*v) ≤ 2^topBits (u*v) := by
    simpa only [eq] using! cutoff.2.1
  have auxRough : ∀ q : ℕ, q.Prime → q ≤ parentCap AuxiliaryPrintedFieldSupply.first (u*v) → ¬q∣u*v := by
    intro q prime cap
    rw [AuxiliaryPrintedFieldSupply.firstCap] at cap
    exact roughHere q prime (cap.trans capHere)
  have qu (f : Fin k) (_ : f ∈ fields) : IsUnit ((data f).Q : ZMod (u*v)) := by
    have checked := G.denominators (some f)
    change IsUnit ((aux f).Q : ZMod (u*v)) at checked ⊢
    exact checked
  intro r
  cases r with
  | inl s =>
    let row := L.retained.get s
    have mem : row ∈ L.retained := List.get_mem _ ⟨_,s.isLt⟩
    obtain ⟨_,_,cert⟩ := privateRows row.1 row.2 mem
    refine ⟨?_, cert.units, cert.norms, NativeMixedPrepared.Archive.separatedOfBox A F _ (privateBox row.1 row.2 mem), ?_⟩
    · have retained : row.1 ∈ L.retainedIDs :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,mem,rfl⟩)
      have visited := (recorded_ids raw caps (tapes X b) I ends).2 retained
      obtain ⟨obs,seen,value⟩ := NativeObservedArchive.value_seen L row.1 visited
      have exactObs := MainPrivateObservedLedger.observed_value (start raw caps (tapes X b) I)
        (canonical ∘ ends) seen
      change PrivateWordProduct.value (u*v) X.Q X.r row.2 = NativeObservedArchive.observedValue L row.1
      rw [cert.target,value,exactObs]
      rfl
    · intro w hw a ha pe pf
      obtain ⟨pr, cap, _⟩ := cert.rational w hw a ha pe pf
      exact ⟨pr, roughHere _ pr (cap.trans capHere)⟩
  | inr s =>
    let row := pivots.get s
    let pe := row.1
    let f := row.2.1
    let W := row.2.2
    have hit : (pe,f,W) ∈ pivots := List.get_mem _ ⟨_,s.isLt⟩
    obtain ⟨once,_,fieldMem,t,built⟩ :=
      PhysicalPivotPool.actualSource (N:=u*v) (n:=raw) (Obs:=NormRep u v)
        (R:=Halt (u*v)) (F:=Fin k) data fields L book ret hit
    have run : AuxiliaryExecutedTree.source (u*v) (data f).Q (data f).r pe.1 (data f).form
        (data f).bad t = .row W := built
    obtain ⟨units,target,_,norms⟩ :=
      AuxiliaryReturnedProduct.source (data f).form (data f).bad t W (qu f fieldMem) auxRough run
    have box := NativeAuxiliaryBox.source (data f).form (data f).bad t W run
    have factors := (AuxiliaryReturnedFactors.sourceValid (data f).form (data f).bad t W run).1
    refine ⟨?_,?_,?_,?_,?_⟩
    · change PrivateWordProduct.value (u*v) (aux f).Q (aux f).r [(pe,W)] = 1
      simpa only [PrivateWordProduct.value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,once,pow_one,mul_one]
        using! target
    · change PrivateWordProduct.units (u*v) (aux f).Q (aux f).r [(pe,W)]
      intro w hw a ha
      have e : w=(pe,W) := List.mem_singleton.mp hw
      subst w
      exact units a ha
    · intro w hw a ha
      change w ∈ [(pe,W)] at hw
      obtain rfl := List.mem_singleton.mp hw
      exact norms a ha
    · apply NativeMixedPrepared.Archive.separatedOfBox
      intro w hw a ha
      change w ∈ [(pe,W)] at hw
      obtain rfl := List.mem_singleton.mp hw
      exact box a ha
    · intro w hw a ha p hp
      change w ∈ [(pe,W)] at hw
      obtain rfl := List.mem_singleton.mp hw
      obtain ⟨prime,cap,_⟩ := (factors a ha).2.2.1 p hp
      exact ⟨prime,auxRough _ prime cap⟩

end NativeActualMixedArchive
