module

public import NativeMixedPrepared
public import RetainedMatrixCompact
public import Batteries.Tactic.OpenPrivate
public import KalaiCompositeRow

@[expose] public section

/-! Astra 6.2. The observed checked plan uses only the public stopped log and
returned pivot words. Its fixed coordinates preserve the true raw slot IDs. -/
noncomputable section
namespace NativeObservedArchive

open NativeMixedLedger NativeMixedPrepared NativeFixedLedger
open MainPrivateObservedLedger KalaiAdaptiveTranscript KalaiCompositeRow KalaiCompositeHalving
open PublicDependencyLedger Finset
open scoped NumberField Classical BigOperators
open KalaiAdaptiveTranscript (hasSource)
set_option maxHeartbeats 4100000
set_option maxRecDepth 17000

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] {Result : Type*}
abbrev PivotRows (k : ℕ) := List ((ℕ × ℕ) × (Fin k × MainInternalRequestLoop.Word))

abbrev PublicLog (u v raw : ℕ) [Fact (2<u)] [Fact (2<v)] (Result : Type*) :=
  Log (NormRep u v) PrivateWordProduct.Records Result raw

def archive (L : PublicLog u v raw Result) (pivots : PivotRows k) : Archive raw k :=
  ⟨L.retained,pivots⟩

def observedValue (L : PublicLog u v raw Result) (i : Fin raw) : ZMod (u*v) :=
  match L.observations.find? (fun o => decide (o.1=i)) with
  | none => 1
  | some o => o.2.norm

theorem value_seen (L : PublicLog u v raw Result) (i : Fin raw) (hi : i ∈ L.visited) :
    ∃ z, (i,z) ∈ L.observations ∧ observedValue L i = (z.norm : ZMod (u*v)) := by
  unfold observedValue
  cases e : L.observations.find? (fun o => decide (o.1=i)) with
  | none =>
    obtain ⟨⟨j,z⟩,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have absent := List.find?_eq_none.mp e (j,z) mem
    simp [eq] at absent
    exact (absent eq).elim
  | some o =>
    obtain ⟨j,z⟩ := o
    have mem := List.mem_of_find?_eq_some e
    have located := List.find?_some e
    have eq : j=i := of_decide_eq_true located
    subst j
    exact ⟨z,mem,rfl⟩

variable [NeZero (u*v)] (F : Family (u*v) k) (L : PublicLog u v raw Result) (pivots : PivotRows k)
    (G : NativeMixedPrepared.Family.Guards F) (T : NativeMixedPrepared.Family.ProbeBook F)
    (pu : (L.retained.map Prod.fst).Nodup) (au : (pivots.map (Prod.fst ∘ Prod.fst)).Nodup)

abbrev ledger := NativeFixedLedger.Archive.fixed (archive L pivots) F (observedValue L) pu au

abbrev EvalRows := ∀ r, NativeMixedPrepared.Archive.RowData (archive L pivots) F r
  ((archive L pivots).target (observedValue L) r)

include G in
theorem retained (rows : EvalRows F L pivots) :
    (ledger F L pivots pu au).retained = (RetainedMatrixCompact.rowList L (pivots.map fun p => p.1.1)).toFinset := by
  let A := archive L pivots
  let D := A.ledger F (observedValue L)
  let e := NativeFixedLedger.Archive.rowEmbed A pu au
  have all : D.retained = univ := by
    ext r
    simp only [Ledger.retained, mem_filter, show D.offered = univ from rfl, mem_univ, true_and]
    exact iff_true_intro (NativeMixedPrepared.Archive.certified_row A F G (observedValue L) rows r).1
  change (NativeFixedLedger.reindex D e _).retained = _
  rw [NativeFixedLedger.retained_eq, all]
  ext r
  cases r with
  | inl i =>
    simp only [mem_map,mem_univ,true_and,List.mem_toFinset,RetainedMatrixCompact.private_mem,
      Log.retainedIDs,List.mem_toFinset]
    constructor
    · rintro ⟨s|s,h⟩
      · exact List.mem_map.mpr ⟨A.privateRows.get s,List.get_mem _ ⟨_,s.isLt⟩,Sum.inl.inj h⟩
      · cases h
    · intro hit
      obtain ⟨row,hr,eq⟩ := List.mem_map.mp hit
      obtain ⟨s,same⟩ := List.mem_iff_get.mp hr
      exact ⟨.inl s, congrArg Sum.inl ((congrArg Prod.fst same).trans eq)⟩
  | inr p =>
    simp only [mem_map,mem_univ,true_and,List.mem_toFinset,RetainedMatrixCompact.auxiliary_mem]
    constructor
    · rintro ⟨s|s,h⟩
      · cases h
      · exact List.mem_map.mpr ⟨A.pivotRows.get s,List.get_mem _ ⟨_,s.isLt⟩,Sum.inr.inj h⟩
    · intro hit
      obtain ⟨row,hr,eq⟩ := List.mem_map.mp hit
      obtain ⟨s,same⟩ := List.mem_iff_get.mp hr
      exact ⟨.inr s, congrArg Sum.inr ((congrArg (fun p => p.1.1) same).trans eq)⟩

include G in
theorem rowValue (rows : EvalRows F L pivots) (r : (archive L pivots).Row) :
    ((ledger F L pivots pu au).value (NativeFixedLedger.Archive.rowEmbed (archive L pivots) pu au r) :
      ZMod (u*v)) = (archive L pivots).target (observedValue L) r := by
  rw [show (ledger F L pivots pu au).value (NativeFixedLedger.Archive.rowEmbed (archive L pivots) pu au r) =
    ((archive L pivots).ledger F (observedValue L)).value r from NativeFixedLedger.value_on _ _ _ _]
  exact (NativeMixedPrepared.Archive.certified_row (archive L pivots) F G (observedValue L) rows r).2

def output (rows : EvalRows F L pivots) (seen : L.retainedIDs ⊆ L.visited)
    (usable : ∀ j, SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
      (NativePhysicalPrepared.keep (F.bad j)) (F.probes j))
    (S : Finset (RowKey raw)) (mark : RowKey raw)
    (ok : checkSelection (ledger F L pivots pu au) S (privateRows L) mark = true) :
    ObservedOutput (FieldIndex:=FieldSlot k) (Aux:=ℕ) (B:=FifthSignedSourceWord.RationalKey)
      (K:=F.K) (Atom:=fun _ => AtomKey raw) (Probe:=F.Probe) L := by
  let A := archive L pivots
  let D := ledger F L pivots pu au
  let e := NativeFixedLedger.Archive.rowEmbed A pu au
  refine ⟨D,S,mark,ok, ?_, ?_, ?_, ?_⟩
  · intro j _
    exact NativeMixedPrepared.Archive.fixed_prepared A F G T (observedValue L) rows pu au j
  · intro j _
    exact usable j
  · intro s
    let i := taggedSource L S s
    have t := (hasSource L S s).choose_spec
    change i ∈ L.retainedIDs ∧ Sum.inl i = s.val at t
    obtain ⟨z,mem,value⟩ := value_seen L i (seen t.1)
    obtain ⟨pair,pairIn,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp t.1)
    obtain ⟨r,read⟩ := List.mem_iff_get.mp pairIn
    have rawID : (L.retained.get r).1 = i := (congrArg Prod.fst read).trans eq
    have rowID : e (.inl r) = s.val := (congrArg Sum.inl rawID).trans t.2
    refine ⟨z,mem,?_⟩
    change (D.value s.val : ZMod (u*v)) = z.norm
    rw [← rowID, rowValue F L pivots G pu au rows]
    change observedValue L (L.retained.get r).1 = (z.norm : ZMod (u*v))
    rw [rawID, value]
  · intro s pick noPrivate
    simp only [checkSelection, decide_eq_true_eq] at ok
    have checked : D.check S = true := ok.1
    simp only [Ledger.check, decide_eq_true_eq] at checked
    have inLedger : s ∈ D.retained := checked.1 pick
    obtain ⟨r,_,rfl⟩ := mem_map.mp (mem_filter.mp inLedger).1
    cases r with
    | inl r =>
      exfalso
      apply noPrivate
      exact mem_map.mpr ⟨(L.retained.get r).1,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem _ ⟨_,r.isLt⟩,rfl⟩),rfl⟩
    | inr r =>
      change (D.value (e (.inr r)) : ZMod (u*v)) = 1
      exact rowValue F L pivots G pu au rows (.inr r)

end NativeObservedArchive
