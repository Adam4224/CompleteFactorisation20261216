module

public import LiteralArchiveSelection
public import LatePublicSparseTape

@[expose] public section

/-! Astra 6.2. Zip the dense certified row-vector stream directly against
the reached retained rows, preserving the private absolute slot indices. -/
namespace LiteralSelectedRows
open LiteralArchiveSelection NativeMixedLedger NativeFixedLedger NativeObservedArchive
open NativeSparseReady PhysicalPublicContinuation PhysicalNativeGate MainPrivatePostQuota
open MainPrivateEpochProbability MainPrivateObservedLedger KalaiAdaptiveTranscript
open SparseSequentialProducts LatePublicSparseErasure Finset
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 4096

variable {raw k : ℕ}

def pickRows (A : Archive raw k) (rs : List (ℕ×ZMod 2)) : List A.Row :=
  ((RetainedBitPreparation.orderedRows A).zip rs).filterMap
    (fun p=>if p.2.2=1 then some p.1 else none)

theorem zip_filter {X : Type*} (as : List X) (tags : List (ℕ×ZMod 2))
    (bit : X→Bool) (shape : tags.map (fun p=>decide (p.2=1))=as.map bit) :
    (as.zip tags).filterMap (fun p=>if p.2.2=1 then some p.1 else none)=as.filter bit := by
  induction as generalizing tags with
  | nil => rfl
  | cons a as ih =>
    cases tags with
    | nil => simp at shape
    | cons t ts =>
      have eqs := List.cons.inj shape
      simp only [List.zip_cons_cons,List.filterMap_cons,List.filter_cons]
      rw [ih _ eqs.2]
      by_cases h : t.2=1
      · have b : bit a=true := eqs.1.symm.trans (decide_eq_true h)
        simp [b,h]
      · have b : bit a=false := eqs.1.symm.trans (decide_eq_false h)
        simp [b,h]

def privateID (A : Archive raw k) : A.Row→Option ℕ
  | .inl r => some (A.privateRows.get r).1.val
  | .inr _ => none

def absolute (A : Archive raw k) (rs : List A.Row) : List ℕ :=
  (rs.filterMap (privateID A)).mergeSort (·≤·)

theorem private_nodup (A : Archive raw k) (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup) (rs : List A.Row) (nd : rs.Nodup) :
    (rs.filterMap (privateID A)).Nodup := by
  let E := Archive.rowEmbed A pu au
  have unique : ∀ a b x,privateID A a=some x→privateID A b=some x→a=b := by
    rintro (a|a) (b|b) x ha hb
    · apply E.injective
      exact congrArg Sum.inl (Fin.ext ((Option.some.inj ha).trans (Option.some.inj hb).symm))
    · cases hb
    · cases ha
    · cases ha
  induction rs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases h : privateID A a with
    | none => exact ih tail
    | some x =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih tail⟩
      intro hx
      obtain ⟨b,bIn,hb⟩ := List.mem_filterMap.mp hx
      exact out (unique a b x h hb ▸ bIn)

theorem absolute_ordered (A : Archive raw k) (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup) (rs : List A.Row) (nd : rs.Nodup) :
    (absolute A rs).Pairwise (·<·) := by
  have sort : (absolute A rs).Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) _
  have perm := List.mergeSort_perm (rs.filterMap (privateID A)) (·≤·)
  have unique : (absolute A rs).Nodup := perm.nodup_iff.mpr (private_nodup A pu au rs nd)
  exact (sort.and unique).imp (fun h=>lt_of_le_of_ne h.1 h.2)

theorem absolute_mem (A : Archive raw k) (pu : (A.privateRows.map Prod.fst).Nodup)
    (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup) (rs : List A.Row) (a : ℕ) :
    a∈absolute A rs ↔ ∃ i : Fin raw,i.val=a ∧ Sum.inl i∈rs.map (Archive.rowEmbed A pu au) := by
  unfold absolute
  rw [(List.mergeSort_perm (rs.filterMap (privateID A)) (·≤·)).mem_iff]
  constructor
  · intro h
    obtain ⟨r,hr,known⟩ := List.mem_filterMap.mp h
    cases r with
    | inr _ => cases known
    | inl r =>
      exact ⟨(A.privateRows.get r).1,Option.some.inj known,List.mem_map_of_mem (f := Archive.rowEmbed A pu au) hr⟩
  · rintro ⟨i,hi,hm⟩
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hm
    cases r with
    | inr _ => cases eq
    | inl r =>
      exact List.mem_filterMap.mpr ⟨Sum.inl r,hr,congrArg some ((congrArg Fin.val (Sum.inl.inj eq)).trans hi)⟩

section Physical
variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) k) (L : Hist u v raw) (w : PivotRows k)
variable (G : NativeMixedPrepared.Family.Guards F)
variable (h : LateCertifiedMatrix.Valid idx F L w)

abbrev A := archive L w
noncomputable abbrev D := codedData F L w G h.pu h.au h.rows
abbrev E := Archive.rowEmbed (A L w) h.pu h.au
abbrev Out := Output F L

noncomputable def keep (out : Out F L) (r : (A L w).Row) : Bool :=
  decide (E idx F L w h r∈out.rows)

theorem ids : (RetainedBitPreparation.orderedRows (A L w)).map (E idx F L w h)=
    (D idx F L w G h).rawRows := by
  refine (RetainedBitPreparation.ordered_ids (A L w) h.pu h.au).trans ?_
  change _=((L.retained.map fun q=>Sum.inl q.1)++((w.map (Prod.fst ∘ Prod.fst)).map Sum.inr))
  simp only [A,archive,List.map_map,Function.comp_def]

private theorem get_eq_of_list {X : Type*} {a b : List X} (h : a=b) (i : ℕ)
    (ha : i<a.length) (hb : i<b.length) : a.get ⟨i,ha⟩=b.get ⟨i,hb⟩ := by cases h; rfl

theorem payload_matches (out : Out F L) :
    pickRows (A L w) (selectedPayload (D idx F L w G h) out)=picked (A L w) (keep idx F L w h out) := by
  apply zip_filter
  let rs := RetainedBitPreparation.orderedRows (A L w)
  let C := D idx F L w G h
  let f := fun j=>if C.compact.rowID (C.pattern.rowOrder.symm j)∈out.rows then (1:ZMod 2) else 0
  have same := ids idx F L w G h
  have sz : rs.length=C.rawRows.length := by simpa only [rs,List.length_map] using congrArg List.length same
  have payloadData : selectedPayload C out=coordinates f := by
    unfold selectedPayload
    apply congrArg coordinates
    funext j
    by_cases b : C.compact.rowID (C.pattern.rowOrder.symm j)∈out.rows <;> simp [f,b]
  apply List.ext_get
  · simp only [List.length_map]
    rw [payloadData,coordinates_length,Fintype.card_fin]
    exact sz.symm
  · intro i ha hb
    simp only [List.get_eq_getElem,List.getElem_map]
    have aa : i<(selectedPayload C out).length := by simpa only [List.length_map] using ha
    have ab : i<(coordinates f).length := payloadData ▸ aa
    have b : i<rs.length := by simpa only [rs,List.length_map] using hb
    have exactRead := get_eq_of_list payloadData i aa ab
    change decide (((selectedPayload C out).get ⟨i,aa⟩).2=1)=keep idx F L w h out (rs.get ⟨i,b⟩)
    rw [exactRead,coordinates_get]
    change decide (f ⟨i,_⟩=1)=keep idx F L w h out (rs.get ⟨i,b⟩)
    have hr : i<C.rawRows.length := sz ▸ b
    have hi : i<Fintype.card C.compact.Rows := by
      change i<Fintype.card (Fin C.rawRows.length)
      rw [Fintype.card_fin]
      exact hr
    have key : C.compact.rowID (C.pattern.rowOrder.symm ⟨i,hi⟩) =
        E idx F L w h (rs.get ⟨i,b⟩) := by
      change C.rawRows.get ⟨i,_⟩=_
      have cc := get_eq_of_list same i (by simpa only [List.length_map] using b) (sz ▸ b)
      simp only [List.get_eq_getElem,List.getElem_map] at cc
      exact cc.symm
    simp only [f,key,keep]
    by_cases seen : E idx F L w h (rs.get ⟨i,b⟩)∈out.rows <;> simp [seen]

theorem row_from_retained {N n : ℕ} {Obs Payload Result F B Aux : Type*}
    {K Atom Probe : F→Type*} [∀ j,Field (K j)] [∀ j,NumberField (K j)] [∀ j,Fintype (Probe j)]
    {L : KalaiAdaptiveTranscript.Log Obs Payload Result n}
    (I : RetainedMatrixCompact.Input (N:=N) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)
    (r : Fin n ⊕ Aux) (ret : r∈I.ledger.retained) :
    r∈RetainedMatrixCompact.rowList L I.pivots :=
  List.mem_toFinset.mp (I.retained_eq.symm ▸ ret)

theorem picked_keys (out : Out F L)
    (covered : out.rows ⊆ (D idx F L w G h).ledger.retained) :
    ((picked (A L w) (keep idx F L w h out)).map (E idx F L w h)).toFinset=out.rows := by
  ext r
  simp only [List.mem_toFinset,List.mem_map,mem_picked,keep,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hr
    have seen := covered hr
    have inRaw : r∈(D idx F L w G h).rawRows :=
      row_from_retained (D idx F L w G h).compact r seen
    rw [←ids idx F L w G h] at inRaw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp inRaw
    exact ⟨p,hr,rfl⟩

theorem ordered_from_payload (out : Out F L) :
    (absolute (A L w) (pickRows (A L w) (selectedPayload (D idx F L w G h) out))).Pairwise (·<·) := by
  rw [payload_matches idx F L w G h]
  exact absolute_ordered (A L w) h.pu h.au _ (picked_nodup _ _)

end Physical
end LiteralSelectedRows
set_option linter.hashCommand false in
#print axioms LiteralSelectedRows.ordered_from_payload
