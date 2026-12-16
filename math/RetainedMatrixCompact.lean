module

public import MainPrivateObservedLedger
public import PrintedPublicMatrixLayout
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-! Astra 6.2. Compaction of the observed private slot list and the
verified auxiliary pivots. The compact coordinates decode to the exact
rows passed to the public square and private comparison checks. -/
noncomputable section
namespace RetainedMatrixCompact
open Finset PublicDependencyLedger PrintedPublicMatrixLayout
open KalaiCompositeRow KalaiAdaptiveTranscript MainPrivateObservedLedger
open SelectedFieldColumns RamifiedTranslation KalaiCompositeHalving
open scoped Classical BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

section Rows

variable {Obs Payload Result Aux : Type*} {n : ℕ}

def rowList (L : Log Obs Payload Result n) (pivots : List Aux) : List (Sum (Fin n) Aux) :=
  L.retained.map (fun row => Sum.inl row.1) ++ pivots.map Sum.inr

theorem private_mem {L : Log Obs Payload Result n} {pivots : List Aux} {i : Fin n} :
    Sum.inl i ∈ rowList L pivots ↔ i ∈ L.retainedIDs := by
  simp [rowList,Log.retainedIDs]

theorem auxiliary_mem {L : Log Obs Payload Result n} {pivots : List Aux} {i : Aux} :
    Sum.inr i ∈ rowList L pivots ↔ i ∈ pivots := by
  simp [rowList]

theorem rowNodup (L : Log Obs Payload Result n) (pivots : List Aux)
    (privateUnique : (L.retained.map Prod.fst).Nodup) (pivotUnique : pivots.Nodup) :
    (rowList L pivots).Nodup := by
  unfold rowList
  rw [show L.retained.map (fun row => Sum.inl row.1) =
      (L.retained.map Prod.fst).map Sum.inl from (List.map_map ..).symm]
  apply (privateUnique.map Sum.inl_injective).append (pivotUnique.map Sum.inr_injective)
  intro r left right
  obtain ⟨i,_,hi⟩ := List.mem_map.mp left
  obtain ⟨j,_,hj⟩ := List.mem_map.mp right
  exact Sum.inl_ne_inr (hi.trans hj.symm)

theorem rowNodupRun (D : Driver Obs Payload Result n) (observe : Fin n → Obs)
    (pivots : List Aux) (pivotUnique : pivots.Nodup) :
    (rowList (run D observe) pivots).Nodup :=
  rowNodup _ _ (run_ids D observe).2.1 pivotUnique

def fromList (xs : List Aux) (nd : xs.Nodup) : Fin xs.length ↪ Aux :=
  ⟨xs.get,List.nodup_iff_injective_get.mp nd⟩

theorem fromList_mem {xs : List Aux} (nd : xs.Nodup) (i : Fin xs.length) :
    fromList xs nd i ∈ xs := List.get_mem _ ⟨i.val,i.isLt⟩

theorem fromList_range (xs : List Aux) (nd : xs.Nodup) :
    ((univ : Finset (Fin xs.length)).map (fromList xs nd)) = xs.toFinset := by
  ext x
  simp only [mem_map,mem_univ,true_and,List.mem_toFinset]
  exact List.mem_iff_get.symm

end Rows

section Matrix
variable {N : ℕ} {F B Payload Result Obs Aux : Type*} {K Atom Probe : F → Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {n : ℕ}
local notation "Row" => Sum (Fin n) Aux
local notation "Column" => PrintedPublicMatrixLayout.Key F B Probe

/-- The additional parity bit is determined by the log's tag, so its
value cannot be chosen independently of the private source identifier. -/
def extraFromLog (extra : Extra F Row) : Extra F Row :=
  {extra with isPrivate := fun r => match r with | .inl _ => true | .inr _ => false}

/-- The offered pivot list, checked retained row identities, and the
physical list of column keys together specify the compact matrix input.
Column order is immaterial to the certificate and controlled by the list. -/
structure Input (L : Log Obs Payload Result n) where
  ledger : Ledger N F Row B K Atom Probe
  extra : Extra F Row
  pivots : List Aux
  pivotsNodup : pivots.Nodup
  privateNodup : (L.retained.map Prod.fst).Nodup
  retained_eq : (rowList L pivots).toFinset = ledger.retained
  liveColumns : List Column
  liveColumnsNodup : liveColumns.Nodup
  liveColumns_eq : ∀ c,c∈liveColumns ↔ c∈keys ledger (extraFromLog extra) ∧
    ∃ r∈ledger.retained,bit ledger (extraFromLog extra) r c≠0

namespace Input

variable {L : Log Obs Payload Result n}
variable (I : Input (N:=N) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

abbrev Rows := Fin (rowList L I.pivots).length

def rowID : I.Rows ↪ Row :=
  fromList _ (rowNodup L I.pivots I.privateNodup I.pivotsNodup)

theorem rowID_mem (i : I.Rows) : I.rowID i ∈ I.ledger.retained := by
  rw [←I.retained_eq,List.mem_toFinset]
  exact fromList_mem _ i

/-- Only columns with an actual nonzero compact entry enter the solve.
This list can equivalently be formed by merging the nonzero record keys. -/
def live : List Column := I.liveColumns

theorem liveNodup : I.live.Nodup := I.liveColumnsNodup

theorem mem_live {c : Column} : c ∈ I.live ↔
    c ∈ keys I.ledger (extraFromLog I.extra) ∧
    ∃ r ∈ I.ledger.retained,bit I.ledger (extraFromLog I.extra) r c ≠ 0 :=
  I.liveColumns_eq c

/-- Validation constructor from a full column list. The charged sparse
constructor supplies the materialized list directly. -/
def fromFull (L : Log Obs Payload Result n)
    (ledger : Ledger N F Row B K Atom Probe) (extra : Extra F Row)
    (pivots : List Aux) (pivotUnique : pivots.Nodup) (privateUnique : (L.retained.map Prod.fst).Nodup)
    (retainedEq : (rowList L pivots).toFinset=ledger.retained) (columns : List Column)
    (columnsNodup : columns.Nodup) (columnsEq : columns.toFinset=keys ledger (extraFromLog extra)) :
    Input (N:=N) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L := by
  let cs := columns.filter (fun c => (rowList L pivots).any
    (fun r=>decide (bit ledger (extraFromLog extra) r c≠0)))
  refine ⟨ledger,extra,pivots,pivotUnique,privateUnique,retainedEq,
    cs,columnsNodup.filter _,?_⟩
  intro c
  simp only [cs,List.mem_filter,List.any_eq_true]
  constructor
  · rintro ⟨hc,r,hr,hz⟩
    exact ⟨columnsEq ▸ List.mem_toFinset.mpr hc,r,
      retainedEq ▸ List.mem_toFinset.mpr hr,of_decide_eq_true hz⟩
  · rintro ⟨hc,r,hr,hz⟩
    exact ⟨List.mem_toFinset.mp (columnsEq.symm ▸ hc),r,
      List.mem_toFinset.mp (retainedEq.symm ▸ hr),decide_eq_true hz⟩

abbrev Columns := Fin I.live.length

def columnID : I.Columns ↪ Column := fromList I.live I.liveNodup

def binary : Matrix I.Rows I.Columns (ZMod 2) :=
  fun i j => bit I.ledger (extraFromLog I.extra) (I.rowID i) (I.columnID j)

def decode (x : I.Rows → ZMod 2) : Finset Row :=
  (univ.filter (fun i => x i = 1)).map I.rowID

theorem decode_sub (x : I.Rows → ZMod 2) : I.decode x ⊆ I.ledger.retained := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_map.mp hr
  exact I.rowID_mem i

theorem row_selected (x : I.Rows → ZMod 2) (i : I.Rows) :
    I.rowID i ∈ I.decode x ↔ x i = 1 := by
  simp only [decode,mem_map,mem_filter,mem_univ,true_and,EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact h
  · intro h
    exact ⟨i,h,rfl⟩

private theorem bin_cases (x : ZMod 2) : x=0 ∨ x=1 := by
  have bound := ZMod.val_lt x
  have z : x.val=0 ∨ x.val=1 := by omega
  exact z.imp (fun h=>ZMod.val_injective 2 (by simpa using h))
    (fun h=>ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; exact h))

theorem decode_sum (x : I.Rows → ZMod 2) (c : Column) :
    (∑ r ∈ I.decode x,bit I.ledger (extraFromLog I.extra) r c) =
      ∑ i : I.Rows,x i * bit I.ledger (extraFromLog I.extra) (I.rowID i) c := by
  rw [decode,sum_map,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases bin_cases (x i) with eq|eq <;> simp [eq]

theorem verify (x : I.Rows → ZMod 2) (zero : ∀ j,∑ i : I.Rows,x i * I.binary i j=0) :
    PrintedPublicMatrixLayout.check I.ledger (extraFromLog I.extra) (I.decode x)=true := by
  unfold PrintedPublicMatrixLayout.check
  simp only [decide_eq_true_eq]
  refine ⟨I.decode_sub x,?_⟩
  intro c hc
  by_cases live : c ∈ I.live
  · obtain ⟨j,hj⟩ := List.mem_iff_get.mp live
    rw [I.decode_sum x c]
    simpa only [binary,columnID,fromList,Function.Embedding.coeFn_mk,hj] using zero j
  · apply sum_eq_zero
    intro r hr
    by_contra nz
    exact live (I.mem_live.mpr ⟨hc,r,I.decode_sub x hr,nz⟩)

theorem parity_bit {r : Row} (hr : r ∈ I.ledger.retained) :
    (if (extraFromLog I.extra).isPrivate r then (1:ZMod 2) else 0) =
      if r ∈ privateRows L then 1 else 0 := by
  rw [←I.retained_eq,List.mem_toFinset] at hr
  cases r with
  | inl i =>
    have privateID : Sum.inl i ∈ (privateRows (Aux:=Aux) L) :=
      mem_map.mpr ⟨i,private_mem.mp hr,rfl⟩
    simp only [extraFromLog,if_true,if_pos privateID]
  | inr j =>
    have no : Sum.inr j ∉ (privateRows (Aux:=Aux) L) := by simp [privateRows]
    simp only [extraFromLog,Bool.false_eq_true,if_false,if_neg no]

end Input

end Matrix

section Output
namespace Input
variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {F B Payload Result Aux : Type*} {K Atom Probe : F → Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {n : ℕ} {L : Log (NormRep u v) Payload Result n}
variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

theorem mark_checked (x : I.Rows → ZMod 2) (zero : ∀ j,∑ i : I.Rows,x i * I.binary i j=0)
    (mark : I.Rows) (privateID : I.rowID mark ∈ privateRows L) (marked : x mark=1) :
    checkSelection I.ledger (I.decode x) (privateRows L) (I.rowID mark)=true := by
  obtain ⟨ok,par⟩ := PrintedPublicMatrixLayout.projection I.ledger (extraFromLog I.extra) _ (I.verify x zero)
  unfold checkSelection
  simp only [decide_eq_true_eq]
  have hmark : I.rowID mark ∈ selectedPrivate (I.decode x) (privateRows L) := by
    simp only [selectedPrivate,mem_filter]
    exact ⟨(I.row_selected x mark).mpr marked,privateID⟩
  refine ⟨ok,hmark,?_⟩
  calc
    _ = ∑ r∈I.decode x,if (extraFromLog I.extra).isPrivate r then (1:ZMod 2) else 0 := by
      apply sum_congr rfl
      intro r hr
      have same := (I.parity_bit (I.decode_sub x hr)).symm
      by_cases hp : r ∈ privateRows L
      · simpa only [if_pos hp] using same
      · simpa only [if_neg hp] using same
    _ = 0 := par

/-- The exact verifier returns an observed ledger certificate on any
binary vector with zero image and a nonzero private mark. -/
def output (x : I.Rows → ZMod 2) (zero : ∀ j,∑ i : I.Rows,x i * I.binary i j=0)
    (mark : I.Rows) (privateID : I.rowID mark ∈ privateRows L) (marked : x mark=1)
    (setup : ∀ f∈I.ledger.fields,Prepared (I.ledger.field f))
    (usable : ∀ f∈I.ledger.fields,SignedCertificates.Usable (I.ledger.field f).beta
      (I.ledger.field f).f (I.ledger.field f).A (I.ledger.field f).keep (I.ledger.field f).probes)
    (endpoint : ∀ i ∈ L.retainedIDs,∃ obs : NormRep u v,(i,obs) ∈ L.observations ∧
      (I.ledger.value (Sum.inl i) : A u v)=obs.norm)
    (pivot : ∀ i ∈ I.pivots,(I.ledger.value (Sum.inr i) : A u v)=1) :
    ObservedOutput (FieldIndex:=F) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L := by
  refine ⟨I.ledger,I.decode x,I.rowID mark,I.mark_checked x zero mark privateID marked,setup,usable,?_,?_⟩
  · intro i
    have hi := i.property
    simp only [selectedPrivate,mem_filter] at hi
    have pair : ∃ j ∈ L.retainedIDs,Sum.inl j = i.val := mem_map.mp hi.2
    have recover : Sum.inl (taggedSource L (I.decode x) i) = i.val :=
      pair.choose_spec.2
    obtain ⟨j,mem,tag⟩ := pair
    have equal := Sum.inl.inj (recover.trans tag.symm)
    obtain ⟨obs,seen,norm⟩ := endpoint j mem
    exact ⟨obs,equal.symm ▸ seen,by rw [←tag];exact norm⟩
  · intro r row no
    have hr := I.decode_sub x row
    rw [←I.retained_eq,List.mem_toFinset] at hr
    cases r with
    | inl j => exact (no (mem_map.mpr ⟨j,private_mem.mp hr,rfl⟩)).elim
    | inr j => exact pivot j (auxiliary_mem.mp hr)

end Input
end Output
end RetainedMatrixCompact

#print axioms RetainedMatrixCompact.Input.mark_checked
#print axioms RetainedMatrixCompact.Input.output
