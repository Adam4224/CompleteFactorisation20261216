module

public import RetainedMatrixCompact
public import SparseParityRuns

@[expose] public section

/-! Astra 6.2. Build the matrix from the encountered keyed contributions
of each retained row, including multiplicities and exact cancellations.
The original matrix and solver use the same live, materialized columns. -/
noncomputable section
namespace RetainedSparseAssembly
open Finset KalaiAdaptiveTranscript PublicDependencyLedger PrintedPublicMatrixLayout
open RetainedMatrixCompact SparseParityRuns
open scoped Classical BigOperators
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

variable {N n : ℕ} {Obs Payload Result F B Aux : Type*} {K Atom Probe : F→Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {L : Log Obs Payload Result n}
local notation "Column" => PrintedPublicMatrixLayout.Key F B Probe
local notation "Row" => Sum (Fin n) Aux

def literalWeight (c : Column) (entries : List (SparseParityRuns.Entry Column)) : ZMod 2 :=
  (entries.map fun e=>if e.1=c then e.2 else 0).sum

private theorem weight_eq (code : Column→ℕ) (inj : Function.Injective code) (c : Column)
    (entries : List (SparseParityRuns.Entry Column)) :
    weight code c entries=literalWeight c entries := by
  have test (e : SparseParityRuns.Entry Column) : code e.1=code c ↔ e.1=c :=
    ⟨fun eq=>inj eq,congrArg code⟩
  induction entries with
  | nil => rfl
  | cons e es ih =>
    have step : (if code e.1=code c then e.2 else 0) = if e.1=c then e.2 else 0 := by
      by_cases h : e.1=c
      · simp only [if_pos h,if_pos ((test e).mpr h)]
      · simp only [if_neg h,if_neg (fun eq=>h ((test e).mp eq))]
    simp only [weight,literalWeight,List.map_cons,List.sum_cons] at ih ⊢
    rw [step,ih]

/-- Raw per-row entries with weights in the actual binary field. No
support of a finite set of all possible rows is computed by the solver. -/
structure Data (L : Log Obs Payload Result n) where
  ledger : Ledger N F Row B K Atom Probe
  extra : Extra F Row
  pivots : List Aux
  pivotsNodup : pivots.Nodup
  privateNodup : (L.retained.map Prod.fst).Nodup
  retained_eq : (rowList L pivots).toFinset=ledger.retained
  code : Column→ℕ
  injective : Function.Injective code
  emit : Row→List (SparseParityRuns.Entry Column)
  listed : ∀ r∈ledger.retained,∀ e∈emit r,e.1∈keys ledger (extraFromLog extra)
  value : ∀ r∈ledger.retained,∀ c∈keys ledger (extraFromLog extra),
    literalWeight c (emit r)=bit ledger (extraFromLog extra) r c

namespace Data
variable (D : Data (N:=N) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

def rowFlags (r : Row) : List Column := flags D.code (D.emit r)

theorem rowFlags_spec {r : Row} (ret : r∈D.ledger.retained) (c : Column) :
    c∈D.rowFlags r ↔ c∈keys D.ledger (extraFromLog D.extra) ∧ bit D.ledger (extraFromLog D.extra) r c≠0 := by
  rw [rowFlags,mem_flags D.code D.injective,weight_eq D.code D.injective]
  by_cases h : c∈keys D.ledger (extraFromLog D.extra)
  · rw [D.value r ret c h]
    exact ⟨fun nz=>⟨h,nz⟩,And.right⟩
  · simp only [h,false_and,iff_false,not_not]
    have zero : ∀ e∈D.emit r,e.1≠c := fun e he eq=>h (eq ▸ D.listed r ret e he)
    unfold literalWeight
    have empty : (List.map (fun e=>if e.1=c then e.2 else 0) (D.emit r)) =
        (D.emit r).map (fun _=>(0:ZMod 2)) := by
      apply List.map_congr_left
      intro e he
      exact if_neg (zero e he)
    rw [empty]
    simp

def rawRows : List Row := rowList L D.pivots

def flagTable : List (List Column) := D.rawRows.map D.rowFlags

def liveKeys : List Column := SparseOrderedColumns.ordered D.code D.flagTable.flatten

theorem liveKeys_spec (c : Column) :
    c∈D.liveKeys ↔ c∈keys D.ledger (extraFromLog D.extra) ∧
      ∃ r∈D.ledger.retained,bit D.ledger (extraFromLog D.extra) r c≠0 := by
  rw [liveKeys,SparseOrderedColumns.mem_ordered D.code D.injective]
  simp only [flagTable,List.mem_flatten,List.mem_map]
  constructor
  · rintro ⟨ks,⟨r,hr,rfl⟩,selected⟩
    have present : r∈D.ledger.retained := D.retained_eq ▸ List.mem_toFinset.mpr hr
    have cert := (rowFlags_spec D present c).mp selected
    exact ⟨cert.1,r,present,cert.2⟩
  · rintro ⟨hc,r,hr,hb⟩
    exact ⟨D.rowFlags r,⟨r,List.mem_toFinset.mp (D.retained_eq.symm ▸ hr),rfl⟩,
      (rowFlags_spec D hr c).mpr ⟨hc,hb⟩⟩

def compact : Input (N:=N) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L :=
  ⟨D.ledger,D.extra,D.pivots,D.pivotsNodup,D.privateNodup,D.retained_eq,D.liveKeys,
    SparseOrderedColumns.nodup_ordered D.code D.flagTable.flatten,D.liveKeys_spec⟩

abbrev Ranks := D.compact.Rows
abbrev Columns := D.compact.Columns

def columnCodes : D.Columns→ℕ :=
  let a := (D.liveKeys.map D.code).toArray
  fun i=>a[i.val]'(by
    simpa only [a,List.size_toArray,List.length_map] using! i.isLt)

theorem columnCodes_eq (i : D.Columns) :
    D.columnCodes i = D.code (D.compact.columnID i) := by
  simp only [columnCodes,List.getElem_toArray,List.getElem_map]
  rfl

theorem columnCodes_strict : StrictMono D.columnCodes := by
  intro i j h
  simp only [columnCodes_eq]
  exact SparseOrderedColumns.ordered_strict D.code D.flagTable.flatten h

def lookup : Column→Option D.Columns :=
  let codes := D.columnCodes
  fun c=>SparseOrderedColumns.lookup codes (D.code c)

theorem lookup_exact (j : D.Columns) :
    D.lookup (D.compact.columnID j)=some j := by
  unfold lookup
  rw [←D.columnCodes_eq j]
  exact SparseOrderedColumns.lookup_exact _ D.columnCodes_strict j

theorem lookup_sound {c : Column} {j : D.Columns} (hit : D.lookup c=some j) :
    D.compact.columnID j=c := by
  apply D.injective
  rw [←D.columnCodes_eq j]
  exact SparseOrderedColumns.lookup_sound D.columnCodes _ hit

def rowCodes : D.Ranks→List D.Columns :=
  let table := D.flagTable.toArray
  let lookup := D.lookup
  SparsePrintedIteration.buffer (Equiv.refl _) (fun i=>
    (table[i.val]'(by simpa only [table,List.size_toArray,flagTable,List.length_map] using! i.isLt)).filterMap lookup)

theorem rowCodes_eq (i : D.Ranks) :
    D.rowCodes i=(D.rowFlags (D.compact.rowID i)).filterMap D.lookup := by
  simp only [rowCodes,SparsePrintedIteration.buffer_eq,flagTable,List.getElem_toArray,List.getElem_map]
  rfl

theorem rowCodes_unique (i : D.Ranks) : (D.rowCodes i).Nodup := by
  rw [rowCodes_eq]
  apply (flags_nodup D.code _).filterMap
  intro a b j ha hb
  have ma : D.lookup a=some j := by simpa only [Option.mem_def] using ha
  have mb : D.lookup b=some j := by simpa only [Option.mem_def] using hb
  exact (D.lookup_sound ma).symm.trans (D.lookup_sound mb)

private theorem columnPresent (j : D.Columns) : D.compact.columnID j∈D.compact.live :=
  fromList_mem D.compact.liveNodup j

theorem rowCodes_support (i : D.Ranks) (j : D.Columns) :
    j∈D.rowCodes i ↔ D.compact.binary i j=1 := by
  have cd : D.compact.columnID j∈keys D.ledger (extraFromLog D.extra) :=
    (D.compact.mem_live.mp (D.columnPresent j)).1
  have rd := D.compact.rowID_mem i
  have high : j∈D.rowCodes i ↔ D.compact.columnID j∈D.rowFlags (D.compact.rowID i) := by
    rw [rowCodes_eq,List.mem_filterMap]
    constructor
    · rintro ⟨c,mem,hit⟩
      exact (D.lookup_sound hit).symm ▸ mem
    · intro mem
      exact ⟨_,mem,D.lookup_exact j⟩
  rw [high,rowFlags_spec D rd,show D.compact.binary i j =
    bit D.ledger (extraFromLog D.extra) (D.compact.rowID i) (D.compact.columnID j) from rfl]
  simp only [cd,true_and]
  constructor
  · intro nz
    have small := ZMod.val_lt (bit D.ledger (extraFromLog D.extra) (D.compact.rowID i) (D.compact.columnID j))
    have nonzero : (bit D.ledger (extraFromLog D.extra) (D.compact.rowID i) (D.compact.columnID j)).val≠0 := fun h=>
      nz (ZMod.val_injective 2 (by simpa using h))
    exact ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; exact (show
      (bit D.ledger (extraFromLog D.extra) (D.compact.rowID i) (D.compact.columnID j)).val=1 by omega))
  · intro h
    exact fun bad=>zero_ne_one (bad.symm.trans h)

/-- The charged input used by the solver. Both lists read only compact
indices. The transpose is formed by visiting each actual entry once. -/
def pattern : SparsePrintedIteration.Pattern D.compact.binary :=
  let rows := D.rowCodes
  let cols := SparseSupportTranspose.columns rows
  { rowOrder := finCongr (Fintype.card_fin _).symm
    colOrder := finCongr (Fintype.card_fin _).symm
    row := rows
    col := cols.get
    rowDistinct := D.rowCodes_unique
    colDistinct := SparseSupportTranspose.column_nodup rows D.rowCodes_unique
    rowSupport := D.rowCodes_support
    colSupport := fun i j=>(SparseSupportTranspose.column_member rows D.rowCodes_unique i j).trans (D.rowCodes_support i j) }

end Data
end RetainedSparseAssembly
#print axioms RetainedSparseAssembly.Data.pattern
