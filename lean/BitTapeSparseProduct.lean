module

public import BitTapeSparseCode

@[expose] public section

/-! Correctness and exact multiplicities for an incidence product. Keys may
repeat within a row or across rows. A final zero contribution for each
destination retains even rows with no occurrences. -/
namespace BitTape.Sparse

open SparseSequentialJoin SparseSequentialProducts
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed keyed_length multiply multiply_value)
variable {m n w k : ℕ} {V : Type}
variable (support : Table m (List (Fin n))) (v : Table n V)

/-- The source addresses are columns. The payload at this stage is the destination row. -/
theorem edges_source : ∀ e ∈ edges support.get, e.1 < n := by
  intro e mem
  obtain ⟨i,_,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp here
  exact j.isLt

theorem ordered_bounds : ∀ e ∈ sortedEdges (edges support.get), e.1 < n ∧ e.2 < m := by
  intro e mem
  have h := List.mem_mergeSort.mp mem
  exact ⟨edges_source support e h, edges_bound support.get e h⟩

theorem keyed_bounds : ∀ t ∈ keyed v, t.1 < n := by
  intro t mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact i.isLt

theorem prepare (fit : n ≤ 2^w) :
    radix w (edges support.get) = sortedEdges (edges support.get) :=
  radix_eq_mergeSort (fun e h => (edges_source support e h).trans_le fit)

theorem prepare_payloads (fit : n ≤ 2^w) :
    radix w (payloads (fun i => low i w) (edges support.get)) =
      payloads (fun i => low i w) (sortedEdges (edges support.get)) := by
  rw [← payloads_radix, prepare support fit]

def occurrences : List (ℕ × V) :=
  (List.finRange m).flatMap (fun i => (support.get i).map (fun j => (i.val,v.get j)))

/-- Covers every occurrence separately. The order here is the original row order. -/
theorem attached :
    attach (edges support.get) (keyed v) = occurrences support v := by
  unfold occurrences edges keyed
  induction List.finRange m with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,←ih,←row_attach]
    exact List.filterMap_append

theorem stream_occurrences :
    (stream (edges support.get) (keyed v)).Perm (occurrences support v) := by
  rw [←attached]
  exact stream_perm _ _ (coordinates_ordered v.get)

theorem length_stream :
    (stream (edges support.get) (keyed v)).length = (edges support.get).length := by
  rw [(stream_occurrences support v).length_eq]
  unfold occurrences edges
  induction List.finRange m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons,List.length_append,rowEdges,List.length_map,ih]

theorem stream_bounds : ∀ e ∈ stream (edges support.get) (keyed v), e.1 < m := by
  intro e mem
  have h := (stream_occurrences support v).subset mem
  obtain ⟨i,_,here⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp here
  exact i.isLt

section Add
variable [AddCommMonoid V]

def zeros (m : ℕ) : List (ℕ × V) := (List.range m).map (fun i => (i,0))

def contributions : List (ℕ × V) :=
  stream (edges support.get) (keyed v) ++ zeros m

theorem length_contributions :
    (contributions support v).length = (edges support.get).length + m := by
  simp only [contributions,List.length_append,length_stream,zeros,List.length_map,List.length_range]

theorem contributions_bounds : ∀ e ∈ contributions support v, e.1 < m := by
  intro e mem
  rcases List.mem_append.mp mem with h|h
  · exact stream_bounds support v e h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact List.mem_range.mp hi

theorem sorted_contributions (fit : m ≤ 2^w) :
    Ordered (radix w (contributions support v)) :=
  radix_pairwise (fun e h => (contributions_bounds support v e h).trans_le fit)

theorem combine_radix (fit : m ≤ 2^w) :
    combine (radix w (contributions support v)) = keyed (multiply support v).1 := by
  rw [radix_eq_mergeSort (fun e h => (contributions_bounds support v e h).trans_le fit),
    multiply_value]
  rfl

def preparedProduct (w m : ℕ) (es : List (ℕ × ℕ)) (xs : List (ℕ × V)) : List (ℕ × V) :=
  combine (radix w (merge (es.length+xs.length) es xs ++ zeros m))

theorem preparedProduct_eq (fit : m ≤ 2^w) :
    preparedProduct w m (sortedEdges (edges support.get)) (keyed v) =
      keyed (multiply support v).1 := combine_radix support v fit

end Add

end BitTape.Sparse
#print axioms BitTape.Sparse.combine_radix
#print axioms BitTape.Sparse.stream_occurrences
