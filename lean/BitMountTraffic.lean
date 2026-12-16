module

public import BitMountCompact
public import BitSparsePublic

@[expose] public section

/-! Astra 6.2. Bound the dictionary and both orientations by the number
of reached entries. Empty rows and duplicate occurrences are included. -/
namespace BitMountTraffic
open LatePublicSparseErasure (keys supports)
open SparseSequentialProducts (edges)
set_option autoImplicit false

theorem read_row {α : Type} (xs : List (List α)) (i : Fin xs.length) :
    BitMountForward.row xs.toArray i.val=xs.get i := by
  have inside : i.val<xs.toArray.size := by simpa only [List.size_toArray] using i.isLt
  rw [BitMountForward.row,getElem?_pos xs.toArray i.val inside,Option.getD_some]
  rw [List.getElem_toArray, List.get_eq_getElem]

theorem visits {α : Type} (xs : List (List α)) :
    BitMountForward.visits xs.toArray xs.length=xs.flatten.length := by
  simp only [BitMountForward.visits,read_row]
  rw [← List.ofFn_eq_map, List.length_flatten]
  change (List.ofFn (List.length ∘ xs.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem key_count {α : Type} (f : α→ℕ) (xs : List (List α)) :
    (keys f xs).length≤xs.flatten.length :=
  (List.destutter_sublist _ _).length_le.trans_eq (List.length_mergeSort _)

theorem edge_count {α : Type} (f : α→ℕ) (xs : List (List α)) :
    (edges (supports f xs xs.length)).length≤xs.flatten.length := by
  rw [BitSparsePublic.edges_length_sum,←visits xs,BitMountForward.visits,
      ←List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i _
  exact List.length_filterMap_le _ _

end BitMountTraffic
set_option linter.hashCommand false in
#print axioms BitMountTraffic.edge_count
