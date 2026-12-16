module

public import SparseSequentialJoin
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Astra 6.2. Sequential sparse matvec on the actual compact support
lists used in the marked solver, in both orientations. -/
namespace SparseSequentialProducts
open SparseSequentialJoin
open scoped Classical

variable {V : Type*} {m n : ℕ}

def coordinates (v : Fin n→V) : List (ℕ×V) :=
  (List.finRange n).map (fun j=>(j.val,v j))

theorem coordinates_ordered (v : Fin n→V) : Ordered (coordinates v) := by
  have sorted : ((List.finRange n).map Fin.val).Pairwise (·≤·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    exact hij.le
  exact List.Pairwise.map _ (fun _ _ h=>h) (List.pairwise_map.mp sorted)

private theorem lookup_value (l : List (ℕ×V)) (j : ℕ) (v : V)
    (present : (j,v)∈l) (unique : ∀ a∈l,a.1=j→a.2=v) : lookup j l=some v := by
  induction l with
  | nil => simp at present
  | cons h tl ih =>
    by_cases eq : h.1=j
    · simp only [lookup,if_pos eq.symm,unique h (List.mem_cons_self) eq]
    · have there : (j,v)∈tl := by
        rcases List.mem_cons.mp present with no|yes
        · exact False.elim (eq (congrArg Prod.fst no).symm)
        · exact yes
      rw [lookup,if_neg (fun h=>eq h.symm)]
      exact ih there (fun a mem=>unique a (List.mem_cons_of_mem _ mem))

theorem coordinates_lookup (v : Fin n→V) (j : Fin n) :
    lookup j.val (coordinates v)=some (v j) := by
  apply lookup_value
  · exact List.mem_map_of_mem (f := fun i : Fin n=>(i.val,v i)) (List.mem_finRange j)
  · intro a mem eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact congrArg v (Fin.ext eq)

def rowEdges (i : Fin m) (cols : List (Fin n)) : List (ℕ×ℕ) :=
  cols.map (fun j=>(j.val,i.val))

def edges (support : Fin m→List (Fin n)) : List (ℕ×ℕ) :=
  (List.finRange m).flatMap (fun i=>rowEdges i (support i))

theorem row_attach (i : Fin m) (cols : List (Fin n)) (v : Fin n→V) :
    attach (rowEdges i cols) (coordinates v)=cols.map (fun j=>(i.val,v j)) := by
  induction cols with
  | nil => rfl
  | cons j cols ih =>
    simp only [rowEdges,List.map_cons,attach] at ih ⊢
    simp only [List.filterMap_cons,coordinates_lookup]
    change (i.val,v j)::_=(i.val,v j)::_
    rw [ih]

theorem edges_length (support : Fin m→List (Fin n)) :
    (edges support).length=((List.finRange m).map fun i=>(support i).length).sum := by
  unfold edges
  induction (List.finRange m) with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp only [rowEdges,List.map_cons,List.length_map,List.sum_cons]

theorem edges_bound (support : Fin m→List (Fin n)) : ∀ e∈edges support,e.2<m := by
  intro e mem
  unfold edges at mem
  obtain ⟨i,_,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp here
  exact i.isLt

theorem coordinates_length (v : Fin n→V) : (coordinates v).length=n := by
  simp [coordinates]

theorem coordinates_get (v : Fin n→V) (i : ℕ) (hi : i<(coordinates v).length) :
    (coordinates v).get ⟨i,hi⟩=(i,v ⟨i,coordinates_length v ▸ hi⟩) := by
  unfold coordinates
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]

section Add
variable [AddCommMonoid V]

private theorem attached_append (a b : List (ℕ×ℕ)) (xs : List (ℕ×V)) (i : ℕ) :
    weight i (attach (a++b) xs)=weight i (attach a xs)+weight i (attach b xs) := by
  simp only [attach,weight,List.filterMap_append,List.map_append,List.sum_append]

private theorem row_weight (i j : Fin m) (cols : List (Fin n)) (v : Fin n→V) :
    weight i.val (attach (rowEdges j cols) (coordinates v)) =
      if i=j then (cols.map v).sum else 0 := by
  rw [row_attach]
  simp only [weight,List.map_map,Function.comp_apply]
  by_cases eq : i=j
  · subst j
    simp [Function.comp_def]
  · have val : j.val≠i.val := fun h=>eq (Fin.ext h.symm)
    simp [eq,val,Function.comp_def]

private theorem total_weight (support : Fin m→List (Fin n)) (v : Fin n→V) (i : Fin m)
    (ids : List (Fin m)) (unique : ids.Nodup) :
    weight i.val (attach (ids.flatMap (fun j=>rowEdges j (support j))) (coordinates v)) =
      if i∈ids then ((support i).map v).sum else 0 := by
  induction ids with
  | nil => simp [attach,weight]
  | cons j ids ih =>
    have nd := List.nodup_cons.mp unique
    simp only [List.flatMap_cons,attached_append,row_weight,ih nd.2]
    by_cases e : i=j
    · subst j
      simp [nd.1]
    · simp [e]

theorem apply_point (support : Fin m→List (Fin n)) (v : Fin n→V) (i : Fin m) :
    weight i.val (summed (edges support) (coordinates v))=((support i).map v).sum := by
  rw [summed_weight _ _ (coordinates_ordered v),edges,total_weight _ _ _ _ (List.nodup_finRange _)]
  rw [if_pos (List.mem_finRange i)]

theorem dense_coordinates {es : List (ℕ×ℕ)} (out : ℕ) (xs : List (ℕ×V))
    (ordered : Ordered xs) (bounded : ∀ e∈es,e.2<out) :
    dense out es xs=coordinates (fun i : Fin out=>weight i.val (attach es xs)) := by
  let l := dense out es xs
  have keys : l.map Prod.fst=List.range out := dense_keys out es xs ordered bounded
  have len : l.length=out := by
    have h := congrArg List.length keys
    simpa only [List.length_range,List.length_map] using h
  have nd : (l.map Prod.fst).Nodup := by rw [keys]; exact List.nodup_range
  apply List.ext_get (len.trans (coordinates_length _).symm)
  intro i hi ht
  rw [coordinates_get]
  let pair := l.get ⟨i,hi⟩
  have index : pair.1=i := by
    have h := congrArg (fun w : List ℕ=>w[i]?) keys
    change (l.map Prod.fst)[i]? = (List.range out)[i]? at h
    have ins : i<(List.range out).length := by rw [List.length_range,←len]; exact hi
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem ins,
      List.getElem_range] at h
    exact Option.some.inj h
  have wt := weight_present l nd (List.get_mem l ⟨i,hi⟩)
  change weight pair.1 l=pair.2 at wt
  rw [index,dense_weight _ _ _ ordered] at wt
  exact Prod.ext index wt.symm

theorem apply_dense (support : Fin m→List (Fin n)) (v : Fin n→V) :
    dense m (edges support) (coordinates v)=coordinates (fun i=>((support i).map v).sum) := by
  rw [dense_coordinates m _ (coordinates_ordered v) (edges_bound support)]
  apply congrArg coordinates
  funext i
  rw [edges,total_weight _ _ _ _ (List.nodup_finRange _),if_pos (List.mem_finRange i)]

end Add

open SparsePrintedIteration
variable {R C F : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Field F] [Algebra (ZMod 2) F]
variable {A : Matrix R C (ZMod 2)} (P : Pattern A)

def forwardEdges : List (ℕ×ℕ) :=
  edges (fun i=>(P.row (P.rowOrder.symm i)).map P.colOrder)

def backwardEdges : List (ℕ×ℕ) :=
  edges (fun j=>(P.col (P.colOrder.symm j)).map P.rowOrder)

theorem actual_forward (v : C→F) (i : Fin (Fintype.card R)) :
    weight i.val (summed (forwardEdges P) (coordinates (v ∘ P.colOrder.symm)))=
      P.forward v (P.rowOrder.symm i) := by
  rw [forwardEdges,apply_point]
  simp only [Pattern.forward,List.map_map,Function.comp_def,Equiv.symm_apply_apply]

theorem actual_backward (v : R→F) (i : Fin (Fintype.card C)) :
    weight i.val (summed (backwardEdges P) (coordinates (v ∘ P.rowOrder.symm)))=
      P.backward v (P.colOrder.symm i) := by
  rw [backwardEdges,apply_point]
  simp only [Pattern.backward,List.map_map,Function.comp_def,Equiv.symm_apply_apply]

theorem actual_dense_forward (v : C→F) :
    dense (Fintype.card R) (forwardEdges P) (coordinates (v ∘ P.colOrder.symm)) =
      coordinates (P.forward v ∘ P.rowOrder.symm) := by
  rw [forwardEdges,apply_dense]
  simp only [Pattern.forward,List.map_map,Function.comp_def,Equiv.symm_apply_apply]

theorem actual_dense_backward (v : R→F) :
    dense (Fintype.card C) (backwardEdges P) (coordinates (v ∘ P.rowOrder.symm)) =
      coordinates (P.backward v ∘ P.colOrder.symm) := by
  rw [backwardEdges,apply_dense]
  simp only [Pattern.backward,List.map_map,Function.comp_def,Equiv.symm_apply_apply]

end SparseSequentialProducts
#print axioms SparseSequentialProducts.actual_forward
#print axioms SparseSequentialProducts.actual_backward
