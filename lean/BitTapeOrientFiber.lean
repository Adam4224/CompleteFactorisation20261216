module

public import BitTapeSparseProduct

@[expose] public section

/-! Exact order of transposition. In the stable sort every fixed
column sees the occurrences in increasing row order. No ordering
of each row's original column labels is required. -/
namespace BitTape.Orient
set_option autoImplicit false
set_option maxRecDepth 4096

open SparseSequentialJoin (Ordered sortedEdges)
open SparseSequentialProducts (edges rowEdges)
open SparseSupportTranspose (Table columns column_get)
variable {m n w : ℕ}
abbrev Edge := ℕ × ℕ

private theorem flat_eq {A B : Type} {xs : List A} {f g : A → List B}
    (h : ∀ a∈xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h a List.mem_cons_self,
      ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))]

private theorem front (k : ℕ) (es : List Edge) (ord : Ordered es)
    (small : ∀ e∈es, k≤e.1) :
    es.filter (fun e => e.1 == k) ++ es.filter (fun e => !(e.1 == k)) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h,s⟩ := List.pairwise_cons.mp ord
    by_cases eq : e.1=k
    · have next := ih s (fun y hy=>small y (List.mem_cons_of_mem _ hy))
      simp only [List.filter_cons,eq,beq_self_eq_true,ite_true,Bool.not_true,
        Bool.false_eq_true,ite_false,List.cons_append,next]
    · have lt := lt_of_le_of_ne (small e List.mem_cons_self) (Ne.symm eq)
      have no : ∀ y∈e::es, y.1≠k := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact eq
        · exact (lt.trans_le (h y m)).ne'
      rw [List.filter_eq_nil_iff.mpr (fun y hy=>by simp [no y hy]),
        List.filter_eq_self.mpr (fun y hy=>by simp [no y hy]),List.nil_append]

private theorem pieces (ks : List ℕ) (es : List Edge) (sorted : ks.Pairwise (· < ·))
    (ord : Ordered es) (cover : ∀ e∈es, e.1∈ks) :
    ks.flatMap (fun k=>es.filter (fun e=>e.1 == k)) = es := by
  induction ks generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es => exact False.elim (List.not_mem_nil (cover e List.mem_cons_self))
  | cons k ks ih =>
    obtain ⟨h,s⟩ := List.pairwise_cons.mp sorted
    have sub := ih (es.filter (fun e=>!(e.1 == k))) s (ord.filter _) (by
      intro e he
      obtain ⟨mem,neq⟩ := List.mem_filter.mp he
      exact (List.mem_cons.mp (cover e mem)).resolve_left (by simpa using neq))
    have keep : ∀ t∈ks, (es.filter (fun e=>!(e.1 == k))).filter (fun e=>e.1 == t) =
        es.filter (fun e=>e.1 == t) := by
      intro t ht
      rw [List.filter_filter]
      congr 1
      funext e
      by_cases he : e.1=t
      · simp [he,(h t ht).ne']
      · simp [he]
    rw [List.flatMap_cons,←flat_eq keep,sub]
    apply front k es ord
    intro e he
    rcases List.mem_cons.mp (cover e he) with eq|mem
    · exact eq.ge
    · exact (h _ mem).le

theorem split_edges (support : Table m (List (Fin n))) (fit : n≤2^w) :
    (List.finRange n).flatMap (fun j=>(edges support.get).filter (fun e=>e.1 == j.val)) =
      sortedEdges (edges support.get) := by
  have sorted : ((List.finRange n).map Fin.val).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_map,List.getElem_finRange,Fin.val_cast]
    exact hij
  have ord := SparseSequentialJoin.ordered_edges (edges support.get)
  have decomp := pieces _ _ sorted ord (by
    intro e he
    exact List.mem_map.mpr ⟨⟨e.1,(Sparse.ordered_bounds support e he).1⟩,List.mem_finRange _,rfl⟩)
  rw [List.flatMap_map] at decomp
  refine Eq.trans ?_ decomp
  apply flat_eq
  intro t _
  rw [←Sparse.prepare support fit,radix_filter]

private theorem fixed_row (i : Fin m) (j : Fin n) (cols : List (Fin n)) (nd : cols.Nodup) :
    ((rowEdges i cols).filter (fun e=>e.1 == j.val)).map Prod.swap =
      if j∈cols then [(i.val,j.val)] else [] := by
  induction cols with
  | nil => simp [rowEdges]
  | cons t cols ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have h := ih rest
    change (((t.val,i.val)::rowEdges i cols).filter _).map _ = _
    by_cases eq : t=j
    · subst t
      simp only [List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,h,
        ite_eq_right fresh,List.mem_cons,true_or]
      rfl
    · have ne : t.val ≠ j.val := fun a => eq (Fin.ext a)
      simp only [List.filter_cons,beq_iff_eq,ne,ite_false,h,List.mem_cons,Ne.symm eq,false_or]

theorem swap_fiber (support : Table m (List (Fin n))) (nd : ∀ i,(support.get i).Nodup)
    (j : Fin n) :
    ((edges support.get).filter (fun e=>e.1 == j.val)).map Prod.swap =
      rowEdges j ((columns support.get).get j) := by
  rw [column_get support.get nd]
  unfold edges
  induction List.finRange m with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.filter_append,List.map_append,fixed_row i j _ (nd i),ih]
    by_cases h : j∈support.get i <;> simp [rowEdges,h]

theorem swapped (support : Table m (List (Fin n))) (fit : n≤2^w)
    (nd : ∀ i,(support.get i).Nodup) :
    (sortedEdges (edges support.get)).map Prod.swap = edges (columns support.get).get := by
  rw [←split_edges support fit,List.map_flatMap]
  exact flat_eq (fun j _=>swap_fiber support nd j)

end BitTape.Orient
#print axioms BitTape.Orient.swapped
