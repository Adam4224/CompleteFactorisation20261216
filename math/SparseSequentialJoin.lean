module

public import SparseOrderedColumns

@[expose] public section

/-! Astra 6.2. Sequential sparse matrix application. A merge consumes
the sorted edge and coordinate tapes, then sorts the emitted contributions
by output index and combines each equal-key run. -/
namespace SparseSequentialJoin
open scoped Classical

variable {V : Type*}

def lookup (i : ℕ) : List (ℕ×V)→Option V
  | [] => none
  | (j,v)::xs => if i=j then some v else lookup i xs

def attach (edges : List (ℕ×ℕ)) (xs : List (ℕ×V)) : List (ℕ×V) :=
  edges.filterMap (fun edge=>(lookup edge.1 xs).map (fun v=>(edge.2,v)))

def merge : ℕ→List (ℕ×ℕ)→List (ℕ×V)→List (ℕ×V)
  | 0,_,_ => []
  | _+1,[],_ => []
  | _+1,_,[] => []
  | n+1,e::es,x::xs =>
    if e.1<x.1 then merge n es (x::xs) else
    if x.1<e.1 then merge n (e::es) xs else
      (e.2,x.2)::merge n es (x::xs)

abbrev Ordered (xs : List (ℕ×V)) : Prop :=
  xs.Pairwise (fun a b=>a.1≤b.1)

private theorem lookup_none (i : ℕ) (xs : List (ℕ×V)) (fresh : ∀ x∈xs, i < x.1) :
    lookup i xs=none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have earlier := fresh x (List.mem_cons_self)
    rw [lookup,if_neg earlier.ne,ih]
    exact fun x mem=>fresh x (List.mem_cons_of_mem _ mem)

private theorem attach_drop (edges : List (ℕ×ℕ)) (x : ℕ×V) (xs : List (ℕ×V))
    (earlier : ∀ e∈edges,x.1<e.1) :
    attach edges (x::xs)=attach edges xs := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have lo := earlier e (List.mem_cons_self)
    have lookupEq : lookup e.1 (x::xs)=lookup e.1 xs := by
      simp only [lookup,if_neg lo.ne.symm]
    have rest := ih (fun e mem=>earlier e (List.mem_cons_of_mem _ mem))
    simp only [attach] at rest ⊢
    simp only [List.filterMap_cons,lookupEq]
    cases he : lookup e.1 xs <;> simp [he,rest]

private theorem attach_nil (edges : List (ℕ×ℕ)) : attach edges ([] : List (ℕ×V))=[] := by
  induction edges with
  | nil => rfl
  | cons _ es ih =>
    change attach es ([] : List (ℕ×V))=[]
    exact ih

theorem merge_correct (fuel : ℕ) (edges : List (ℕ×ℕ)) (xs : List (ℕ×V))
    (sortedEdges : Ordered edges) (sortedValues : Ordered xs)
    (room : edges.length+xs.length≤fuel) :
    merge fuel edges xs=attach edges xs := by
  induction fuel generalizing edges xs with
  | zero =>
    have empty : edges.length=0 := by omega
    rw [List.length_eq_zero_iff.mp empty]
    rfl
  | succ fuel ih =>
    cases edges with
    | nil => cases xs <;> rfl
    | cons e es =>
      cases xs with
      | nil => simp [merge,attach_nil]
      | cons x xs =>
        have hx := List.pairwise_cons.mp sortedValues
        have he := List.pairwise_cons.mp sortedEdges
        simp only [List.length_cons] at room
        by_cases before : e.1<x.1
        · have none : lookup e.1 (x::xs)=none := by
            apply lookup_none
            intro y h
            rcases List.mem_cons.mp h with eq|rest
            · exact eq ▸ before
            · exact before.trans_le (hx.1 y rest)
          rw [merge,if_pos before,ih es (x::xs) he.2 sortedValues (by simp; omega)]
          simp only [attach,List.filterMap_cons,none]; rfl
        · by_cases after : x.1<e.1
          · rw [merge,if_neg before,if_pos after,ih (e::es) xs sortedEdges hx.2 (by simp; omega)]
            symm
            apply attach_drop
            intro y h
            rcases List.mem_cons.mp h with eq|rest
            · exact eq ▸ after
            · exact after.trans_le (he.1 y rest)
          · have eq : e.1=x.1 := by omega
            have here : lookup e.1 (x::xs)=some x.2 := by simp only [lookup,if_pos eq]
            rw [merge,if_neg before,if_neg after,ih es (x::xs) he.2 sortedValues (by simp; omega)]
            simp only [attach,List.filterMap_cons,here]; rfl

def sortedEdges (es : List (ℕ×ℕ)) : List (ℕ×ℕ) :=
  es.mergeSort (fun a b=>a.1≤b.1)

section Order
noncomputable local instance : Std.Total (fun a b : ℕ×V=>a.1≤b.1) :=
  ⟨fun a b=>le_total a.1 b.1⟩
noncomputable local instance : IsTrans (ℕ×V) (fun a b=>a.1≤b.1) :=
  ⟨fun _ _ _ h k=>h.trans k⟩

theorem ordered_edges (edges : List (ℕ×ℕ)) : Ordered (sortedEdges edges) :=
  List.pairwise_mergeSort' _ _

def stream (edges : List (ℕ×ℕ)) (xs : List (ℕ×V)) : List (ℕ×V) :=
  let es := sortedEdges edges
  merge (es.length+xs.length) es xs

theorem stream_perm (es : List (ℕ×ℕ)) (xs : List (ℕ×V)) (sorted : Ordered xs) :
    (stream es xs).Perm (attach es xs) := by
  rw [stream,merge_correct _ _ _ (ordered_edges _) sorted le_rfl]
  exact (List.mergeSort_perm es (fun a b : ℕ×ℕ=>decide (a.1≤b.1))).filterMap _

end Order

section Add
variable [AddCommMonoid V]

def combine : List (ℕ×V)→List (ℕ×V)
  | [] => []
  | p::tl =>
    match combine tl with
    | [] => [p]
    | q::next => if p.1=q.1 then ((p.1,p.2+q.2)::next) else p::q::next

def weight (i : ℕ) (xs : List (ℕ×V)) : V :=
  (xs.map (fun v=>if v.1=i then v.2 else 0)).sum

theorem combined_weight (i : ℕ) (l : List (ℕ×V)) : weight i (combine l)=weight i l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [combine]
    split
    · rename_i empty
      rw [empty] at ih
      simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at ih ⊢
      rw [←ih,add_zero]
    · rename_i q tl comp
      rw [comp] at ih
      simp only [weight,List.map_cons,List.sum_cons] at ih ⊢
      by_cases eq : a.1=q.1
      · rw [if_pos eq,←ih]
        by_cases test : q.1=i
        · simp only [List.map_cons,List.sum_cons,eq,test,if_true,add_assoc]
        · simp only [List.map_cons,List.sum_cons,eq,test,if_false,zero_add]
      · rw [if_neg eq,←ih]
        simp only [List.map_cons,List.sum_cons]

def summed (edges : List (ℕ×ℕ)) (xs : List (ℕ×V)) : List (ℕ×V) :=
  combine ((stream edges xs).mergeSort (fun a b=>a.1≤b.1))

theorem summed_weight (edges : List (ℕ×ℕ)) (xs : List (ℕ×V))
    (sorted : Ordered xs) (i : ℕ) : weight i (summed edges xs)=weight i (attach edges xs) := by
  rw [summed,combined_weight]
  unfold weight
  apply List.Perm.sum_eq
  exact ((List.mergeSort_perm (stream edges xs) (fun a b : ℕ×V=>decide (a.1≤b.1))).trans (stream_perm _ _ sorted)).map _

theorem combine_keys (xs : List (ℕ×V)) (i : ℕ) :
    i ∈ (combine xs).map Prod.fst ↔ i ∈ xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : combine xs with
    | nil =>
      have gone : i ∉ xs.map Prod.fst := by simpa [h] using ih.symm
      simp [combine,h,gone]
    | cons y ys =>
      rw [h] at ih
      by_cases same : x.1=y.1
      · simp only [combine,h,if_pos same,List.map_cons,List.mem_cons] at ih ⊢
        rw [same,←ih]
        tauto
      · simp only [combine,h,if_neg same,List.map_cons,List.mem_cons] at ih ⊢
        rw [←ih]

theorem combined_strict {l : List (ℕ×V)} (h : Ordered l) :
    (combine l).Pairwise (fun a b=>a.1<b.1) := by
  induction l with
  | nil => simp [combine]
  | cons a l ih =>
    have old := ih (List.pairwise_cons.mp h).2
    simp only [combine]
    split
    · simp
    · rename_i q tl eq
      rw [eq] at old
      have tail := List.pairwise_cons.mp old
      by_cases e : a.1=q.1
      · rw [if_pos e]
        apply List.pairwise_cons.mpr
        exact ⟨fun b hb=>e.symm ▸ tail.1 b hb,tail.2⟩
      · rw [if_neg e]
        have inQ : q.1∈l.map Prod.fst :=
          (combine_keys l q.1).mp (eq.symm ▸ List.mem_cons_self)
        obtain ⟨z,inside,tag⟩ := List.mem_map.mp inQ
        have le : a.1≤q.1 := tag ▸ (List.pairwise_cons.mp h).1 z inside
        have strict : a.1<q.1 := lt_of_le_of_ne le e
        refine List.pairwise_cons.mpr ⟨?_,old⟩
        intro b hb
        rcases List.mem_cons.mp hb with eq|inside
        · exact eq ▸ strict
        · exact strict.trans (tail.1 b inside)

/-- Append one zero contribution for each output before coalescing.
This supplies every empty coordinate in the next already-sorted vector tape. -/
def dense (n : ℕ) (edges : List (ℕ×ℕ)) (xs : List (ℕ×V)) : List (ℕ×V) :=
  combine (((stream edges xs)++ (List.range n).map (fun i=>(i,0))).mergeSort (fun a b=>a.1≤b.1))

theorem dense_sorted (n : ℕ) (edges : List (ℕ×ℕ)) (xs : List (ℕ×V)) :
    (dense n edges xs).Pairwise (fun a b=>a.1<b.1) := by
  letI : Std.Total (fun a b : ℕ×V=>a.1≤b.1) := ⟨fun a b=>le_total a.1 b.1⟩
  letI : IsTrans (ℕ×V) (fun a b=>a.1≤b.1) := ⟨fun _ _ _ h k=>h.trans k⟩
  exact combined_strict (List.pairwise_mergeSort' _ _)

theorem dense_weight (n : ℕ) (edges : List (ℕ×ℕ)) (xs : List (ℕ×V))
    (sorted : Ordered xs) (i : ℕ) : weight i (dense n edges xs)=weight i (attach edges xs) := by
  rw [dense,combined_weight]
  have same := List.mergeSort_perm ((stream edges xs)++ (List.range n).map (fun i=>(i,(0:V))))
    (fun a b : ℕ×V=>decide (a.1≤b.1))
  unfold weight
  rw [(same.map (fun x : ℕ×V=>if x.1=i then x.2 else 0)).sum_eq,List.map_append,List.sum_append]
  have null : ((List.range n).map fun j=>if j=i then (0:V) else 0).sum=0 := by simp
  simp only [List.map_map,Function.comp_def,null,add_zero]
  exact ((stream_perm edges xs sorted).map (fun x : ℕ×V=>if x.1=i then x.2 else 0)).sum_eq

theorem dense_keys (n : ℕ) (edges : List (ℕ×ℕ)) (xs : List (ℕ×V))
    (sorted : Ordered xs) (bounded : ∀ e∈edges,e.2<n) :
    (dense n edges xs).map Prod.fst=List.range n := by
  have pair := (dense_sorted n edges xs).map Prod.fst (fun _ _ h=>h)
  have nodup : ((dense n edges xs).map Prod.fst).Nodup := pair.imp (fun h=>h.ne)
  apply List.Perm.eq_of_pairwise' (r := (·≤·)) (pair.imp (fun h=>h.le)) List.pairwise_le_range
  apply (List.perm_ext_iff_of_nodup nodup List.nodup_range).mpr
  intro i
  unfold dense
  rw [combine_keys]
  have same := List.mergeSort_perm ((stream edges xs)++ (List.range n).map (fun i=>(i,(0:V))))
    (fun a b : ℕ×V=>decide (a.1≤b.1))
  rw [(same.map Prod.fst).mem_iff,List.map_append,List.mem_append]
  constructor
  · rintro (streamed|zeroed)
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp streamed
      have inh := (stream_perm edges xs sorted).mem_iff.mp hv
      obtain ⟨e,here,val⟩ := List.mem_filterMap.mp inh
      cases h : lookup e.1 xs with
      | none => simp [h] at val
      | some w =>
        have dest : e.2=v.1 := by
          simp [h] at val
          exact congrArg Prod.fst val
        rw [←eq,←dest]
        exact List.mem_range.mpr (bounded e here)
    · simpa [List.map_map,Function.comp_def] using zeroed
  · intro inrange
    right
    simpa [List.map_map,Function.comp_def] using inrange

theorem weight_present (xs : List (ℕ×V)) (nd : (xs.map Prod.fst).Nodup)
    {x : ℕ×V} (present : x∈xs) : weight x.1 xs=x.2 := by
  induction xs with
  | nil => cases present
  | cons a xs ih =>
    have h := List.nodup_cons.mp nd
    rcases List.mem_cons.mp present with eq|tail
    · subst a
      have zero : weight x.1 xs=0 := by
        unfold weight
        have terms : xs.map (fun v=>if v.1=x.1 then v.2 else 0)=xs.map (fun _=>(0:V)) := by
          apply List.map_congr_left
          intro v hv
          apply if_neg
          intro e
          exact h.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hv)
        simp [terms]
      simpa only [weight,List.map_cons,List.sum_cons,if_pos rfl,ite_true,add_zero] using congrArg (x.2+·) zero
    · have ne : a.1≠x.1 := fun eq=>h.1 (eq.symm ▸ List.mem_map_of_mem (f := Prod.fst) tail)
      simpa only [weight,List.map_cons,List.sum_cons,if_neg ne,zero_add] using ih h.2 tail
end Add
end SparseSequentialJoin
#print axioms SparseSequentialJoin.merge_correct
#print axioms SparseSequentialJoin.summed_weight
