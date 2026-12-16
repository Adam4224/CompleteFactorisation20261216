module

public import SparseSupportTranspose

@[expose] public section

/-! Astra 6.2. Parity entries are merged within each row by sorting
the encountered column codes and summing the adjacent runs. -/
noncomputable section
namespace SparseParityRuns
open scoped Classical
set_option maxHeartbeats 2200000

variable {Key : Type*} (code : Key→ℕ)
abbrev Entry (Key : Type*) := Key×ZMod 2

def weight (key : Key) (l : List (Entry Key)) : ZMod 2 :=
  (l.map (fun p=>if code p.1=code key then p.2 else 0)).sum

def combine : List (Entry Key)→List (Entry Key)
  | [] => []
  | p::tl =>
    match combine tl with
    | [] => [p]
    | q::next => if code p.1=code q.1 then ((p.1,p.2+q.2)::next) else p::q::next

theorem combined_keys {l : List (Entry Key)} {p : Entry Key} (mem : p∈combine code l) :
    p.1∈l.map Prod.fst := by
  induction l with
  | nil => simp [combine] at mem
  | cons a l ih =>
    simp only [combine] at mem
    split at mem
    · simp only [List.mem_singleton] at mem
      subst p
      exact List.mem_cons_self
    · rename_i q tl h
      split at mem
      · rename_i _
        rcases List.mem_cons.mp mem with eq|inTail
        · subst p
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (h.symm ▸ List.mem_cons_of_mem _ inTail))
      · rcases List.mem_cons.mp mem with eq|inTail
        · subst p
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (h.symm ▸ inTail))

theorem combined_weight (key : Key) (l : List (Entry Key)) :
    weight code key (combine code l)=weight code key l := by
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
      by_cases eq : code a.1=code q.1
      · rw [if_pos eq,←ih]
        by_cases test : code q.1=code key
        · simp only [List.map_cons,List.sum_cons,eq,test,if_true,add_assoc]
        · simp only [List.map_cons,List.sum_cons,eq,test,if_false,zero_add]
      · rw [if_neg eq,←ih]
        simp only [List.map_cons,List.sum_cons]

theorem combined_strict {l : List (Entry Key)}
    (h : l.Pairwise (fun p q=>code p.1≤code q.1)) :
    (combine code l).Pairwise (fun p q=>code p.1<code q.1) := by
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
      by_cases e : code a.1=code q.1
      · rw [if_pos e]
        apply List.pairwise_cons.mpr
        exact ⟨fun b hb=>e.symm ▸ tail.1 b hb,tail.2⟩
      · rw [if_neg e]
        have inQ : q.1∈l.map Prod.fst := combined_keys code (eq.symm ▸ List.mem_cons_self)
        obtain ⟨z,inside,tag⟩ := List.mem_map.mp inQ
        have le : code a.1≤code q.1 := tag ▸ (List.pairwise_cons.mp h).1 z inside
        have strict : code a.1<code q.1 := lt_of_le_of_ne le e
        refine List.pairwise_cons.mpr ⟨?_,old⟩
        intro b hb
        rcases List.mem_cons.mp hb with eq|inside
        · exact eq ▸ strict
        · exact strict.trans (tail.1 b inside)

def flags (l : List (Entry Key)) : List Key :=
  ((combine code (l.mergeSort (fun p q=>code p.1≤code q.1))).filter (fun p=>decide (p.2≠0))).map Prod.fst

private theorem sorted_input (l : List (Entry Key)) :
    (l.mergeSort (fun p q=>code p.1≤code q.1)).Pairwise (fun p q=>code p.1≤code q.1) := by
  letI : Std.Total (fun p q : Entry Key=>code p.1≤code q.1) :=
    ⟨fun p q=>le_total (code p.1) (code q.1)⟩
  letI : IsTrans (Entry Key) (fun p q=>code p.1≤code q.1) :=
    ⟨fun _ _ _ h h' => h.trans h'⟩
  exact List.pairwise_mergeSort' _ _

theorem flags_nodup (l : List (Entry Key)) : (flags code l).Nodup := by
  have h : (flags code l).Pairwise (fun a b=>code a<code b) :=
    List.Pairwise.map Prod.fst (fun _ _ h=>h)
      ((combined_strict code (sorted_input code l)).filter (fun p=>decide (p.2≠0)))
  apply h.imp
  intro a b strict eq
  subst b
  exact Nat.lt_irrefl _ strict

private theorem zero_if_absent (key : Key) (l : List (Entry Key))
    (absent : ∀ p∈l,code p.1≠code key) :
    weight code key l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [weight,List.map_cons,List.sum_cons,if_neg (absent a (List.mem_cons_self)),zero_add]
    exact ih (fun p mem=>absent p (List.mem_cons_of_mem _ mem))

private theorem exists_flag (key : Key) (l : List (Entry Key)) :
    key ∈ (l.filter (fun p=>decide (p.2≠0))).map Prod.fst ↔ ∃ p∈l,p.2≠0 ∧ p.1=key := by
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]

private theorem nonzero_in_group (inj : Function.Injective code) (key : Key) (l : List (Entry Key))
    (unique : (l.map Prod.fst).Nodup) :
    key ∈ (l.filter (fun p=>decide (p.2≠0))).map Prod.fst ↔ weight code key l≠0 := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    have distinct := List.nodup_cons.mp unique
    by_cases eq : code a.1=code key
    · have same := inj eq
      have none : ∀ p∈l,code p.1≠code key := by
        intro p hp e
        exact distinct.1 (List.mem_map.mpr ⟨p,hp,(inj e).trans same.symm⟩)
      have zero := zero_if_absent code key l none
      have gone : weight code key (a::l)=a.2 := by
        simp only [weight,List.map_cons,List.sum_cons,if_pos eq]
        simpa only [weight,add_zero] using congrArg (a.2+·) zero
      rw [exists_flag,gone]
      constructor
      · rintro ⟨p,mem,nz,pk⟩
        rcases List.mem_cons.mp mem with e|inside
        · exact e ▸ nz
        · exact (none p inside (congrArg code pk)).elim
      · exact fun nz=>⟨a,List.mem_cons_self,nz,same⟩
    · have gone : weight code key (a::l)=weight code key l := by
        simp only [weight,List.map_cons,List.sum_cons,if_neg eq,zero_add]
      rw [gone,←ih distinct.2,exists_flag,exists_flag]
      constructor
      · rintro ⟨p,mem,nz,pk⟩
        rcases List.mem_cons.mp mem with e|inside
        · exact (eq (congrArg code (e ▸ pk))).elim
        · exact ⟨p,inside,nz,pk⟩
      · rintro ⟨p,mem,nz,pk⟩
        exact ⟨p,List.mem_cons_of_mem _ mem,nz,pk⟩

theorem mem_flags (inj : Function.Injective code) (l : List (Entry Key)) (key : Key) :
    key∈flags code l ↔ weight code key l≠0 := by
  have weak := sorted_input code l
  have sorted := combined_strict code weak
  have seen : ((combine code (l.mergeSort (fun p q=>code p.1≤code q.1))).map Prod.fst).Pairwise
      (fun a b=>code a<code b) := List.Pairwise.map Prod.fst (fun _ _ h=>h) sorted
  have unique := seen.imp (S:=fun a b : Key=>a≠b) (by
    intro a b rel eq
    subst b
    exact Nat.lt_irrefl _ rel)
  unfold flags
  rw [nonzero_in_group code inj key _ unique,combined_weight]
  have perm := List.mergeSort_perm l (fun p q : Entry Key=>decide (code p.1≤code q.1))
  exact iff_of_eq (congrArg (·≠0) ((perm.map _).sum_eq))

end SparseParityRuns
#print axioms SparseParityRuns.mem_flags
