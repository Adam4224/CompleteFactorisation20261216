module

public import RetainedColumnCodes
public import NativePhysicalExponents

@[expose] public section

/-! Astra 6.2. Integer correction exponents are merged before halving.
Only a sorted stream of encountered keys enters the modular product. -/
namespace LiteralPublicRational
open PrintedPublicMatrixLayout FifthSignedSourceWord
abbrev Entry := RationalKey × ℤ

def code := RetainedColumnCodes.rational

def combine : List Entry → List Entry
  | [] => []
  | p::ps =>
    match combine ps with
    | [] => [p]
    | q::qs => if code p.1=code q.1 then (p.1,p.2+q.2)::qs else p::q::qs

def sorted (l : List Entry) : List Entry :=
  l.mergeSort (fun a b=>code a.1≤code b.1)

def grouped (l : List Entry) : List Entry := combine (sorted l)

theorem keys {l : List Entry} {p : Entry} (h : p∈combine l) : p.1∈l.map Prod.fst := by
  induction l with
  | nil => simp [combine] at h
  | cons a ps ih =>
    simp only [combine] at h
    split at h
    · have eq := List.mem_singleton.mp h
      subst p
      exact List.mem_cons_self
    · rename_i q qs e
      split at h
      · rcases List.mem_cons.mp h with rfl|ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (e.symm ▸ List.mem_cons_of_mem _ ht))
      · rcases List.mem_cons.mp h with rfl|ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (e.symm ▸ ht))

open scoped Classical in
theorem vector_combine (l : List Entry) : exponentVector (combine l)=exponentVector l := by
  induction l with
  | nil => rfl
  | cons a ps ih =>
    simp only [combine]
    split
    · rename_i e
      have z : exponentVector ps=0 := ih.symm.trans (congrArg exponentVector e)
      change Finsupp.single a.1 a.2+0=Finsupp.single a.1 a.2+exponentVector ps
      rw [z]
    · rename_i q qs e
      rw [e] at ih
      rw [show exponentVector (a::ps)=Finsupp.single a.1 a.2+exponentVector ps from rfl,←ih]
      by_cases same : code a.1=code q.1
      · rw [if_pos same]
        have ke : a.1=q.1 := RetainedColumnCodes.rational_injective same
        change Finsupp.single a.1 (a.2+q.2)+exponentVector qs =
          Finsupp.single a.1 a.2+(Finsupp.single q.1 q.2+exponentVector qs)
        rw [←ke,Finsupp.single_add,add_assoc]
      · rw [if_neg same]
        rfl

theorem sorted_perm (l : List Entry) : (sorted l).Perm l := by
  unfold sorted
  exact List.mergeSort_perm _ _

theorem sorted_weak (l : List Entry) : (sorted l).Pairwise (fun a b=>code a.1≤code b.1) := by
  letI : Std.Total (fun a b : Entry=>code a.1≤code b.1) := ⟨fun a b=>le_total (code a.1) (code b.1)⟩
  letI : IsTrans Entry (fun a b=>code a.1≤code b.1) := ⟨fun _ _ _ h h'=>h.trans h'⟩
  exact List.pairwise_mergeSort' (fun a b : Entry => code a.1≤code b.1) l

theorem combine_strict {l : List Entry} (h : l.Pairwise (fun a b=>code a.1≤code b.1)) :
    (combine l).Pairwise (fun a b=>code a.1<code b.1) := by
  induction l with
  | nil => simp [combine]
  | cons a ps ih =>
    have old := ih (List.pairwise_cons.mp h).2
    simp only [combine]
    split
    · simp
    · rename_i q qs e
      rw [e] at old
      have tail := List.pairwise_cons.mp old
      by_cases same : code a.1=code q.1
      · rw [if_pos same]
        exact List.pairwise_cons.mpr ⟨fun b hb=>same.symm ▸ tail.1 b hb,tail.2⟩
      · rw [if_neg same]
        obtain ⟨z,hz,tag⟩ := List.mem_map.mp (keys (e.symm ▸ List.mem_cons_self (a := q) (l := qs)))
        have le : code a.1≤code q.1 := tag ▸ (List.pairwise_cons.mp h).1 z hz
        have lt := lt_of_le_of_ne le same
        refine List.pairwise_cons.mpr ⟨?_,old⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|inside
        · exact lt
        · exact lt.trans (tail.1 b inside)

theorem unique (l : List Entry) : ((grouped l).map Prod.fst).Nodup := by
  have h : ((grouped l).map Prod.fst).Pairwise (fun a b=>code a<code b) :=
    List.Pairwise.map Prod.fst (fun _ _ h=>h) (combine_strict (sorted_weak l))
  apply h.imp
  intro a b lt eq
  subst b
  exact Nat.lt_irrefl _ lt

theorem vector_grouped (l : List Entry) : exponentVector (grouped l)=exponentVector l := by
  rw [grouped,vector_combine]
  ext k
  simp only [exponentCoordinate,FifthRationalLedger.exponent]
  exact ((sorted_perm l).map _).sum_eq

theorem key_grouped (l : List Entry) {a : Entry} (ha : a∈grouped l) : a.1∈l.map Prod.fst :=
  ((sorted_perm l).map Prod.fst).mem_iff.mp (keys ha)

open scoped Classical in
theorem absent (l : List Entry) (k : RationalKey) (no : k∉l.map Prod.fst) :
    exponentVector l k=0 := by
  induction l with
  | nil => rfl
  | cons a ps ih =>
    have h : k≠a.1 := fun eq=>no (eq ▸ List.mem_cons_self)
    simp only [exponentVector,Finsupp.add_apply,Finsupp.single_apply,if_neg h.symm,zero_add]
    exact ih (fun mem=>no (List.mem_cons_of_mem _ mem))

open scoped Classical in
theorem entry_exp (l : List Entry) (nd : (l.map Prod.fst).Nodup) (a : Entry) (ha : a∈l) :
    exponentVector l a.1=a.2 := by
  induction l with
  | nil => cases ha
  | cons b ps ih =>
    have split := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl|ht
    · simp only [exponentVector,Finsupp.add_apply,Finsupp.single_eq_same,absent ps _ split.1,add_zero]
    · have ne : a.1≠b.1 := fun eq=>split.1 (List.mem_map.mpr ⟨a,ht,eq⟩)
      simp only [exponentVector,Finsupp.add_apply,Finsupp.single_apply,if_neg ne.symm,zero_add,ih split.2 ht]

def halves (l : List Entry) : List Entry := (grouped l).map (fun a=>(a.1,a.2/2))

open scoped Classical in
theorem half_vector (l : List Entry) (k : RationalKey) :
    exponentVector (halves l) k=exponentVector l k/2 := by
  have same : ((halves l).map Prod.fst)=((grouped l).map Prod.fst) := by
    simp only [halves,List.map_map]
    rfl
  by_cases yes : k∈(grouped l).map Prod.fst
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp yes
    have eh := entry_exp (halves l) (same.symm ▸ unique l) (a.1,a.2/2) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [←vector_grouped l,entry_exp _ (unique l) a ha]
    exact eh
  · rw [absent _ _ (same.symm ▸ yes),←vector_grouped l,absent _ _ yes,Int.zero_ediv]

theorem checked_exp (l : List Entry) (k : RationalKey) (even : ∀ k,Even (exponentVector l k)) :
    2*exponentVector (halves l) k=exponentVector l k := by
  rw [half_vector]
  obtain ⟨x,h⟩ := even k
  omega

end LiteralPublicRational
set_option linter.hashCommand false in
#print axioms LiteralPublicRational.checked_exp
