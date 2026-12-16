module

public import PrivateChronological
public import Mathlib.Data.List.Sort
import all KalaiCompositeHalving

@[expose] public section

/-! Astra 6.2. Look up selected private scalars by a sequential merge of
increasing slot streams. The fold has a global sign relative to any
valid local witnesses for those reached slots. -/
namespace PrivateChronologicalScalars
open PrivateChronological PrivateCanonicalProduct
open KalaiAcceptedIdeal KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open scoped BigOperators
open private RowReduction.same sign_left_mul sign_mul prodRoot_square from KalaiCompositeHalving
open KalaiCompositeHalving (prodRoot)
set_option maxHeartbeats 4000000

def select {α : Type*} : List ℕ → List (ℕ × α) → Option (List (ℕ × α))
  | [],_ => some []
  | _::_,[] => none
  | i::is,(j,row)::rs =>
    if j=i then (select is rs).map ((j,row)::·)
    else if j< i then select (i::is) rs else none

theorem select_exact {α : Type*} {ids : List ℕ} {rows picked : List (ℕ × α)}
    (h : select ids rows=some picked) :
    picked.map Prod.fst=ids ∧ ∀ x∈picked,x∈rows := by
  induction rows generalizing ids picked with
  | nil =>
    cases ids with
    | nil =>
      have : picked=[] := (Option.some.inj h).symm
      subst picked
      simp
    | cons i is => simp [select] at h
  | cons x xs ih =>
    obtain ⟨j,row⟩ := x
    cases ids with
    | nil =>
      have : picked=[] := (Option.some.inj h).symm
      subst picked
      simp
    | cons i is =>
      by_cases e : j=i
      · cases z : select is xs with
        | none => simp [select,e,z] at h
        | some out =>
          have ep : (j,row)::out=picked := by simpa only [select,if_pos e,z,Option.map,
            Option.some.injEq] using h
          subst picked
          obtain ⟨hp,hm⟩ := ih z
          constructor
          · simp only [List.map_cons,hp,e]
          · intro x hx
            rcases List.mem_cons.mp hx with rfl|tail
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hm _ tail)
      · by_cases lt : j< i
        · have pr := ih (by simpa only [select,if_neg e,if_pos lt] using h)
          exact ⟨pr.1,fun x hx=>List.mem_cons_of_mem _ (pr.2 x hx)⟩
        · simp [select,e,lt] at h

theorem select_total {α : Type*} {ids : List ℕ} {rows : List (ℕ × α)}
    (hs : ids.Pairwise (·<·)) (hr : (rows.map Prod.fst).Pairwise (·<·))
    (seen : ∀i∈ids, ∃ x,(i,x)∈rows) : ∃ picked,select ids rows=some picked := by
  induction rows generalizing ids with
  | nil =>
    cases ids with
    | nil => exact ⟨[],rfl⟩
    | cons i is =>
      obtain ⟨x,hx⟩ := seen i (List.mem_cons_self)
      exact (List.not_mem_nil hx).elim
  | cons x xs ih =>
    obtain ⟨j,row⟩ := x
    cases ids with
    | nil => exact ⟨[],rfl⟩
    | cons i is =>
      have hr' : (j::xs.map Prod.fst).Pairwise (·<·) := hr
      have ordered := List.pairwise_cons.mp hr'
      by_cases e : j=i
      · have tail : ∀ a∈is, ∃ r,(a,r)∈xs := by
          intro a ha
          obtain ⟨r,mem⟩ := seen a (List.mem_cons_of_mem _ ha)
          refine ⟨r,?_⟩
          rcases List.mem_cons.mp mem with eq|mem
          · have h := congrArg Prod.fst eq
            have hlt := (List.pairwise_cons.mp hs).1 _ ha
            change a=j at h
            omega
          · exact mem
        obtain ⟨out,hout⟩ := ih (List.pairwise_cons.mp hs).2 ordered.2 tail
        refine ⟨(j,row)::out,?_⟩
        simp [select,e,hout]
      · have lt : j< i := by
          obtain ⟨r,mem⟩ := seen i (List.mem_cons_self)
          rcases List.mem_cons.mp mem with eq|mem
          · exact (e (congrArg Prod.fst eq).symm).elim
          · exact ordered.1 _ (List.mem_map.mpr ⟨(i,r),mem,rfl⟩)
        have tail : ∀a∈i::is,∃r,(a,r)∈xs := by
          intro a ha
          obtain ⟨r,mem⟩ := seen a ha
          refine ⟨r,?_⟩
          rcases List.mem_cons.mp mem with eq|mem
          · have eq' : a=j := congrArg Prod.fst eq
            rcases List.mem_cons.mp ha with hv|hv
            · omega
            · have later := (List.pairwise_cons.mp hs).1 _ hv
              omega
          · exact mem
        obtain ⟨out,hout⟩ := ih hs ordered.2 tail
        exact ⟨out,by simpa only [select,if_neg e,if_pos lt] using hout⟩

def scalarFold {N : ℕ} (start : ℕ) (selected : List ℕ) (rows : List (ℕ × Row N)) :
    Option (ZMod N) :=
  (select selected rows).map fun picked =>
    (start:ZMod N)^(selected.length/2)*(picked.map (fun entry=>entry.2.scalar)).prod

theorem product_sign {N : ℕ} (rows : List (ℕ × Row N)) (reference : ℕ → ZMod N)
    (correct : ∀ p∈rows,sameSign p.2.scalar (reference p.1)) :
    sameSign (rows.map (fun p=>p.2.scalar)).prod (rows.map (reference ∘ Prod.fst)).prod := by
  induction rows with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,Function.comp_apply]
    exact sign_mul (correct p (List.mem_cons_self))
      (ih (fun a ha=>correct a (List.mem_cons_of_mem _ ha)))

theorem scalarFold_sign {N start : ℕ} {ids : List ℕ} {rows : List (ℕ × Row N)}
    (hs : ids.Pairwise (·<·)) (hr : (rows.map Prod.fst).Pairwise (·<·))
    (seen : ∀i∈ids,∃row,(i,row)∈rows) (reference : ℕ → ZMod N)
    (correct : ∀p∈rows,p.1∈ids → sameSign p.2.scalar (reference p.1)) :
    ∃ z,scalarFold start ids rows=some z ∧
      sameSign z ((start:ZMod N)^(ids.length/2)*(ids.map reference).prod) := by
  obtain ⟨picked,h⟩ := select_total hs hr seen
  obtain ⟨hp,hm⟩ := select_exact h
  refine ⟨_,by rw [scalarFold,h];rfl,?_⟩
  apply sign_left_mul
  rw [←hp,List.map_map]
  apply product_sign
  intro p mem
  exact correct p (hm p mem) (hp ▸ List.mem_map_of_mem mem)

end PrivateChronologicalScalars

set_option linter.hashCommand false in
#print axioms PrivateChronologicalScalars.scalarFold_sign
