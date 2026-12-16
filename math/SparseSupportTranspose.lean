module

public import SparseOrderedColumns

@[expose] public section

/-! Astra 6.2. Form the transposed support table with one bucket
insertion per actual compact nonzero occurrence. -/
namespace SparseSupportTranspose

open scoped Classical
set_option maxHeartbeats 1700000

structure Table (n : ℕ) (V : Type*) where
  data : Array V
  exactSize : data.size=n

namespace Table
variable {n : ℕ} {V : Type*}

def fill (n : ℕ) (v : V) : Table n V :=
  ⟨Array.replicate n v, Array.size_replicate⟩

def get (a : Table n V) (j : Fin n) : V :=
  a.data[j.val]'(a.exactSize.symm ▸ j.isLt)

def set (a : Table n V) (i : Fin n) (v : V) : Table n V :=
  ⟨a.data.set i.val v (a.exactSize.symm ▸ i.isLt), by simp [a.exactSize]⟩

theorem fill_get (n : ℕ) (v : V) (j : Fin n) : (fill n v).get j=v := by
  simp [fill, get]

theorem set_get (a : Table n V) (i j : Fin n) (v : V) :
    (a.set i v).get j = if i=j then v else a.get j := by
  by_cases e : i=j
  · subst j
    simp [get,set]
  · have ne : i.val≠j.val := fun d=>e (Fin.ext d)
    simp [get,set,ne,e,a.exactSize,i.isLt,j.isLt]

end Table

variable {m n : ℕ}

def add (i : Fin m) (j : Fin n) (a : Table n (List (Fin m))) : Table n (List (Fin m)) :=
  a.set j (i::a.get j)

def spread (i : Fin m) (js : List (Fin n)) (a : Table n (List (Fin m))) : Table n (List (Fin m)) :=
  js.foldr (add i) a

theorem spread_get (i : Fin m) (js : List (Fin n)) (unique : js.Nodup)
    (a : Table n (List (Fin m))) (j : Fin n) :
    (spread i js a).get j= if j∈js then i::a.get j else a.get j := by
  induction js with
  | nil => simp [spread]
  | cons h rest ih =>
    have nd := List.nodup_cons.mp unique
    simp only [spread,List.foldr_cons,add,Table.set_get,List.mem_cons]
    have hr := ih nd.2
    change (if h=j then i::(spread i rest a).get h else (spread i rest a).get j)=_
    by_cases eq : h=j
    · subst h
      simp only [if_pos rfl,true_or,hr,if_neg nd.1]
    · rw [if_neg eq,hr]
      simp only [Ne.symm eq,false_or]

def columns (rows : Fin m→List (Fin n)) : Table n (List (Fin m)) :=
  (List.finRange m).foldr (fun i a=>spread i (rows i) a) (Table.fill n [])

theorem rows_get (rows : Fin m→List (Fin n)) (unique : ∀ i,(rows i).Nodup)
    (is : List (Fin m)) (j : Fin n) :
    (is.foldr (fun i a=>spread i (rows i) a) (Table.fill n [])).get j =
      is.filter (fun i=>decide (j∈rows i)) := by
  induction is with
  | nil => exact Table.fill_get _ _ _
  | cons i is ih =>
    simp only [List.foldr_cons,spread_get i _ (unique i),ih,List.filter]
    by_cases h : j∈rows i <;> simp [h]

theorem column_get (rows : Fin m→List (Fin n)) (unique : ∀ i,(rows i).Nodup) (j : Fin n) :
    (columns rows).get j=(List.finRange m).filter (fun i=>decide (j∈rows i)) :=
  rows_get rows unique _ _

theorem column_nodup (rows : Fin m→List (Fin n)) (unique : ∀ i,(rows i).Nodup) (j : Fin n) :
    ((columns rows).get j).Nodup := by
  rw [column_get rows unique]
  exact (List.nodup_finRange _).filter _

theorem column_member (rows : Fin m→List (Fin n)) (unique : ∀ i,(rows i).Nodup)
    (i : Fin m) (j : Fin n) :
    i∈(columns rows).get j ↔ j∈rows i := by
  simp only [column_get rows unique,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

end SparseSupportTranspose
#print axioms SparseSupportTranspose.column_member
