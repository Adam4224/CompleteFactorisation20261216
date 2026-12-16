module

public import BitSparsePaidFold
public import SparseSupportTranspose

@[expose] public section

/-! Astra 6.2. Mutable bucket heads for the reached transpose. A push
reads a head, writes one new list cell and updates the same head address.
The functional table below gives the denotation of those indexed actions.
Rows and repeated entries are processed in the order of the source fold. -/
namespace BitMountTranspose
open BitSparsePaidFold
open SparseSupportTranspose (Table)
set_option autoImplicit false
set_option maxHeartbeats 1900000

structure Push (m c : ℕ) where
  row : Fin m
  bucket : Fin c

def Push.apply {m c : ℕ} (cmd : Push m c) (heads : Table c (List (Fin m))) :=
  let tail := heads.get cmd.bucket
  heads.set cmd.bucket (cmd.row::tail)

def spread {m c : ℕ} (i : Fin m) (js : List (Fin c)) (a : Table c (List (Fin m))) :
    Paid (SparseSupportTranspose.spread i js a) (10*js.length+1) :=
  match js with
  | [] => by simpa [SparseSupportTranspose.spread] using charge a 1
  | j::tail => by
    let p := spread i tail a
    let cmd : Push m c := ⟨i,j⟩
    refine ⟨cmd.apply p.value,p.work+10,?_,?_⟩
    · rw [p.agrees]; rfl
    · have hp := p.fits; simp only [List.length_cons,Nat.succ_eq_add_one]; omega

abbrev count {m c : ℕ} (rows : Table m (List (Fin c))) (is : List (Fin m)) :=
  (is.map (fun i=>(rows.get i).length)).sum

def visit {m c : ℕ} (rows : Table m (List (Fin c))) (is : List (Fin m)) (empty : Table c (List (Fin m))) :
    Paid (is.foldr (fun i a=>SparseSupportTranspose.spread i (rows.get i) a) empty)
      (10*count rows is+6*is.length+1) :=
  match is with
  | [] => by simpa [count] using charge empty 1
  | i::tail => by
    let p := visit rows tail empty
    let q := spread i (rows.get i) p.value
    refine ⟨q.value,p.work+q.work+5,?_,?_⟩
    · rw [q.agrees,p.agrees]; rfl
    · have hp := p.fits; have hq := q.fits
      simp only [count,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_eq_add_one] at hp ⊢
      omega

def columns {m c : ℕ} (rows : Table m (List (Fin c))) :
    Paid (SparseSupportTranspose.columns rows.get)
      (10*(SparseSequentialProducts.edges rows.get).length+10*m+4*c+4) := by
  let p := visit rows (List.finRange m) (Table.fill c [])
  refine ⟨p.value,p.work+4*m+4*c+3,p.agrees,?_⟩
  have h := p.fits
  simp only [count,List.length_finRange,←SparseSequentialProducts.edges_length] at h
  change p.work≤10*(SparseSequentialProducts.edges rows.get).length+6*m+1 at h
  omega

end BitMountTranspose
set_option linter.hashCommand false in
#print axioms BitMountTranspose.columns
