module

public import BitSparsePaidFold
public import BitArchiveKeys

@[expose] public section

/-! Astra 6.2. Direct bounded binary search on a mounted array of column
codes, including a comparison at the last possible position and misses. -/
namespace BitMountLookup
open BitSparsePaidFold
set_option autoImplicit false
set_option maxHeartbeats 1600000

def find {n : ℕ} (code : SparseSupportTranspose.Table n ℕ) (key : ℕ) (fuel lo hi : ℕ) :
    Paid (SparseOrderedColumns.find code.get key fuel lo hi) (16*fuel+2) := by
  let p := BitArchiveKeys.find code.get key fuel lo hi
  have h := BitArchiveKeys.find_spec code.get key fuel lo hi
  exact ⟨p.1,16*p.2+2,h.1,Nat.add_le_add_right (Nat.mul_le_mul_left 16 h.2) 2⟩

def scan {α : Type} {n : ℕ} (code : SparseSupportTranspose.Table n ℕ) (depth : ℕ)
    {encode : α→ℕ} {k : ℕ} (put : (x : α)→Paid (encode x) k) (xs : List α) :
    Paid (xs.filterMap (fun x=>SparseOrderedColumns.find code.get (encode x) depth 0 n))
      (xs.length*(k+16*depth+8)+1) :=
  match xs with
  | [] => by simpa using charge ([] : List (Fin n)) 1
  | x::tail => by
    let p := put x
    let q := find code p.value depth 0 n
    let z := scan code depth put tail
    let out := match q.value with
      | none => z.value
      | some i => i::z.value
    refine ⟨out,p.work+q.work+z.work+5,?_,?_⟩
    · simp only [out,q.agrees,p.agrees,z.agrees,List.filterMap_cons]
      cases SparseOrderedColumns.find code.get (encode x) depth 0 n <;> rfl
    · have hp := p.fits
      have hq := q.fits
      have hz := z.fits
      simp only [List.length_cons,Nat.succ_eq_add_one]
      nlinarith only [hp,hq,hz]

end BitMountLookup
set_option linter.hashCommand false in
#print axioms BitMountLookup.scan
