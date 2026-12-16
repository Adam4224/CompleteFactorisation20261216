module

public import BitMountColumns
public import SparseParityRuns

@[expose] public section

/-! Astra 6.2. Charge the actual row sort, each adjacent parity merge
and one final scan. Multiplicities cancel in the same column as in the
public archive before the compact row support is mounted. -/
namespace BitMountParity
open BitSparsePaidFold
open SparseParityRuns (Entry)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def combine {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List (Entry α)) : Paid (SparseParityRuns.combine code xs) (xs.length*(2*k+12)+1) :=
  match xs with
  | [] => by simpa [SparseParityRuns.combine] using charge ([] : List (Entry α)) 1
  | p::tl => by
    let r := combine encode tl
    have hr := r.fits
    cases eq : r.value with
    | nil =>
      refine ⟨[p],r.work+5,?_,?_⟩
      · simp [SparseParityRuns.combine,←r.agrees,eq]
      · simp only [List.length_cons,Nat.succ_eq_add_one]; nlinarith only [hr,Nat.zero_le k]
    | cons q rest =>
      let test := BitMountColumns.compare encode .eq p.1 q.1
      let out := if test.value then (p.1,p.2+q.2)::rest else p::q::rest
      refine ⟨out,r.work+test.work+10,?_,?_⟩
      · simp [out,test.agrees,BitMountColumns.Test.run,SparseParityRuns.combine,←r.agrees,eq]
      · have ht := test.fits
        simp only [List.length_cons,Nat.succ_eq_add_one]; nlinarith only [hr,ht]

theorem combined_length {α : Type} (code : α→ℕ) (xs : List (Entry α)) :
    (SparseParityRuns.combine code xs).length≤xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases next : SparseParityRuns.combine code xs with
    | nil => simp [SparseParityRuns.combine,next]
    | cons q qs =>
      rw [next] at ih
      simp only [SparseParityRuns.combine,next]
      split <;> simp only [List.length_cons] at * <;> omega

def collect {α : Type} (xs : List (Entry α)) :
    Paid ((xs.filter (fun p=>decide (p.2≠0))).map Prod.fst) (xs.length*8+1) :=
  match xs with
  | [] => by simpa using charge ([] : List α) 1
  | p::tl => by
    let r := collect tl
    refine ⟨if p.2=0 then r.value else p.1::r.value,r.work+8,?_,?_⟩
    · by_cases z : p.2=0 <;> simp [z,r.agrees]
    · have h := r.fits; simp only [List.length_cons,Nat.succ_eq_add_one]; omega

abbrev bill (n k : ℕ) :=
  BitMountSort.budget n n.size (2*k+2)+4*(n+1)+(n*(2*k+12)+1)+(8*n+1)

def flags {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k) (xs : List (Entry α)) :
    Paid (SparseParityRuns.flags code xs) (bill xs.length k) := by
  let s := BitMountSort.run (fun a b : Entry α=>code a.1≤code b.1)
    (fun a b=>BitMountColumns.compare encode .le a.1 b.1) xs
  let c := combine encode s.value
  let f := collect c.value
  refine ⟨f.value,s.work+c.work+f.work,?_,?_⟩
  · rw [f.agrees,c.agrees,s.agrees]; rfl
  · have h := s.fits
    have hc := c.fits
    have hf := f.fits
    have l : s.value.length=xs.length := by rw [s.agrees,List.length_mergeSort]
    have lc : c.value.length≤xs.length := (congrArg List.length c.agrees).le.trans
      ((combined_length code s.value).trans_eq l)
    have hc' : c.work≤xs.length*(2*k+12)+1 := hc.trans_eq (congrArg (fun n=>n*(2*k+12)+1) l)
    have hf' : f.work≤8*xs.length+1 := hf.trans (by omega)
    exact Nat.add_le_add (Nat.add_le_add h hc') hf'

end BitMountParity
set_option linter.hashCommand false in
#print axioms BitMountParity.flags
