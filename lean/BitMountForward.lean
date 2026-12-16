module

public import BitMountLookup
public import BitSparsePaidVector
public import LatePublicSparseErasure

@[expose] public section

/-! Astra 6.2. A single binary-search array serves every incidence in
the reached forward matrix. The budget sums the sizes of the actual rows. -/
namespace BitMountForward
open BitSparsePaidFold
open SparseSupportTranspose (Table)
open BitSparseIndexed (tabulate)
set_option autoImplicit false
set_option maxHeartbeats 2500000

def mapCode {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List α) : Paid (xs.map code) (xs.length*(k+4)+1) :=
  match xs with
  | [] => by simpa using charge ([] : List ℕ) 1
  | x::tl => by
    let p := encode x
    let r := mapCode encode tl
    refine ⟨p.value::r.value,p.work+r.work+4,congrArg₂ List.cons p.agrees r.agrees,?_⟩
    have hp := p.fits; have hr := r.fits
    simp only [List.length_cons,Nat.succ_eq_add_one]; nlinarith only [hp,hr]

def array {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List α) : Paid (⟨(xs.map code).toArray,by simp⟩ : Table xs.length ℕ)
      (xs.length*(k+4)+1+4*(xs.length+1)) := by
  let p := mapCode encode xs
  let t : Table xs.length ℕ := ⟨p.value.toArray,by rw [p.agrees]; simp⟩
  refine ⟨t,p.work+4*(xs.length+1),?_,Nat.add_le_add_right p.fits _⟩
  have eq := congrArg List.toArray p.agrees
  exact (show t=⟨(xs.map code).toArray,by simp⟩ by
    dsimp only [t]; congr)

abbrev row {α : Type} (rows : Array (List α)) (i : ℕ) := rows[i]?.getD []
abbrev visits {α : Type} (rows : Array (List α)) (m : ℕ) :=
  ((List.finRange m).map (fun i=>(row rows i.val).length)).sum

def forward {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (rows : Array (List α)) (m : ℕ) {n : ℕ} (codes : Table n ℕ) (depth : ℕ) :
    Paid (tabulate (fun i : Fin m=>(row rows i.val).filterMap
        (fun x=>SparseOrderedColumns.find codes.get (code x) depth 0 n)))
      (visits rows m*(k+16*depth+8)+m+4*m) := by
  let t := tab fun i : Fin m=>BitMountLookup.scan codes depth encode (row rows i.val)
  apply widen t
  have sum := BitSparsePaidVector.sum_affine (List.finRange m)
    (fun i=>(row rows i.val).length) (k+16*depth+8) 1
  simpa only [visits,Nat.mul_one,List.length_finRange] using Nat.add_le_add_right sum.le (4*m)

theorem depth_bound (n : ℕ) : Nat.clog 2 (n+1)≤n.size :=
  (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.lt_size_self n)

end BitMountForward
set_option linter.hashCommand false in
#print axioms BitMountForward.forward
