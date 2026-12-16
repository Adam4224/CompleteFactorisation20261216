module

public import BitYSparseUpdate

@[expose] public section

/-! Euclidean stop tests and the source recursion equations. Fuel and
width bounds are passed as proofs, never materialized in the loop. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
variable {a b : Tape w} {W : ℕ}
variable {z' : Packed w}
open BitSparsePaidDivision (shift eliminate loop)
open BitSparsePaidScan (take)
open BitSparsePaidQuotient (divide)
open BitSparsePaidFold (inv)
open BitSparsePaidCofactor (cofactor)
open BitSparsePaidUpdate (update Fits)
open BitSparseCorePrice.Recovery (Row)
variable {u v : Row w}
open BitSparsePaidEuclid (run first_mem second_mem)
open BitSparseCorePrice.Recovery (reached natDegree)

abbrev effective (a : Tape w) := (degree a).value.getD 0

theorem effective_small (a : Tape w) : effective a≤(degree a).work := by
  unfold effective
  cases e : (degree a).value with
  | none => exact Nat.zero_le _
  | some d => exact (Nat.le_succ d).trans (degree_le a e)

theorem effective_eval (a : Tape w)
    (h : Within p ρ (ordinal (degree a).value) i) :
    Within (.fst p) ρ (num (effective a)) (i+1) := by
  unfold effective
  cases e : (degree a).value <;> rw [e] at h <;> exact h.fst

abbrev Frames (W : ℕ) (f : Word) (m n : ℕ) (u v : Row w) :=
  ∀ z∈reached f m n u v,Fits W z

def nextRow (wp : 0<w) (hf : f.length≤w+1) (good : Frames W f m (n+1) u v) :=
  update f wp hf u v (good u (first_mem _ _ _ _ _)) (good v (second_mem _ _ _ _ _))

theorem tail_frames (wp : 0<w) (hf : f.length≤w+1) (good : Frames W f m (n+1) u v)
    (go : ¬ effective v.rem<m) :
    Frames W f m n v (nextRow wp hf good).value := by
  have neg : ¬natDegree v.rem<m := by
    rw [natDegree,←(degree v.rem).agrees]
    exact go
  intro r hr
  apply good r
  rw [reached,ite_eq_right neg,←(nextRow wp hf good).agrees]
  exact List.mem_cons_of_mem _ hr

theorem run_done (wp : 0<w) (hf : f.length≤w+1) (good : Frames W f m n u v)
    (stop : effective v.rem<m) :
    (run f wp hf m n u v good).value=some v ∧
      (run f wp hf m n u v good).work=(degree v.rem).work+4 := by
  change (degree v.rem).value.getD 0<m at stop
  cases n with
  | zero =>
    exact ⟨ite_eq_left stop,rfl⟩
  | succ n =>
    rw [BitSparsePaidEuclid.run.eq_def f wp hf m (n+1) u v good]
    dsimp only
    split
    · exact ⟨rfl,rfl⟩
    · contradiction

theorem run_next (wp : 0<w) (hf : f.length≤w+1) (good : Frames W f m (n+1) u v)
    (go : ¬ effective v.rem<m) :
    let q := nextRow wp hf good
    let r := run f wp hf m n v q.value (tail_frames wp hf good go)
    (run f wp hf m (n+1) u v good).value=r.value ∧
      (run f wp hf m (n+1) u v good).work=(degree v.rem).work+q.work+r.work+5 := by
  change ¬(degree v.rem).value.getD 0<m at go
  rw [BitSparsePaidEuclid.run.eq_def f wp hf m (n+1) u v good]
  dsimp only
  split
  · contradiction
  · exact ⟨rfl,rfl⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.run_next
