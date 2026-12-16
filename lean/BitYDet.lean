module

public import BitXDet

@[expose] public section

/-! Use elementary finite filters for the two triangular sums in Bird's
recurrence. Materialize every new square before the following iteration. -/
namespace BitYDet
open BitXDet
variable {n : ℕ}

def step (A X : Square n) : Square n := fun i j =>
  -(∑ t ∈ Finset.univ.filter (fun t => i < t), X t t) * A i j +
    ∑ t ∈ Finset.univ.filter (fun t => i < t), X i t * A t j

theorem step_eq (A X : Square n) : step A X = BirdDet.Spec.stepEntry A X := by
  ext i j
  have filter : Finset.univ.filter (fun t => i < t) = Finset.Ioi i := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi]
  rw [BirdDet.Spec.stepEntry_eq,Matrix.of_apply,step,filter]

def rows (A : Square n) : ℕ → Table n
  | 0 => save A
  | k+1 => save (step A (load (rows A k)))

theorem rows_eq (A : Square n) (k : ℕ) : rows A k = BitXDet.iterate A k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rows,step_eq,ih,BitXDet.iterate]

def eval : (d : ℕ) → Square d → ℤ
  | 0,_ => 1
  | m+1,A => (-1:ℤ)^m * load (rows A m) 0 0

theorem replaces : BitIntegerProbeCursor.determinant = eval := by
  funext d A
  rw [← BitXDet.replaces]
  cases d with
  | zero => rfl
  | succ m => rw [eval,rows_eq,BitXDet.eval]

end BitYDet

#print axioms BitYDet.replaces
