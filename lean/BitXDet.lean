module

public import Batteries.Tactic.OpenPrivate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
public import BitIntegerProbeCursor
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

@[expose] public section

/-! A materialized Bird recurrence for the two probe determinants.
See CSLib Frontier 3edaa3eb, CslibFrontier/Computability/Circuit/Rational/
Determinant.lean and Runtime/Determinant.lean for the table method.
Here each stage is stored directly as a list of rows. -/
namespace BitXDet

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Table (n : ℕ) := List.Vector (List.Vector ℤ n) n

variable {n : ℕ}

def load (A : Table n) : Square n := fun i j => (A.get i).get j
def save (A : Square n) : Table n := List.Vector.ofFn fun i => List.Vector.ofFn (A i)

@[simp] theorem readback (A : Square n) : load (save A) = A := by
  ext i j
  simp [load,save]

def iterate (A : Square n) : ℕ → Table n
  | 0 => save A
  | k+1 => save (BirdDet.Spec.stepEntry A (load (iterate A k)))

theorem lookup (A : Square n) (k : ℕ) :
    load (iterate A k) = (BirdDet.Spec.stepEntry A)^[k] A := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => rw [iterate,readback,ih,Function.iterate_succ_apply']

def eval : (d : ℕ) → Square d → ℤ
  | 0, _ => 1
  | m+1, A => (-1 : ℤ) ^ m * load (iterate A m) 0 0

open private BirdDet.birdDetSpec_eq_det from Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

theorem replaces (d : ℕ) (A : Square d) :
    eval d A = BitIntegerProbeCursor.determinant d A := by
  rw [BitIntegerProbeCursor.determinant_value,BirdDet.birdDetSpec_eq_det]
  cases d with
  | zero => rw [eval, BirdDet.Spec.birdDetSpec_zero]
  | succ m => rw [eval,lookup,BirdDet.Spec.birdDetSpec_succ]

private theorem rowsum (i : Fin n) (f : Fin n → ℤ) {c : ℤ} (hc : 0 ≤ c)
    (h : ∀ t, |f t| ≤ c) : |∑ t ∈ Finset.Ioi i, f t| ≤ n*c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ Finset.Ioi i, c := Finset.sum_le_sum fun t _ => h t
    _ = ((Finset.Ioi i).card : ℤ)*c := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hc
      exact_mod_cast ((Finset.card_le_univ (Finset.Ioi i)).trans_eq (Fintype.card_fin n))

theorem growth (A : Square n) (B : ℤ) (pos : 0 ≤ B) (input : ∀ i j, |A i j| ≤ B)
    (k : ℕ) (i j : Fin n) :
    |load (iterate A k) i j| ≤ B * (2*n*B)^k := by
  induction k generalizing i j with
  | zero => simpa [iterate] using input i j
  | succ k ih =>
    let h := B * (2*(n:ℤ)*B)^k
    let F := load (iterate A k)
    have hh : 0 ≤ h := by unfold h; positivity
    have diag := rowsum i (fun t => F t t) hh (fun t => ih t t)
    have row := rowsum i (fun t => F i t * A t j) (mul_nonneg hh pos)
      (fun t => by rw [abs_mul]; exact mul_le_mul (ih i t) (input t j) (abs_nonneg _) hh)
    rw [iterate,readback,BirdDet.Spec.stepEntry_eq,Matrix.of_apply]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_neg]
    refine (add_le_add (mul_le_mul diag (input i j) (abs_nonneg _) (by positivity)) row).trans ?_
    dsimp [h]
    rw [pow_succ]
    exact le_of_eq (by ring)

open BitIntegerProbeCursor

def numbers (N n : ℕ) (F : FieldIncidences.Form (n+2)) (w : ℕ) :
    RoughReachedSetupData.ProbeNumbers :=
  let d := n+2
  let A := F (Fin.last d)
  let sign := (-1:ℤ)^(d*(d-1)/2)
  let bad := A * (sign * eval ((n+1)+(n+2)) (sylvester n F))
  let D := bad.natAbs
  let l := low n F
  let G := (sign * eval l.length (orderMatrix l)).natAbs
  let v := (1+A.natAbs)^d * (1+(List.ofFn fun i : Fin (d+1)=>(F i).natAbs).sum) * (1+w)^d
  let root := if G=0 then 0 else (G-1).sqrt+1
  let h := 2^d*D^d*root*(1+bits root)^(d-1)
  let delta := G^2*8^d*D^d
  let T := 10+N.size+d+bits (2*h)+bits (2*delta)+bits (2*D)+bits (2*G)+bits (2*v)+bits (2*(N.size+1))
  let count := 20*d*(bits (2*h)+Nat.clog 2 (64*(N.size+1))+1)
  ⟨bad,G,v,T,count,N.size^2*d*d.factorial*T^8*(1+bits (64*count))⟩

theorem numbers_eq (N n : ℕ) (F : FieldIncidences.Form (n+2)) (w : ℕ) :
    numbers N n F w = BitIntegerProbeCursor.numbers N n F w := by
  simp only [numbers,BitIntegerProbeCursor.numbers,replaces]

end BitXDet

#print axioms BitXDet.growth
#print axioms BitXDet.numbers_eq

#print axioms BitXDet.replaces
