module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Astra 6.2. The determinant error of a uniform diagonal sample is
priced on every affine line through one nonsingular Gram direction. -/
noncomputable section
namespace SparseDiagonalLine
open Finset
open scoped Classical BigOperators Matrix

variable {F : Type*} [Field F] [Fintype F]
variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem evalChar (A : Matrix J J F) (t : F) :
    A.charpoly.eval t = (t • (1 : Matrix J J F)-A).det := by
  rw [Matrix.charpoly,←Polynomial.coe_evalRingHom,RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Polynomial.coe_evalRingHom,Matrix.charmatrix_apply,
    Polynomial.eval_sub,Polynomial.eval_C,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases e : i=j
  · subst j
    simp
  · simp [e,Matrix.one_apply]

private theorem eval_line (M G : Matrix J J F) (good : IsUnit G.det) (t : F) :
    (M+t • G).det = G.det * (-(G⁻¹*M)).charpoly.eval t := by
  rw [evalChar,←Matrix.det_mul]
  congr 1
  rw [sub_neg_eq_add,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_nonsing_inv_cancel_left G M good,add_comm]

theorem line (M G : Matrix J J F) (good : G.det≠0) :
    ((univ : Finset F).filter (fun t=>(M+t • G).det=0)).card ≤ Fintype.card J := by
  let p := (-(G⁻¹*M)).charpoly
  have hp : p.Monic := Matrix.charpoly_monic _
  have incl : (univ.filter (fun t : F=>(M+t • G).det=0)) ⊆ p.roots.toFinset := by
    intro t ht
    have hz := (mem_filter.mp ht).2
    rw [eval_line M G (isUnit_iff_ne_zero.mpr good)] at hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp.ne_zero).mpr ((mul_eq_zero.mp hz).resolve_left good))
  exact (card_le_card incl).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans_eq (Matrix.charpoly_natDegree_eq_dim _)))

section Count
variable {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]

def bad (G : E →ₗ[F] Matrix J J F) : Finset E :=
  univ.filter (fun d=>(G d).det=0)

/-- For fixed shift, adding the shift is a bijection. For fixed base,
at most the determinant degree many shifts can fail. -/
theorem count (G : E →ₗ[F] Matrix J J F) (w : E) (good : (G w).det≠0) :
    (bad G).card * Fintype.card F ≤ Fintype.card E * Fintype.card J := by
  have fiber (d : E) :
      (∑ t : F,if (G (d+t • w)).det=0 then 1 else 0) ≤ Fintype.card J := by
    simp only [map_add,map_smul,←Finset.card_filter]
    exact line (G d) (G w) good
  have shift (t : F) :
      (∑ d : E,if (G (d+t • w)).det=0 then 1 else 0) = (bad G).card := by
    rw [bad,Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.addRight (t • w)) _ _ (fun _=>rfl)
  calc
    (bad G).card * Fintype.card F = ∑ _ : F,(bad G).card := by simp [Nat.mul_comm]
    _ = ∑ t : F,∑ d : E,if (G (d+t • w)).det=0 then 1 else 0 := by simp only [shift]
    _ = ∑ d : E,∑ t : F,if (G (d+t • w)).det=0 then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _ : E,Fintype.card J := Finset.sum_le_sum (fun d _=>fiber d)
    _ = Fintype.card E * Fintype.card J := by simp

end Count
end SparseDiagonalLine

#print axioms SparseDiagonalLine.count
