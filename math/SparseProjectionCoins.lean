module

public import SparseDiagonalModel
public import RetainedPivotMarkCore

@[expose] public section

/-! Astra 6.2. A feasible compact binary mark remains nonzero over
the solver field, and the actual uniform start vector misses it
with probability at most one over the solver field cardinality. -/
noncomputable section
namespace SparseProjectionCoins
open Finset SparseDiagonalModel
open scoped Classical Matrix BigOperators

variable {F : Type*} [Field F] [Fintype F]
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def marked {A : Matrix R C F} {T : Matrix R R F} (M : Model A T) (i : R) :
    (R→F) →ₗ[F] F :=
  (LinearMap.proj i).comp M.proj

def badStart {A : Matrix R C F} {T : Matrix R R F} (M : Model A T) (i : R) : Finset (R→F) :=
  univ.filter (fun v=>marked M i v=0)

private def oneMatrix {E : Type*} [AddCommGroup E] [Module F E] (l : E →ₗ[F] F) :
    E →ₗ[F] Matrix Unit Unit F where
  toFun x := Matrix.of (fun _ _ => l x)
  map_add' x y := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, map_add]
  map_smul' c x := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, map_smul, RingHom.id_apply]

theorem mark_count {A : Matrix R C F} {T : Matrix R R F} (M : Model A T) (i : R)
    (feas : ∃ x : R→F,x i=1 ∧ A.transpose.mulVec x=0) :
    (badStart M i).card * Fintype.card F ≤ Fintype.card (R→F) := by
  obtain ⟨x,xi,zero⟩ := feas
  have point : marked M i x=1 := by
    change M.proj x i=1
    rw [M.fixes x zero,xi]
  let G := oneMatrix (marked M i)
  have nz : (G x).det≠0 := by
    rw [Matrix.det_unique]
    exact point.trans_ne one_ne_zero
  have h := SparseDiagonalLine.count G x nz
  have same : SparseDiagonalLine.bad G = badStart M i := by
    ext v
    simp only [SparseDiagonalLine.bad,badStart,mem_filter,mem_univ,true_and,Matrix.det_unique]
    rfl
  simpa only [same,Fintype.card_unit,mul_one] using h

variable [Algebra (ZMod 2) F]

theorem liftFeasible (A : Matrix R C (ZMod 2)) (i : R) (h : RetainedPivotMarkCore.Feasible A i) :
    ∃ x : R→F, x i=1 ∧ (A.map (algebraMap (ZMod 2) F)).transpose.mulVec x=0 := by
  obtain ⟨v,mark,ker⟩ := h
  refine ⟨fun j=>algebraMap (ZMod 2) F (v j),by simp only [mark,map_one],?_⟩
  ext j
  have z := congrFun ker j
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply] at z
  simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply,Pi.zero_apply,map_sum,map_mul,map_zero]
    using congrArg (algebraMap (ZMod 2) F) z

end SparseProjectionCoins
#print axioms SparseProjectionCoins.mark_count
#print axioms SparseProjectionCoins.liftFeasible
