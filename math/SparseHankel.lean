module

public import SparseMarkedKrylov
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! Astra 6.2. The complete scalar transcript has the same forward
annihilator degree as the vector except on the explicit bad row tape. -/
noncomputable section
namespace SparseHankel
open Finset SparseMarkedKrylov
open Module (Basis)
open scoped Classical Matrix Polynomial BigOperators

variable {F : Type*} [Field F]
variable {R : Type*} [Fintype R] [DecidableEq R]

def sequence (T : Matrix R R F) (v u : R → F) (i : ℕ) : F :=
  ∑ r : R,u r * krylov T v i r

def hankel (T : Matrix R R F) (v : R→F) (m : ℕ) :
    (R→F) →ₗ[F] Matrix (Fin m) (Fin m) F where
  toFun u := fun i j=>sequence T v u (i.val+j.val)
  map_add' u w := by
    ext i j
    simp only [sequence,Pi.add_apply,add_mul,sum_add_distrib]
    rfl
  map_smul' c u := by
    ext i j
    simp only [sequence,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    rfl

private theorem row_rep (l : (R→F) →ₗ[F] F) (v : R→F) :
    l v = ∑ j : R,l (Pi.single j 1) * v j := by
  have expansion : v=(∑ j : R,v j • (Pi.single j (1:F) : R→F)) := by
    ext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [expansion]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem witness (T : Matrix R R F) (v : R→F) (m : ℕ)
    (li : LinearIndependent F (fun j : Fin m=>krylov T v j)) :
    ∃ u : R→F,(hankel T v m u).det≠0 := by
  by_cases empty : m=0
  · subst m
    exact ⟨0, by simp⟩
  have pos : 0<m := Nat.pos_of_ne_zero empty
  let last : Fin m := ⟨m-1,by omega⟩
  let b := Basis.span li
  obtain ⟨l,lext⟩ := LinearMap.exists_extend (b.coord last)
  let u : R→F := fun j=>l (Pi.single j 1)
  have read (i : ℕ) (hi : i<m) :
      sequence T v u i = if i=m-1 then 1 else 0 := by
    let j : Fin m := ⟨i,hi⟩
    have h := LinearMap.congr_fun lext (b j)
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,Basis.coord_apply,Basis.repr_self,
      Finsupp.single_apply] at h
    have coord : l (krylov T v i) = if j=last then 1 else 0 := by
      simpa only [b,Basis.span_apply] using h
    change (∑ r : R,l (Pi.single r 1)*krylov T v i r)=_
    rw [←row_rep,coord]
    by_cases eq : i=m-1
    · have same : j=last := Fin.ext eq
      simp only [if_pos eq,if_pos same]
    · have ne : j≠last := fun e=>eq (congrArg Fin.val e)
      simp only [if_neg eq,if_neg ne]
  let H := hankel T v m u
  let S := H.submatrix Fin.revPerm id
  have triangle : S.BlockTriangular id := by
    intro i j (below : j < i)
    change sequence T v u (i.rev.val+j.val)=0
    have small : m-(i.val+1)+j.val<m-1 := by omega
    rw [Fin.val_rev,read _ (by omega),if_neg (ne_of_lt small)]
  have diag (i : Fin m) : S i i=1 := by
    change sequence T v u (i.rev.val+i.val)=1
    have hi := i.isLt
    have eq : m-(i.val+1)+i.val=m-1 := by omega
    rw [Fin.val_rev,eq,read _ (by omega),if_pos rfl]
  have detS : S.det=1 := by rw [Matrix.det_of_upperTriangular triangle]; simp [diag]
  have det_eq : S.det=(Equiv.Perm.sign (Fin.revPerm (n:=m)) : ℤ)*H.det := by
    exact Matrix.det_permute _ _
  refine ⟨u,fun hz=>?_⟩
  rw [show H.det=0 from hz,mul_zero] at det_eq
  exact one_ne_zero (detS.symm.trans det_eq)

theorem count [Fintype F] (T : Matrix R R F) (v : R→F) {p : F[X]} (hp : Shortest T v p) :
    (SparseDiagonalLine.bad (hankel T v p.natDegree)).card*Fintype.card F ≤
      Fintype.card (R→F)*p.natDegree := by
  obtain ⟨u,good⟩ := witness T v p.natDegree (independent hp)
  simpa only [Fintype.card_fin] using SparseDiagonalLine.count (hankel T v p.natDegree) u good

end SparseHankel
#print axioms SparseHankel.count
