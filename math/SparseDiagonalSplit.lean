module

public import SparseDiagonalGram

@[expose] public section

/-! Astra 6.2. Nonsingular row and column Gram matrices give the
zero eigenspace and complementary image of the literal solver iterate. -/
noncomputable section
namespace SparseDiagonalSplit
open SparseDiagonalGram
open scoped Classical BigOperators Matrix

variable {F : Type*} [Field F]
variable {R C J : Type*} [Fintype R] [Fintype C] [Fintype J]
  [DecidableEq R] [DecidableEq C] [DecidableEq J]

variable (B : Matrix R J F) (C₀ : Matrix J C F) (d : R → F) (e : C → F)

abbrev rowBlock := Matrix.diagonal d * B

abbrev rowGram := gram B d

abbrev colGram := gram C₀.transpose e

theorem rowGram_eq : rowGram B d = B.transpose * rowBlock B d := by
  change B.transpose * Matrix.diagonal d * B = _
  rw [Matrix.mul_assoc]

theorem colGram_eq : colGram C₀ e = C₀ * Matrix.diagonal e * C₀.transpose := by
  change C₀.transpose.transpose * Matrix.diagonal e * C₀.transpose = _
  rw [Matrix.transpose_transpose]

theorem factored :
    runMatrix (B*C₀) d e = rowBlock B d * colGram C₀ e * B.transpose := by
  rw [colGram_eq]
  simp only [runMatrix,Matrix.transpose_mul,Matrix.mul_assoc]

private theorem inverse_vec (G : Matrix J J F) (good : G.det≠0) (v : J → F) :
    G⁻¹.mulVec (G.mulVec v)=v := by
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr good),Matrix.one_mulVec]

private theorem vec_inverse (G : Matrix J J F) (good : G.det≠0) (v : J → F) :
    G.mulVec (G⁻¹.mulVec v)=v := by
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr good),Matrix.one_mulVec]

private theorem injective_vec (G : Matrix J J F) (good : G.det≠0) :
    Function.Injective G.mulVec := by
  intro x y eq
  simpa only [inverse_vec G good] using congrArg G⁻¹.mulVec eq

theorem row_injective (hd : (rowGram B d).det≠0) :
    Function.Injective (rowBlock B d).mulVec := by
  intro x y eq
  have same := congrArg B.transpose.mulVec eq
  simp only [Matrix.mulVec_mulVec,←rowGram_eq] at same
  exact injective_vec _ hd same

theorem col_injective (he : (colGram C₀ e).det≠0) :
    Function.Injective C₀.transpose.mulVec := by
  intro x y eq
  have same := congrArg (C₀ * Matrix.diagonal e).mulVec eq
  simp only [Matrix.mulVec_mulVec,←colGram_eq] at same
  exact injective_vec _ he same

theorem rowImageComponent (hd : (rowGram B d).det≠0) (he : (colGram C₀ e).det≠0)
    (c : J → F) :
    ∃ y : R → F,(runMatrix (B*C₀) d e).mulVec y = (rowBlock B d).mulVec c := by
  refine ⟨(rowBlock B d).mulVec ((rowGram B d)⁻¹.mulVec ((colGram C₀ e)⁻¹.mulVec c)),?_⟩
  rw [factored,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec (M:=B.transpose) (N:=rowBlock B d),←rowGram_eq]
  rw [vec_inverse _ hd,vec_inverse _ he]

theorem kernel_right (he : (colGram C₀ e).det≠0) (x : R → F) :
    (B*C₀).transpose.mulVec x=0 ↔ B.transpose.mulVec x=0 := by
  rw [Matrix.transpose_mul,←Matrix.mulVec_mulVec]
  constructor
  · intro h
    apply col_injective C₀ e he
    rwa [Matrix.mulVec_zero]
  · intro h
    rw [h,Matrix.mulVec_zero]

theorem sameKernel (hd : (rowGram B d).det≠0) (he : (colGram C₀ e).det≠0) (x : R → F) :
    (runMatrix (B*C₀) d e).mulVec x=0 ↔ (B*C₀).transpose.mulVec x=0 := by
  rw [kernel_right B C₀ e he,factored,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  constructor
  · intro h
    apply injective_vec _ he
    rw [Matrix.mulVec_zero]
    apply row_injective B d hd
    rwa [Matrix.mulVec_zero]
  · intro h
    simp only [h,Matrix.mulVec_zero]

def projection : (R → F) →ₗ[F] (R → F) :=
  LinearMap.id - (rowBlock B d).mulVecLin.comp (((rowGram B d)⁻¹).mulVecLin.comp B.transpose.mulVecLin)

theorem proj_apply (x : R → F) :
    projection B d x = x - (rowBlock B d).mulVec ((rowGram B d)⁻¹.mulVec (B.transpose.mulVec x)) := rfl

theorem proj_kernel (hd : (rowGram B d).det≠0) (x : R → F) :
    B.transpose.mulVec (projection B d x)=0 := by
  rw [proj_apply,Matrix.mulVec_sub,Matrix.mulVec_mulVec,←rowGram_eq,vec_inverse _ hd,sub_self]

theorem proj_fixed (x : R → F) (ker : B.transpose.mulVec x=0) :
    projection B d x=x := by
  rw [proj_apply,ker,Matrix.mulVec_zero,Matrix.mulVec_zero,sub_zero]

theorem proj_image (hd : (rowGram B d).det≠0) (c : J → F) :
    projection B d ((rowBlock B d).mulVec c)=0 := by
  rw [proj_apply,Matrix.mulVec_mulVec (M:=B.transpose) (N:=rowBlock B d),←rowGram_eq,inverse_vec _ hd,sub_self]

theorem complementary (hd : (rowGram B d).det≠0) (he : (colGram C₀ e).det≠0) (x : R → F) :
    (B*C₀).transpose.mulVec (projection B d x)=0 ∧
    ∃ y,x=projection B d x + (runMatrix (B*C₀) d e).mulVec y := by
  refine ⟨(kernel_right B C₀ e he _).mpr (proj_kernel B d hd x),?_⟩
  let c := (rowGram B d)⁻¹.mulVec (B.transpose.mulVec x)
  obtain ⟨y,eq⟩ := rowImageComponent B C₀ d e hd he c
  exact ⟨y,by rw [eq,proj_apply]; exact (sub_add_cancel _ _).symm⟩

end SparseDiagonalSplit
#print axioms SparseDiagonalSplit.sameKernel
#print axioms SparseDiagonalSplit.complementary
