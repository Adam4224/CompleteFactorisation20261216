module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.AbsoluteValue
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-! Astra 6.2. Exact finite index of a full integer lattice in Smith
coordinates. This applies to the additive image of a nonmaximal order,
including the rank-two trace order and rank-four CM order. -/
noncomputable section
namespace LPPIntegerLatticeIndex
open scoped BigOperators
open Module
set_option maxHeartbeats 4300000

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]

def reduction (B : Basis ι ℤ M) (a : ι→ℤ) : M→ₗ[ℤ] ∀ i,ZMod (a i).natAbs where
  toFun x i := (B.repr x i:ZMod (a i).natAbs)
  map_add' x y := funext fun i=>by simp
  map_smul' n x := funext fun i=>by
    change (B.repr (n • x) i:ZMod (a i).natAbs)=n • (B.repr x i:ZMod (a i).natAbs)
    rw [map_smul,Finsupp.smul_apply,zsmul_eq_mul,zsmul_eq_mul,Int.cast_mul]
    rfl

theorem reduction_surj (B : Basis ι ℤ M) (a : ι→ℤ) :
    Function.Surjective (reduction B a) := by
  intro y
  let c (i : ι) : ℤ := (ZMod.intCast_surjective (y i)).choose
  refine ⟨B.equivFun.symm c,funext (fun i=>?_ )⟩
  change (B.equivFun (B.equivFun.symm c) i:ZMod (a i).natAbs)=y i
  rw [LinearEquiv.apply_symm_apply]
  exact (ZMod.intCast_surjective (y i)).choose_spec

theorem coordinate_diag {N : Submodule ℤ M} (B : Basis ι ℤ M) (C : Basis ι ℤ N)
    (a : ι→ℤ) (diag : ∀ i, (C i:M)=a i • B i) (c : ι→ℤ) (i : ι) :
    B.repr (∑ j,c j • (C j:M)) i=c i*a i := by
  rw [map_sum,Finset.sum_apply',Finset.sum_eq_single i]
  · simp [diag,Finsupp.smul_apply,smul_eq_mul]
  · intro j _ h
    simp [diag,Finsupp.smul_apply,Finsupp.single_apply,h,Ne.symm h]
  · simp

theorem ker_reduction {N : Submodule ℤ M} (B : Basis ι ℤ M) (C : Basis ι ℤ N)
    (a : ι→ℤ) (diag : ∀i,(C i:M)=a i • B i) : LinearMap.ker (reduction B a)=N := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro zero
    have divis (i : ι) : a i∣B.repr x i := by
      have e := congrFun zero i
      change (B.repr x i:ZMod (a i).natAbs)=0 at e
      exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _ ).mp e)
    let c (i : ι) := (divis i).choose
    have eq : (∑ j,c j • (C j:M))=x := by
      apply B.repr.injective
      ext i
      rw [coordinate_diag B C a diag]
      exact ((divis i).choose_spec.trans (mul_comm _ _)).symm
    rw [←eq]
    exact Submodule.sum_mem _ (fun i _=>N.smul_mem _ (C i).property)
  · intro hx
    let y : N := ⟨x,hx⟩
    have eq : (∑ j,C.repr y j • (C j:M))=x := by
      have e := congrArg (fun z : N=>N.subtype z) (C.sum_repr y)
      rw [map_sum] at e
      simpa only [map_zsmul, Submodule.subtype_apply] using e
    funext i
    change (B.repr x i:ZMod (a i).natAbs)=0
    rw [←eq,coordinate_diag B C a diag]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.natAbs_dvd.mpr (dvd_mul_left (a i) (C.repr y i))

theorem count_of_diagonal {N : Submodule ℤ M} (B : Basis ι ℤ M) (C : Basis ι ℤ N)
    (a : ι→ℤ) (diag : ∀i,(C i:M)=a i • B i) :
    Nat.card (M ⧸ N)=∏ i,(a i).natAbs := by
  classical
  have nz (i : ι) : a i≠0 := by
    intro e
    apply C.ne_zero i
    apply Subtype.ext
    rw [diag,e,zero_smul]
    rfl
  letI (i : ι) : NeZero (a i).natAbs := ⟨(Int.natAbs_pos.mpr (nz i)).ne'⟩
  let E := (reduction B a).quotKerEquivOfSurjective (reduction_surj B a)
  have h := Nat.card_congr E.toAddEquiv.toEquiv
  rw [ker_reduction B C a diag] at h
  rw [h,Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl (fun _ _=>ZMod.card _)

theorem matrix_diagonal {N : Submodule ℤ M} (B : Basis ι ℤ M) (C : Basis ι ℤ N)
    (a : ι→ℤ) (diag : ∀i,(C i:M)=a i • B i) :
    LinearMap.toMatrix C B (N.subtype)=Matrix.diagonal a := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change B.repr ((C j:M)) i=_
  rw [diag,map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases e : i=j
  · subst i
    simp
  · simp [e,Ne.symm e]

theorem count_det {N : Submodule ℤ M} (B : Basis ι ℤ M) (C : Basis ι ℤ N)
      (a : ι→ℤ) (diag : ∀i,(C i:M)=a i • B i) :
    Nat.card (M ⧸ N)=(LinearMap.toMatrix C B (N.subtype)).det.natAbs := by
  rw [count_of_diagonal B C a diag,matrix_diagonal B C a diag,Matrix.det_diagonal]
  exact (Int.natAbs_prod Finset.univ a).symm


/-- In any pair of integral bases of the same rank, the determinant's
absolute value is the cardinality of the actual lattice quotient. -/
theorem count_of_basis {N : Submodule ℤ M} (B : Basis ι ℤ M) (C : Basis ι ℤ N) :
    Nat.card (M ⧸ N)=(LinearMap.toMatrix C B (N.subtype)).det.natAbs := by
  classical
  obtain ⟨n,S⟩ := N.smithNormalForm B
  let e : Fin n ≃ ι := Equiv.ofBijective S.f
    ((Fintype.bijective_iff_injective_and_card S.f).mpr
      ⟨S.f.injective,Fintype.card_congr (S.bN.indexEquiv C)⟩)
  let C' := S.bN.reindex e
  let a (i : ι) := S.a (e.symm i)
  have diag (i : ι) : (C' i:M)=a i • S.bM i := by
    have h := S.snf (e.symm i)
    have ei : S.f (e.symm i)=i := e.apply_symm_apply i
    simpa only [C',Basis.reindex_apply] using h.trans
      (congrArg (a i • ·) (congrArg S.bM ei))
  let idM := LinearEquiv.refl ℤ M
  let idN := LinearEquiv.refl ℤ N
  have mcomp : LinearMap.toMatrix C B (N.subtype)=
      LinearMap.toMatrix C' B (N.subtype)*LinearMap.toMatrix C C' idN.toLinearMap := by
    simpa only [idN,LinearEquiv.refl_toLinearMap,LinearMap.comp_id]
      using LinearMap.toMatrix_comp C C' B (N.subtype) idN.toLinearMap
  have ncomp : LinearMap.toMatrix C' B (N.subtype)=
      LinearMap.toMatrix S.bM B idM.toLinearMap*LinearMap.toMatrix C' S.bM (N.subtype) := by
    simpa only [idM,LinearEquiv.refl_toLinearMap,LinearMap.id_comp]
      using LinearMap.toMatrix_comp C' S.bM B idM.toLinearMap (N.subtype)
  have dm := Int.isUnit_iff_natAbs_eq.mp (idM.isUnit_det S.bM B)
  have dn := Int.isUnit_iff_natAbs_eq.mp (idN.isUnit_det C C')
  rw [count_det S.bM C' a diag,mcomp,ncomp,Matrix.det_mul,Matrix.det_mul,
    Int.natAbs_mul,Int.natAbs_mul,dm,dn,one_mul,mul_one]

/-- A same-rank inclusion is finite index, including the rank zero case. -/
theorem count_pos {N : Submodule ℤ M} (B : Basis ι ℤ M) (C : Basis ι ℤ N) :
    0<Nat.card (M ⧸ N) := by
  classical
  obtain ⟨n,S⟩ := N.smithNormalForm B
  let e : Fin n ≃ ι := Equiv.ofBijective S.f
    ((Fintype.bijective_iff_injective_and_card S.f).mpr
      ⟨S.f.injective,Fintype.card_congr (S.bN.indexEquiv C)⟩)
  let C' := S.bN.reindex e
  let a (i : ι) := S.a (e.symm i)
  have diag (i : ι) : (C' i:M)=a i • S.bM i := by
    have h := S.snf (e.symm i)
    have ei : S.f (e.symm i)=i := e.apply_symm_apply i
    simpa only [C',Basis.reindex_apply] using h.trans
      (congrArg (a i • ·) (congrArg S.bM ei))
  rw [count_of_diagonal S.bM C' a diag]
  apply Finset.prod_pos
  intro i _
  apply Int.natAbs_pos.mpr
  intro zero
  apply C'.ne_zero i
  apply Subtype.ext
  rw [diag,zero,zero_smul]
  rfl

end LPPIntegerLatticeIndex

set_option linter.hashCommand false in
#print axioms LPPIntegerLatticeIndex.count_det

set_option linter.hashCommand false in
#print axioms LPPIntegerLatticeIndex.count_of_basis
set_option linter.hashCommand false in
#print axioms LPPIntegerLatticeIndex.count_pos
