module

public import LPPFrobeniusCycleDet

@[expose] public section

/-! Astra 6.2. The determinant of a permutation pullback splits over
its invariant fibres, and each transitive fibre contributes one cycle. -/
noncomputable section
namespace LPPOrbitProduct
open LPPFrobeniusGraph LPPFrobeniusCycleDet
open scoped BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 14000

private theorem detMatrix {T : Type*} [Fintype T] [DecidableEq T]
    (e : Equiv.Perm T) (t : ℂ) :
    LinearMap.det (1-t • pullback (K:=ℂ) e)=(matrix e t).det := by
  rw [←LinearMap.det_toMatrix (Pi.basisFun ℂ T),toMatrix,Matrix.det_transpose]

theorem det_transport {T U : Type*} [Fintype T] [Fintype U]
    (e : Equiv.Perm T) (f : Equiv.Perm U) (E : T≃U)
    (commutes : ∀ x,E (e x)=f (E x)) (t : ℂ) :
    LinearMap.det (1-t • pullback (K:=ℂ) e)=
      LinearMap.det (1-t • pullback (K:=ℂ) f) := by
  classical
  have same : (matrix f t).submatrix E E=matrix e t := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply,matrix,←commutes j,E.apply_eq_iff_eq]
  simp only [detMatrix]
  rw [←Matrix.det_submatrix_equiv_self E (matrix f t),same]

abbrev Fibre {T I : Type*} (label : T→I) (i : I) := {x : T // label x=i}

def fibrePerm {T I : Type*} (label : T→I) (e : Equiv.Perm T)
    (stable : ∀ x,label (e x)=label x) (i : I) : Equiv.Perm (Fibre label i) :=
  e.subtypeEquiv (fun x=>by rw [stable x])

theorem det_fibres {T I : Type*} [Fintype T] [Fintype I]
    (label : T→I) (e : Equiv.Perm T) (stable : ∀ x,label (e x)=label x) (t : ℂ) :
    LinearMap.det (1-t • pullback (K:=ℂ) e)=
      ∏ i : I,LinearMap.det (1-t • pullback (K:=ℂ) (fibrePerm label e stable i)) := by
  classical
  let order := Fintype.equivFin I
  letI : LinearOrder I := LinearOrder.lift' order order.injective
  have triangular : (matrix e t).BlockTriangular label := by
    intro x y h
    have ne : x≠y := fun eq=>h.ne (congrArg label eq).symm
    have ne' : x≠e y := fun eq=>h.ne ((congrArg label eq).trans (stable y)).symm
    simp [matrix,ne,ne']
  rw [detMatrix,triangular.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [detMatrix]
  congr 1
  apply Matrix.ext
  intro x y
  change matrix e t x.val y.val=matrix (fibrePerm label e stable i) t x y
  have diag : x=y ↔ x.val=y.val := ⟨congrArg Subtype.val,Subtype.ext⟩
  have permVal : (fibrePerm label e stable i y).val=e y.val := rfl
  have perm : x=fibrePerm label e stable i y ↔ x.val=e y.val := by
    rw [←permVal]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  simp only [matrix,diag,perm]

theorem det_orbits {T I : Type*} [Fintype T] [Fintype I]
    (label : T→I) (e : Equiv.Perm T) (stable : ∀ x,label (e x)=label x)
    (nonempty : ∀ i,Nonempty (Fibre label i))
    (orbit : ∀ i (x y : Fibre label i),∃ n : ℕ,((fibrePerm label e stable i)^n) x=y)
    (t : ℂ) :
    LinearMap.det (1-t • pullback (K:=ℂ) e)=∏ i : I,(1-t^Nat.card (Fibre label i)) := by
  classical
  rw [det_fibres label e stable t]
  apply Finset.prod_congr rfl
  intro i _
  letI := nonempty i
  rw [Nat.card_eq_fintype_card]
  exact det_cycle (fibrePerm label e stable i) (orbit i) t

private def sigmaFibre {I : Type*} (T : I→Type*) (i : I) :
    T i≃Fibre (fun x : Sigma T=>x.1) i where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun x := x.property ▸ x.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    cases h
    rfl

theorem det_sigma {I : Type*} [Fintype I] {T : I→Type*} [∀ i,Fintype (T i)]
    (e : ∀ i,Equiv.Perm (T i)) (t : ℂ) :
    LinearMap.det (1-t • pullback (K:=ℂ) (Equiv.sigmaCongrRight e))=
      ∏ i : I,LinearMap.det (1-t • pullback (K:=ℂ) (e i)) := by
  classical
  let label : Sigma T→I := Sigma.fst
  let stable (x : Sigma T) : label (Equiv.sigmaCongrRight e x)=label x := rfl
  rw [det_fibres label _ stable t]
  apply Finset.prod_congr rfl
  intro i _
  exact (det_transport (e i) (fibrePerm label _ stable i) (sigmaFibre T i) (fun _=>rfl) t).symm

theorem det_sum {T U : Type*} [Fintype T] [Fintype U]
    (e : Equiv.Perm T) (f : Equiv.Perm U) (t : ℂ) :
    LinearMap.det (1-t • pullback (K:=ℂ) (Equiv.sumCongr e f))=
      LinearMap.det (1-t • pullback (K:=ℂ) e)*LinearMap.det (1-t • pullback (K:=ℂ) f) := by
  classical
  have same : matrix (Equiv.sumCongr e f) t=
      Matrix.fromBlocks (matrix e t) 0 0 (matrix f t) := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [matrix,Equiv.sumCongr]
  simp only [detMatrix,same,Matrix.det_fromBlocks_zero₂₁]

end LPPOrbitProduct

set_option linter.hashCommand false in
#print axioms LPPOrbitProduct.det_orbits

set_option linter.hashCommand false in
#print axioms LPPOrbitProduct.det_sigma

set_option linter.hashCommand false in
#print axioms LPPOrbitProduct.det_sum
