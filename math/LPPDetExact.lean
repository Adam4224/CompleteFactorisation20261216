module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-! Astra 6.2. Determinants on an invariant subspace and its quotient.
This gives the exact multiplicative identity needed for the Frobenius
incidence sequence in LPP II Theorem 5.6. -/
noncomputable section
namespace LPPDetExact
open Module
open scoped BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 14000

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (S : Submodule K V)

def retraction (s : V ⧸ S→ₗ[K] V) (hs : S.mkQ.comp s=LinearMap.id) : V→ₗ[K] S :=
  (LinearMap.id - s.comp S.mkQ).codRestrict S (fun x=>by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (x-s (S.mkQ x))=0
    rw [map_sub,show S.mkQ (s (S.mkQ x))=S.mkQ x from DFunLike.congr_fun hs _,sub_self])

def splitting (s : V ⧸ S→ₗ[K] V) (hs : S.mkQ.comp s=LinearMap.id) :
    V ≃ₗ[K] S×(V ⧸ S) := by
  refine LinearEquiv.ofLinear ((retraction S s hs).prod S.mkQ) (S.subtype.coprod s) ?_ ?_
  · apply LinearMap.ext
    rintro ⟨x,y⟩

    have x0 : S.mkQ x=0 := (Submodule.Quotient.mk_eq_zero S).mpr x.property
    have hy : S.mkQ (s y)=y := DFunLike.congr_fun hs y
    have hxy : S.mkQ ((x:V)+s y)=y := by rw [map_add,x0,hy,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change ((x:V)+s y)-s (S.mkQ ((x:V)+s y))=x
      rw [hxy,add_sub_cancel_right]
    · exact hxy
  · apply LinearMap.ext
    intro x
    change (x-s (S.mkQ x))+s (S.mkQ x)=x
    exact sub_add_cancel _ _

variable [FiniteDimensional K V]

theorem determinant (f : V→ₗ[K] V) (invariant : ∀ x∈S,f x∈S) :
    LinearMap.det f =
      LinearMap.det (f.restrict invariant) *
      LinearMap.det (S.mapQ S f (fun _ h=>invariant _ h)) := by
  classical
  obtain ⟨s,hs⟩ := S.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective S))
  let E := splitting S s hs
  let P := Module.finBasis K S
  let Q := Module.finBasis K (V ⧸ S)
  let g := E.conj f
  let g₁ := f.restrict invariant
  let g₂ := S.mapQ S f (fun _ h=>invariant _ h)
  let g₁₂ := ((LinearMap.fst K S (V ⧸ S)).comp g).comp (LinearMap.inr K S (V ⧸ S))
  have points₁ (x : S) : g (x,0)=(g₁ x,0) := by
    have x0 : S.mkQ (f x)=0 := (Submodule.Quotient.mk_eq_zero S).mpr (invariant x x.property)
    change (retraction S s hs (f ((x:V)+s 0)),S.mkQ (f ((x:V)+s 0)))=(g₁ x,0)
    rw [map_zero,add_zero]
    apply Prod.ext
    · apply Subtype.ext
      change f x-s (S.mkQ (f x))=f x
      rw [x0,map_zero,sub_zero]
    · exact x0
  have points₂ (y : V ⧸ S) : (g (0,y)).2=g₂ y := by
    change S.mkQ (f ((0:V)+s y))=_
    rw [zero_add]
    have h : S.mkQ (s y)=y := DFunLike.congr_fun hs y
    have H : g₂ (S.mkQ (s y))=S.mkQ (f (s y)) := rfl
    rw [h] at H
    exact H.symm
  have mat : LinearMap.toMatrix (P.prod Q) (P.prod Q) g =
      Matrix.fromBlocks (LinearMap.toMatrix P P g₁) (LinearMap.toMatrix Q P g₁₂) 0
        (LinearMap.toMatrix Q Q g₂) := by
    ext (i|i) (j|j)
    · rw [Matrix.fromBlocks_apply₁₁,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.prod_repr_inl]
      simp only [Basis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,Matrix.zero_apply]
      change P.repr (g (P j,0)).1 i=P.repr (g₁ (P j)) i
      rw [points₁]
    · rw [Matrix.fromBlocks_apply₁₂,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.prod_repr_inl]
      simp only [Basis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,Matrix.zero_apply]
      rfl
    · rw [Matrix.fromBlocks_apply₂₁,LinearMap.toMatrix_apply,Basis.prod_repr_inr]
      simp only [Basis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,Matrix.zero_apply]
      change Q.repr (g (P j,0)).2 i=0
      rw [points₁]
      simp
    · rw [Matrix.fromBlocks_apply₂₂,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.prod_repr_inr]
      simp only [Basis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,Matrix.zero_apply]
      change Q.repr (g (0,Q j)).2 i=Q.repr (g₂ (Q j)) i
      rw [points₂]
  have final := congrArg Matrix.det mat
  rw [Matrix.det_fromBlocks_zero₂₁,LinearMap.det_toMatrix,LinearMap.det_toMatrix,
    LinearMap.det_toMatrix] at final
  change LinearMap.det (E.conj f)=_ at final
  change LinearMap.det ((E:V→ₗ[K] S×(V ⧸ S)) ∘ₗ f ∘ₗ (E.symm:(S×(V ⧸ S))→ₗ[K] V))=_ at final
  rw [LinearMap.det_conj] at final
  exact final

end LPPDetExact

set_option linter.hashCommand false in
#print axioms LPPDetExact.determinant
