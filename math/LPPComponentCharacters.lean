module

public import LPPMeetGraph

@[expose] public section

/-! Astra 6.2. Components of the conductor incidence graph are precisely
the characters of the intersection. Equal edge values descend through
the exact scalar-extended square, including zero and disconnected rings. -/
noncomputable section
namespace LPPComponentCharacters
open LPPActualFrobenius LPPFrobeniusGraph LPPReducedEvaluation LPPMeetGraph
open scoped TensorProduct Classical
variable {A : Type*} [CommRing A] [Finite A] [IsReduced A] {q : ℕ} [Fact q.Prime]
variable (B C : Subring A) (zero : (q:A)=0)

include zero

private theorem subzero (S : Subring A) : (q:S)=0 := Subtype.ext zero

theorem descend (u : Hom q B→Closure q) (v : Hom q C→Closure q)
    (edges : ∀ e : Hom q A,u (e.comp B.subtype)=v (e.comp C.subtype)) :
    ∃ h : Hom q (D B C)→Closure q,
      (∀ f : Hom q B,h (f.comp (left B C))=u f) ∧
      (∀ f : Hom q C,h (f.comp (right B C))=v f) := by
  letI : Algebra (ZMod q) A:=groundAlgebra q A zero
  letI : Algebra (ZMod q) B:=groundAlgebra q B (subzero zero B)
  letI : Algebra (ZMod q) C:=groundAlgebra q C (subzero zero C)
  letI : Algebra (ZMod q) (D B C):=groundAlgebra q _ (subzero zero (B⊓C))
  letI : Module (ZMod q) B := Algebra.toModule
  letI : Module (ZMod q) C := Algebra.toModule
  letI : Module (ZMod q) (D B C) := Algebra.toModule
  let l:=(alg q B.subtype).toLinearMap
  let r:=(alg q C.subtype).toLinearMap
  let b:=(alg q (left B C)).toLinearMap
  let c:=(alg q (right B C)).toLinearMap
  obtain ⟨x,hx⟩:=tensorEval_surj (q:=q) B u
  obtain ⟨y,hy⟩:=tensorEval_surj (q:=q) C v
  have agree : l.baseChange (Closure q) x = r.baseChange (Closure q) y := by
    apply (tensorEval_bijective (q:=q) A).1
    funext e
    rw [evaluate_natural,evaluate_natural,hx,hy]
    exact edges e
  have base (x:B) (y:C) : l x=r y ↔ ∃ z,b z=x ∧ c z=y := by
    constructor
    · intro eq
      have zz : (x:A)=(y:A):=eq
      refine ⟨⟨(x:A),x.2,zz.symm ▸ y.2⟩,rfl,Subtype.ext zz⟩
    · rintro ⟨z,rfl,rfl⟩;rfl
  obtain ⟨z,zx,zy⟩:=LPPScalarEqualizer.pair l r b c base x y agree
  refine ⟨tensorEval (D B C) z,fun f=>?_,fun f=>?_⟩
  · rw [←evaluate_natural q (left B C),show (alg q (left B C)).toLinearMap.baseChange (Closure q) z=x from zx,hx]
  · rw [←evaluate_natural q (right B C),show (alg q (right B C)).toLinearMap.baseChange (Closure q) z=y from zy,hy]

theorem onto : Function.Surjective (restrict q B C) := by
  letI : Algebra (ZMod q) B:=groundAlgebra q B (subzero zero B)
  letI : Algebra (ZMod q) (D B C):=groundAlgebra q _ (subzero zero (B⊓C))
  letI : IsReduced B:=sub_reduced B
  letI : IsReduced (D B C):=sub_reduced (B⊓C)
  intro v
  obtain ⟨f,eq⟩:=hom_onto q (left B C) (fun _ _ h=>Subtype.ext (congrArg (fun t:B=>(t:A)) h)) v
  exact ⟨Quotient.mk _ (Sum.inl f),eq⟩

theorem functions (f : Components (graph q B C)→Closure q) :
    ∃ h : Hom q (D B C)→Closure q, ∀ t,h (restrict q B C t)=f t := by
  let u:=fun v : Hom q B=>f (Quotient.mk _ (Sum.inl v))
  let v:=fun w : Hom q C=>f (Quotient.mk _ (Sum.inr w))
  have agree (e : Hom q A) : u (e.comp B.subtype)=v (e.comp C.subtype) :=
    congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩))
  obtain ⟨h,a,b⟩:=descend B C zero u v agree
  refine ⟨h,fun t=>Quotient.inductionOn t ?_⟩
  intro s
  cases s with
  | inl x=>exact a x
  | inr y=>exact b y

theorem bijective : Function.Bijective (restrict q B C) := by
  refine ⟨?_,onto B C zero⟩
  classical
  intro x y eq
  let f:=fun z : Components (graph q B C)=>if z=x then (1:Closure q) else 0
  obtain ⟨h,all⟩:=functions B C zero f
  have E: f x=f y:= (all x).symm.trans ((congrArg h eq).trans (all y))
  by_contra hn
  exact one_ne_zero (by simpa only [f,if_pos rfl,if_neg (Ne.symm hn)] using E)

def equiv : Components (graph q B C)≃Hom q (D B C) :=
  Equiv.ofBijective _ (bijective B C zero)

end LPPComponentCharacters
set_option linter.hashCommand false in
#print axioms LPPComponentCharacters.bijective
