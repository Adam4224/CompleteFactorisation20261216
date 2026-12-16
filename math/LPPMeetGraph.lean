module

public import LPPScalarEqualizer

@[expose] public section

/-! Astra 6.2. Restrict each vertex character to the actual intersection.
This gives a Frobenius-equivariant map on connected components. -/
noncomputable section
namespace LPPMeetGraph
open LPPActualFrobenius LPPFrobeniusGraph LPPReducedEvaluation
open scoped TensorProduct Classical

variable {A : Type*} [CommRing A] (q : ℕ) [Fact q.Prime] (B C : Subring A)

abbrev Hom (X : Type*) [CommRing X] := X→+*Closure q
abbrev D := ↥(B ⊓ C)
def left : D B C→+* B := Subring.inclusion inf_le_left
def right : D B C→+* C := Subring.inclusion inf_le_right

def graph : Incidence (Hom q A) (Hom q B) (Hom q C) :=
  ⟨fun x=>x.comp B.subtype,fun x=>x.comp C.subtype⟩

def vertex : Hom q B ⊕ Hom q C→Hom q (D B C) :=
  Sum.elim (fun x=>x.comp (left B C)) (fun x=>x.comp (right B C))

theorem respect {v w} (h : Relation.EqvGen (edgeRel (graph q B C)) v w) : vertex q B C v=vertex q B C w := by
  induction h with
  | rel u v h=>obtain ⟨e,rfl,rfl⟩:=h;rfl
  | refl=>rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ h₁ h₂=>exact h₁.trans h₂

def restrict : Components (graph q B C)→Hom q (D B C) :=
  Quotient.lift (vertex q B C) (fun _ _ h=>respect q B C h)

def groundAlgebra (X : Type*) [CommRing X] (zero : (q:X)=0) : Algebra (ZMod q) X :=
  (ZMod.castHom (ringChar.dvd zero) X).toAlgebra

def alg {X Y : Type*} [CommRing X] [CommRing Y] [Algebra (ZMod q) X] [Algebra (ZMod q) Y]
    (h : X→+*Y) : X→ₐ[ZMod q]Y where
  toRingHom:=h
  commutes' z:=DFunLike.congr_fun (Subsingleton.elim (h.comp (algebraMap (ZMod q) X)) (algebraMap (ZMod q) Y)) z

theorem evaluate_natural {X Y : Type*} [CommRing X] [CommRing Y] [Algebra (ZMod q) X]
    [Algebra (ZMod q) Y] (h : X→+*Y) (x : Closure q⊗[ZMod q]X) (f : Hom q Y) :
    tensorEval Y ((alg q h).toLinearMap.baseChange (Closure q) x) f=
      tensorEval X x (f.comp h) :=
  congrFun (LinearMap.congr_fun (natural X (alg q h)) x) f

theorem sub_reduced [IsReduced A] (S : Subring A) : IsReduced S :=
  ⟨fun _ hx=>Subtype.ext (IsReduced.eq_zero _ (hx.map S.subtype))⟩

theorem onto_of_pull_inj {X Y F : Type*} [Zero F] [One F] [NeZero (1:F)] (p : X→Y)
    (inj : Function.Injective (fun f : Y→F=>f ∘ p)) : Function.Surjective p := by
  classical
  intro y
  by_contra hn
  let f:=fun t : Y=>if t=y then (1:F) else 0
  have z : f ∘ p=(fun _ : Y=>(0:F)) ∘ p := by
    funext x;exact if_neg (fun h=>hn ⟨x,h⟩)
  have e:=congrFun (inj z) y
  exact (NeZero.ne (1:F)) (by simpa only [f,if_pos rfl] using e)

theorem hom_onto {X Y : Type*} [CommRing X] [CommRing Y] [Finite X] [Finite Y]
    [IsReduced X] [IsReduced Y] [Algebra (ZMod q) X] [Algebra (ZMod q) Y]
    (h : X→+*Y) (inj : Function.Injective h) :
    Function.Surjective (fun f : Hom q Y=>f.comp h) := by
  apply onto_of_pull_inj (F:=Closure q)
  intro u v e
  obtain ⟨x,rfl⟩:=(tensorEval_bijective (q:=q) X).2 u
  obtain ⟨y,rfl⟩:=(tensorEval_bijective (q:=q) X).2 v
  have eq : (alg q h).toLinearMap.baseChange (Closure q) x=(alg q h).toLinearMap.baseChange (Closure q) y := by
    apply (tensorEval_bijective (q:=q) Y).1
    funext f
    rw [evaluate_natural,evaluate_natural]
    exact congrFun e f
  rw [LPPScalarEqualizer.injective (F:=Closure q) (alg q h).toLinearMap inj eq]

end LPPMeetGraph
set_option linter.hashCommand false in
#print axioms LPPMeetGraph.hom_onto
