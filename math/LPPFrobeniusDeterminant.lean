module

public import LPPDetCommuting

@[expose] public section

/-! Astra 6.2. Frobenius determinants obey the exact four-term incidence
identity used in the linear-algebra proof of LPP II Theorem 5.6. -/
noncomputable section
namespace LPPFrobeniusDeterminant
open LPPFrobeniusGraph
set_option maxHeartbeats 10500000
set_option maxRecDepth 15000

variable {E L R : Type*} (G : Incidence E L R) (A : Automorphism G)

def vertex : L⊕R→L⊕R := Equiv.sumCongr A.left A.right

theorem relation_map {x y : L⊕R} (h : edgeRel G x y) : edgeRel G (vertex G A x) (vertex G A y) := by
  rcases h with ⟨e,rfl,rfl⟩
  exact ⟨A.edge e, congrArg Sum.inl (A.left_eq e).symm,congrArg Sum.inr (A.right_eq e).symm⟩

def component : Components G→Components G :=
  Quotient.lift (fun x=>Quotient.mk _ (vertex G A x)) fun x y h=>Quotient.sound (by
    change Relation.EqvGen (edgeRel G) (vertex G A x) (vertex G A y)
    induction h with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (relation_map G A h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
    | trans _ _ _ _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂)

abbrev FVertex := (L⊕R)→ℂ
abbrev FEdge := E→ℂ
abbrev FComponent := Components G→ℂ

abbrev delta := difference (K:=ℂ) G

def atEdge (t : ℂ) : Module.End ℂ (FEdge (E:=E)) := 1-t • pullback A.edge

def atVertex (t : ℂ) : Module.End ℂ (FVertex (L:=L) (R:=R)) := 1-t • pullback (vertex G A)

def atComponent (t : ℂ) : Module.End ℂ (FComponent G) := 1-t • pullback (component G A)

theorem commute (t : ℂ) : (atEdge G A t).comp (delta G)=(delta G).comp (atVertex G A t) := by
  apply LinearMap.ext
  intro v
  have H := DFunLike.congr_fun (LPPFrobeniusGraph.commute (K:=ℂ) A) v
  change (delta G) v-t • pullback (K:=ℂ) A.edge ((delta G) v)=
    (delta G) (v-t • pullback (vertex G A) v)
  rw [map_sub,map_smul]
  unfold delta vertex
  exact congrArg (fun x=>(difference G) v-t • x) H

theorem kernel_conjugacy (t : ℂ) :
    (atVertex G A t).restrict (LPPDetCommuting.preserveKer (commute G A t)) =
      ((kernelEquiv (K:=ℂ) G).toLinearMap.comp (atComponent G A t)).comp
        (kernelEquiv (K:=ℂ) G).symm.toLinearMap := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext x
  rfl

theorem quotient_action (t : ℂ) :
    (LinearMap.range (delta G)).mapQ (LinearMap.range (delta G)) (atEdge G A t)
      (fun _ h=>LPPDetCommuting.preserveRange (commute G A t) _ h)=
    1-t • LPPFrobeniusGraph.action (K:=ℂ) A := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (delta G)) v
  change (LinearMap.range (delta G)).mkQ (x-t • pullback (K:=ℂ) A.edge x)=
    (LinearMap.range (delta G)).mkQ x-t •
      (LinearMap.range (delta G)).mkQ (pullback (K:=ℂ) A.edge x)
  rw [map_sub,map_smul]

theorem exactDeterminant [Fintype E] [Fintype L] [Fintype R] (t : ℂ) :
    LinearMap.det (atEdge G A t)*LinearMap.det (atComponent G A t)=
      LinearMap.det (atVertex G A t)*LinearMap.det (1-t • LPPFrobeniusGraph.action (K:=ℂ) A) := by
  have H := LPPDetCommuting.identity (commute G A t)
  have hdet := LinearMap.det_conj (atComponent G A t) (kernelEquiv (K:=ℂ) G)
  rw [kernel_conjugacy,LinearMap.comp_assoc,hdet,quotient_action] at H
  exact H

end LPPFrobeniusDeterminant

set_option linter.hashCommand false in
#print axioms LPPFrobeniusDeterminant.exactDeterminant
