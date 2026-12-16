module

public import CantorPointCountFibres
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-! Astra 6.2. Affine changes of variables on raw squarefree quintics
preserve the two executable point counts, including the quadratic extension. -/
noncomputable section
namespace CantorRawQuinticOrbit
open Polynomial CantorPointCountBase
open scoped Polynomial Classical

variable {K L : Type*} [Field K] [Field L]

abbrev Move (K : Type*) [Field K] := Kˣ × Kˣ × K

def linear (m : Move K) : K[X] := C (m.2.1:K)*X + C m.2.2

def transform (m : Move K) (f : K[X]) : K[X] :=
  C ((m.1:K)^2) * f.comp (linear m)

def moveMap (g : K →+* L) (m : Move K) : Move L :=
  (Units.map g.toMonoidHom m.1,Units.map g.toMonoidHom m.2.1,g m.2.2)

def compose (m n : Move K) : Move K :=
  (m.1*n.1,m.2.1*n.2.1,(m.2.1:K)*n.2.2+m.2.2)

def reverse (m : Move K) : Move K :=
  (m.1⁻¹,m.2.1⁻¹,-((m.2.1:K)⁻¹*m.2.2))

def identity : Move K := (1,1,0)

theorem composeLeft (m : Move K) : compose (reverse m) m=identity := by
  rcases m with ⟨u,v,w⟩
  simp [compose,reverse,identity,Units.val_inv_eq_inv_val]

theorem composeRight (m : Move K) : compose m (reverse m)=identity := by
  rcases m with ⟨u,v,w⟩
  simp [compose,reverse,identity,Units.val_inv_eq_inv_val,←mul_assoc]

theorem composeAssoc (m n k : Move K) :
    compose (compose m n) k=compose m (compose n k) := by
  rcases m with ⟨u,v,w⟩
  rcases n with ⟨u',v',w'⟩
  rcases k with ⟨u'',v'',w''⟩
  simp only [compose,Units.val_mul,mul_assoc,mul_add,add_assoc]

theorem identityLeft (m : Move K) : compose identity m=m := by
  rcases m with ⟨u,v,w⟩
  simp [compose,identity]

theorem identityRight (m : Move K) : compose m identity=m := by
  rcases m with ⟨u,v,w⟩
  simp [compose,identity]

theorem linearIdentity : linear (identity : Move K)=X := by simp [linear,identity]

theorem linearCompose (m n : Move K) : (linear m).comp (linear n)=linear (compose m n) := by
  simp only [linear,compose,add_comp,mul_comp,C_comp,X_comp,Units.val_mul,map_mul,map_add]
  ring

theorem transformCompose (m n : Move K) (f : K[X]) :
    transform n (transform m f)=transform (compose m n) f := by
  simp only [transform,mul_comp,C_comp,comp_assoc,linearCompose,compose,Units.val_mul,
    map_pow,map_mul,pow_comp]
  ring

theorem transformIdentity (f : K[X]) : transform identity f=f := by
  simp [transform,identity,linear]

theorem transformMap (g : K→+*L) (m : Move K) (f : K[X]) :
    (transform m f).map g=transform (moveMap g m) (f.map g) := by
  simp [transform,moveMap,linear,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul]

theorem degree (m : Move K) (f : K[X]) :
    (transform m f).natDegree=f.natDegree := by
  have ln : (linear m).natDegree=1 := natDegree_linear (Units.ne_zero _)
  rw [transform,natDegree_C_mul (pow_ne_zero _ (Units.ne_zero _)),natDegree_comp,ln,mul_one]

private theorem scalarUnit (m : Move K) : IsUnit (C (((m.1:K)^2)) : K[X]) := by
  exact (pow_ne_zero _ (Units.ne_zero m.1)).isUnit.map (C : K→+*K[X])

theorem squarefree (m : Move K) {f : K[X]} (sf : Squarefree f) :
    Squarefree (transform m f) := by
  have linearInv : (linear m).comp (linear (reverse m))=X :=
    (linearCompose m (reverse m)).trans (by rw [composeRight,linearIdentity])
  have invLinear : (linear (reverse m)).comp (linear m)=X :=
    (linearCompose (reverse m) m).trans (by rw [composeLeft,linearIdentity])
  have cs : Squarefree (f.comp (linear m)) := by
    intro q h
    have mapped := _root_.map_dvd (compRingHom (linear (reverse m))) h
    simp only [map_mul,coe_compRingHom_apply,comp_assoc,linearInv,comp_X] at mapped
    have unit := (sf _ mapped).map (compRingHom (linear m))
    simpa only [coe_compRingHom_apply,comp_assoc,invLinear,comp_X] using unit
  exact (squarefree_mul_iff).mpr ⟨(scalarUnit m).isRelPrime_left,(scalarUnit m).squarefree,cs⟩

theorem evalTransform (m : Move K) (f : K[X]) (x : K) :
    (transform m f).eval x=(m.1:K)^2 * f.eval ((m.2.1:K)*x+m.2.2) := by
  simp [transform,linear,eval_comp]

def pointForward (m : Move K) (f : K[X]) :
    AffinePoint (transform m f) → AffinePoint f := fun P =>
  ⟨((m.2.1:K)*P.1.1+m.2.2,(m.1:K)⁻¹*P.1.2),by
    have h := P.2
    rw [evalTransform] at h
    dsimp only
    rw [mul_pow,h,←mul_assoc,←mul_pow,inv_mul_cancel₀ (Units.ne_zero _),one_pow,one_mul]⟩

def pointBackward (m : Move K) (f : K[X]) :
    AffinePoint f → AffinePoint (transform m f) := fun P =>
  ⟨((m.2.1:K)⁻¹*(P.1.1-m.2.2),(m.1:K)*P.1.2),by
    dsimp only
    rw [evalTransform,mul_pow,←mul_assoc,mul_inv_cancel₀ (Units.ne_zero _),one_mul,
      sub_add_cancel,P.2]⟩

def pointEquiv (m : Move K) (f : K[X]) : AffinePoint (transform m f) ≃ AffinePoint f where
  toFun := pointForward m f
  invFun := pointBackward m f
  left_inv P := by
    apply Subtype.ext
    apply Prod.ext
    · simp [pointForward,pointBackward,←mul_assoc,Units.ne_zero]
    · simp [pointForward,pointBackward,←mul_assoc,Units.ne_zero]
  right_inv P := by
    apply Subtype.ext
    apply Prod.ext
    · simp [pointForward,pointBackward,←mul_assoc,Units.ne_zero]
    · simp [pointForward,pointBackward,←mul_assoc,Units.ne_zero]

theorem sameCounts {p : ℕ} [Fact p.Prime] [NeZero p]
    (m : Move (CantorPointCountField.Base p)) (f : (CantorPointCountField.Base p)[X]) :
    CantorPointCountFibres.projectiveCountOne (transform m f)=
      CantorPointCountFibres.projectiveCountOne f ∧
    CantorPointCountFibres.projectiveCountTwo (transform m f)=
      CantorPointCountFibres.projectiveCountTwo f := by
  constructor
  · unfold CantorPointCountFibres.projectiveCountOne
    rw [Nat.card_congr (pointEquiv m f)]
  · unfold CantorPointCountFibres.projectiveCountTwo
    change Nat.card (AffinePoint ((transform m f).map (CantorPointCountField.lift p)))+1=
      Nat.card (AffinePoint (f.map (CantorPointCountField.lift p)))+1
    rw [transformMap,Nat.card_congr (pointEquiv _ _)]

end CantorRawQuinticOrbit
#print axioms CantorRawQuinticOrbit.degree
#print axioms CantorRawQuinticOrbit.squarefree
#print axioms CantorRawQuinticOrbit.sameCounts
