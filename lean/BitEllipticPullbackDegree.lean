module

public import BitRatFuncAllDegrees
public import EllipticShortFunctionField
public import FiniteDegreeAlongIsomorphisms

@[expose] public section

/-! Astra 6.2. The actual degree of a short-curve function-field map
is the degree of its descended abscissa. Field degree multiplies in
the literal tower of composed pullbacks. -/
noncomputable section
namespace BitEllipticPullbackDegree
open Polynomial EllipticShortFunctionField EllipticFrobeniusDegree
open EllipticCoordinateIsomorphism
open scoped Polynomial
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 18000

variable {K : Type*} [Field K]

lemma embed_constant (A B c : K) : embed A B (RatFunc.C c)=algebraMap K (F A B) c := by
  rw [show RatFunc.C c=algebraMap K[X] (RatFunc K) (C c) from rfl,embed_polynomial]
  change algebraMap (W A B).CoordinateRing (F A B) (base (W A B) (C c))=_
  rw [const_base]
  exact IsScalarTower.algebraMap_apply K (W A B).CoordinateRing (F A B) c |>.symm

lemma embed_x (A B : K) : embed A B (RatFunc.X : RatFunc K)=xField (W A B) := by
  rw [show (RatFunc.X : RatFunc K)=algebraMap K[X] (RatFunc K) X from rfl,embed_polynomial]
  change algebraMap (W A B).CoordinateRing (F A B) (base (W A B) X)=_
  rw [←x_base]

def rangeEquiv {D E : Type*} [Field D] [Field E] (f : D→+*E) : D≃+*f.fieldRange :=
  RingEquiv.ofBijective f.rangeRestrictField
    ⟨f.rangeRestrictField.injective,fun v=>by
      obtain ⟨w,h⟩ := RingHom.mem_fieldRange.mp v.2
      exact ⟨w,Subtype.ext h⟩⟩

theorem degree_comp {D E H : Type*} [Field D] [Field E] [Field H] (f : E→+*H) (g : D→+*E) :
    Module.finrank (f.comp g).fieldRange H=
      Module.finrank g.fieldRange E * Module.finrank f.fieldRange H := by
  let U := f.fieldRange
  let V := g.fieldRange
  let W := (f.comp g).fieldRange
  have mem (x : V) : f x.val∈W := by
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp x.2
    exact RingHom.mem_fieldRange.mpr ⟨z,by change f (g z)=f x.val; rw [hz]⟩
  have wle : W≤U := by
    intro x hx
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp hx
    exact RingHom.mem_fieldRange.mpr ⟨g z,hz⟩
  letI : Algebra V E := V.toAlgebra
  letI : Algebra U H := U.toAlgebra
  letI : Algebra W H := W.toAlgebra
  letI : Algebra W U := (Subfield.inclusion wle).toAlgebra
  letI : IsScalarTower W U H := IsScalarTower.of_algebraMap_eq (R:=W) (S:=U) (A:=H) fun _=>rfl
  let i : V→+*W := (f.comp V.subtype).codRestrict W mem
  have onto : Function.Surjective i := by
    intro x
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp x.2
    exact ⟨⟨g z,RingHom.mem_fieldRange.mpr ⟨z,rfl⟩⟩,Subtype.ext hz⟩
  let a : V≃+*W := RingEquiv.ofBijective i ⟨i.injective,onto⟩
  let b : E≃+*U := rangeEquiv f
  have compat (x : V) : b (algebraMap V E x)=algebraMap W U (a x) := Subtype.ext rfl
  have low : Module.finrank W U=Module.finrank V E :=
    (FiniteDegreeAlongIsomorphisms.actual a b compat).symm
  have tower := Module.finrank_mul_finrank W U H
  rw [low] at tower
  exact tower.symm

variable [IsAlgClosed K]
variable {A B C₀ D₀ : K} (f : F A B→+*F C₀ D₀) (r : RatFunc K)
variable (good : BitRatFuncAllDegrees.Nonconstant r)
variable (constants : ∀ c : K, f (algebraMap K (F A B) c)=algebraMap K (F C₀ D₀) c)
variable (abscissa : f (xField (W A B))=embed C₀ D₀ r)

include constants abscissa in
theorem restriction (s : RatFunc K) :
    f (embed A B s)=embed C₀ D₀ (BitRatFuncAllDegrees.substit r good s) := by
  have poly (P : K[X]) :
      f (embed A B (algebraMap K[X] (RatFunc K) P))=
        embed C₀ D₀ (RationalMapEmbedding.evalAt r P) := by
    refine Polynomial.induction_on' P (fun A B a b=>?_ ) (fun n c=>?_ )
    · rw [map_add,map_add,map_add,map_add,map_add,a,b]
    · rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,map_mul,map_mul,
        map_pow,map_pow,map_pow,map_pow,map_pow,RationalMapEmbedding.eval_C,
        RationalMapEmbedding.eval_X]
      change f (embed A B (RatFunc.C c)) * f (embed A B (RatFunc.X : RatFunc K))^n =
        embed C₀ D₀ (RatFunc.C c) * (embed C₀ D₀ r)^n
      rw [embed_constant,embed_constant,embed_x,abscissa,constants]
  rw [←RatFunc.num_div_denom s,map_div₀,map_div₀,map_div₀,map_div₀,
    BitRatFuncAllDegrees.poly,BitRatFuncAllDegrees.poly,poly,poly]

include good constants abscissa in
theorem actual : Module.finrank f.fieldRange (F C₀ D₀)=BitRatFuncAllDegrees.rationalHeight r := by
  let R := RatFunc K
  let T := F C₀ D₀
  let D : Subfield R := BitRatFuncAllDegrees.subfield r good
  let I := f.fieldRange
  letI : Algebra D R := D.toAlgebra
  letI : Algebra R T := EllipticShortFunctionField.viaAbscissa _ _
  let J := rangeEquiv f
  let e := BitRatFuncAllDegrees.transported r good
  let jD : D→+*T := (embed C₀ D₀).comp D.subtype
  letI : Algebra D T := jD.toAlgebra
  haveI : IsScalarTower D R T := IsScalarTower.of_algebraMap_eq (R:=D) (S:=R) (A:=T) fun _=>rfl
  let jI : D→+*I := (J.toRingHom.comp (embed A B)).comp e.symm.toRingHom
  letI : Algebra D I := jI.toAlgebra
  have compatibility (v : R) : (J (algebraMap R (F A B) v):T)=jD (e v) :=
    restriction f r good constants abscissa v
  haveI : IsScalarTower D I T := IsScalarTower.of_algebraMap_eq fun d=>by
    change jD d=(J (embed A B (e.symm d)):T)
    have h := compatibility (e.symm d)
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  have degreeR : Module.finrank R T=2 := EllipticShortFunctionField.degree _ _
  have degreeI : Module.finrank D I=2 := by
    have comm (v : R) : J (algebraMap R (F A B) v)=algebraMap D I (e v) := by
      change J (embed A B v)=J (embed A B (e.symm (e v)))
      rw [RingEquiv.symm_apply_apply]
    exact (FiniteDegreeAlongIsomorphisms.actual e J comm).symm.trans (EllipticShortFunctionField.degree _ _)
  have degreeD : Module.finrank D R=BitRatFuncAllDegrees.rationalHeight r :=
    BitRatFuncAllDegrees.actual r good
  have top := Module.finrank_mul_finrank D R T
  have mid := Module.finrank_mul_finrank D I T
  rw [degreeD,degreeR] at top
  rw [degreeI] at mid
  change Module.finrank I T=BitRatFuncAllDegrees.rationalHeight r
  omega

end BitEllipticPullbackDegree

set_option linter.hashCommand false in
#print axioms BitEllipticPullbackDegree.actual
set_option linter.hashCommand false in
#print axioms BitEllipticPullbackDegree.degree_comp
