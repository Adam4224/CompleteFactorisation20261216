module

public import EllipticVeluCurveEquation
public import EllipticShortFunctionField
public import RationalMapFiniteDegree
public import FiniteDegreeAlongIsomorphisms

@[expose] public section

/-! Astra 6.2. The actual Vélu coordinates induce a pullback between
short-curve function fields, with degree equal to the generated kernel's
cardinality. This is the finite extension used for the norm of a chord. -/
noncomputable section
namespace EllipticVeluFunctionField
open Polynomial EllipticFrobeniusDegree EllipticCoordinateIsomorphism
open EllipticAffinePoleShape EllipticShortFunctionField
open GuardedEllipticArithmetic EllipticVeluDescent EllipticVeluAbscissa EllipticVeluPolynomial
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open EllipticVeluSmoothCriterion (wronskian cubicNumerator)
open scoped Classical Polynomial Polynomial.Bivariate WeierstrassCurve.Affine
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 20000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]

abbrev C₀ := curve (coefficient a K) (coefficient b K)
abbrev C₁ := curve (coefficients G).1 (coefficients G).2
abbrev F₀ := (C₀ (a:=a) (b:=b) (K:=K)).FunctionField
abbrev F₁ := (C₁ G).FunctionField

def rationalX : RatFunc K :=
  algebraMap K[X] (RatFunc K) (num G)/algebraMap K[X] (RatFunc K) (den G)

private theorem den_monic : (den G).Monic := EllipticPoleSurjectivity.denominator_monic _ _

theorem rationalDegrees (two : (2:K)≠0) : (rationalX G).num.natDegree=(num G).natDegree ∧
    (rationalX G).denom.natDegree=(den G).natDegree := by
  have D0 := (den_monic G).ne_zero
  have N0 : num G≠0 := by
    intro z
    have h := dominant G
    rw [z,natDegree_zero] at h
    omega
  have cross : (rationalX G).num*den G=num G*(rationalX G).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff D0).mpr rfl
  have nc := EllipticVeluPolynomial.coprime G two
  have numDiv : num G∣(rationalX G).num := by
    apply nc.dvd_of_dvd_mul_right
    rw [cross]
    exact dvd_mul_right _ _
  have denDiv : den G∣(rationalX G).denom := by
    apply nc.symm.dvd_of_dvd_mul_right
    rw [mul_comm (rationalX G).denom,←cross]
    exact dvd_mul_left _ _
  have r0 : rationalX G≠0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero N0) (RatFunc.algebraMap_ne_zero D0)
  exact ⟨(natDegree_le_of_dvd (RatFunc.num_div_dvd _ D0) N0).antisymm
      (natDegree_le_of_dvd numDiv (RatFunc.num_ne_zero r0)),
    (natDegree_le_of_dvd (RatFunc.denom_div_dvd _ _) D0).antisymm
      (natDegree_le_of_dvd denDiv (rationalX G).denom_ne_zero)⟩

theorem rational_positive (two : (2:K)≠0) : 0<(rationalX G).intDegree := by
  unfold RatFunc.intDegree
  rw [(rationalDegrees G two).1,(rationalDegrees G two).2]
  have h := dominant G
  omega

abbrev srcPoly : K[X]→+*F₀ (a:=a) (b:=b) (K:=K) :=
  polyMap (coefficient a K) (coefficient b K)

abbrev srcEmbed : RatFunc K→+*F₀ (a:=a) (b:=b) (K:=K) :=
  embed (coefficient a K) (coefficient b K)

def pulledX : F₀ (a:=a) (b:=b) (K:=K) := srcEmbed (rationalX G)

def pulledY : F₀ (a:=a) (b:=b) (K:=K) :=
  yField (C₀ (a:=a) (b:=b) (K:=K))*
    (srcPoly (wronskian (num G) (den G))/(srcPoly (den G))^2)

private theorem x_shape : pulledX G=srcPoly (num G)/srcPoly (den G) := by
  unfold pulledX rationalX
  rw [map_div₀,embed_polynomial,embed_polynomial]

private theorem src_const (k : K) : srcPoly (a:=a) (b:=b) (C k)=constantField (C₀ (a:=a) (b:=b)) k := by
  change (coordMap (coefficient a K) (coefficient b K)) (base (C₀ (a:=a) (b:=b)) (C k))=_
  rw [const_base]
  rfl

def rationalSubstitution (two : (2:K)≠0) : RatFunc K→+*F₀ (a:=a) (b:=b) (K:=K) :=
  srcEmbed.comp (RationalMapEmbedding.substit (rationalX G) (rational_positive G two))

def polynomialSubstitution (two : (2:K)≠0) : K[X]→+*F₀ (a:=a) (b:=b) (K:=K) :=
  (rationalSubstitution G two).comp (algebraMap K[X] (RatFunc K))

private theorem polynomial_eval (two : (2:K)≠0) (P : K[X]) :
    polynomialSubstitution G two P=P.eval₂ (constantField (C₀ (a:=a) (b:=b))) (pulledX G) := by
  refine Polynomial.induction_on' P (fun A B ha hb=>?_) (fun n k=>?_)
  · rw [map_add,eval₂_add,ha,hb]
  · rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    simp only [polynomialSubstitution,rationalSubstitution,RingHom.comp_apply,RationalMapEmbedding.poly,
      RationalMapEmbedding.eval_C,RationalMapEmbedding.eval_X,pulledX]
    congr 1
    rw [show (RatFunc.C k : RatFunc K)=algebraMap K[X] (RatFunc K) (C k) from rfl,
      embed_polynomial,src_const]

variable (source : (model a b).Δ≠0) (two : (2:K)≠0)

include source in
private theorem y_shape : (pulledY G)^2=polynomialSubstitution G two (cubic (coefficients G).1 (coefficients G).2) := by
  rw [polynomial_eval]
  simp only [cubic,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,pulledY,mul_pow,y_square_field,embed_polynomial,x_shape]
  let A := srcPoly (a:=a) (b:=b) (C (coefficients G).1)
  let B := srcPoly (a:=a) (b:=b) (C (coefficients G).2)
  let N := srcPoly (a:=a) (b:=b) (num G)
  let D := srcPoly (a:=a) (b:=b) (den G)
  let J := srcPoly (a:=a) (b:=b) (wronskian (num G) (den G))
  let S := srcPoly (a:=a) (b:=b) (shortCubic (coefficient a K) (coefficient b K))
  rw [←src_const (a:=a) (b:=b),←src_const (a:=a) (b:=b)]
  change S*(J/D^2)^2=(N/D)^3+A*(N/D)+B
  have D0 : D≠0 := by
    rw [show D=srcEmbed (a:=a) (b:=b) (algebraMap K[X] (RatFunc K) (den G)) from (embed_polynomial _ _ _).symm]
    intro z
    exact (RatFunc.algebraMap_ne_zero (den_monic G).ne_zero)
      ((srcEmbed (a:=a) (b:=b)).injective (z.trans (map_zero _).symm))
  have eq : S*J^2=D*(N^3+A*N*D^2+B*D^3) := by
    have e := EllipticVeluCurveEquation.equation G source two
    unfold CurveEquation at e
    have pull := congrArg (srcPoly (a:=a) (b:=b)) e
    simpa only [cubicNumerator,map_mul,map_add,map_pow,S,J,D,N,A,B] using pull
  calc
    _ = (S*J^2)/D^4 := by rw [div_pow,←mul_div_assoc,←pow_mul]
    _ = _ := by rw [eq]; field_simp [D0] <;> ring

include source in
theorem pulledEquation :
    ((C₁ G).polynomial).eval₂ (polynomialSubstitution G two) (pulledY G)=0 := by
  have e : (C₁ G).polynomial=(X:K[X][X])^2-C (cubic (coefficients G).1 (coefficients G).2) := by
    simp only [C₁,curve,model,WeierstrassCurve.toAffine,polynomial,cubic,C_0,zero_mul,add_zero]
  rw [e,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,y_shape G source two,sub_self]

def coordinatePullback : (C₁ G).CoordinateRing→+*F₀ (a:=a) (b:=b) (K:=K) :=
  AdjoinRoot.lift (polynomialSubstitution G two) (pulledY G) (pulledEquation G source two)

private theorem coordinate_base (P : K[X]) :
    coordinatePullback G source two (base (C₁ G) P)=polynomialSubstitution G two P :=
  AdjoinRoot.lift_of _

private theorem coordinate_y :
    coordinatePullback G source two (y (C₁ G))=pulledY G := by
  rw [y_basis]
  exact AdjoinRoot.lift_root _

theorem coordinateInjective : Function.Injective (coordinatePullback G source two) := by
  let f := coordinatePullback G source two
  let j := rationalSubstitution G two
  let ordinateValue := pulledY G
  suffices zero : ∀ v : (C₁ G).CoordinateRing, f v=0 → v=0 by
    intro v w h
    exact sub_eq_zero.mp (zero (v-w) (by rw [map_sub,h,sub_self]))
  intro v h
  obtain ⟨P,Q,e⟩ := exists_smul_basis_eq v
  change write (C₁ G) P Q=v at e
  rw [←e,write_algebra,map_add,map_mul] at h
  have im (T : K[X]) : f (base (C₁ G) T)=j (algebraMap _ _ T) := coordinate_base G source two T
  rw [im,im,show f (y (C₁ G))=ordinateValue from coordinate_y G source two] at h
  by_cases q : Q=0
  · rw [q,map_zero,map_zero,zero_mul,add_zero] at h
    have k : P=0 := (RatFunc.algebraMap_injective K)
      ((j.injective (h.trans j.map_zero.symm)).trans (map_zero _).symm)
    rw [←e,k,q,write,zero_smul,zero_smul,add_zero]
  · exfalso
    let D := -algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
    have dd : ordinateValue=j D := by
      change ordinateValue=j (-algebraMap K[X] (RatFunc K) P/algebraMap K[X] (RatFunc K) Q)
      rw [map_div₀,map_neg,eq_div_iff]
      · rw [mul_comm]
        exact eq_neg_of_add_eq_zero_right h
      · exact fun z=>RatFunc.algebraMap_ne_zero q (j.injective (z.trans j.map_zero.symm))
    have yy : ordinateValue^2=j (cubicFunc (coefficients G).1 (coefficients G).2) := y_shape G source two
    have ee : D^2=cubicFunc (coefficients G).1 (coefficients G).2 := j.injective (by rw [map_pow,←dd,yy])
    exact notSquare _ _ D ee

def pullback : F₁ G→+*F₀ (a:=a) (b:=b) (K:=K) :=
  IsFractionRing.lift (coordinateInjective G source two)

theorem pullback_y : pullback G source two (yField (C₁ G))=pulledY G := by
  rw [pullback,IsFractionRing.lift_algebraMap,coordinate_y]

private theorem pullback_poly (P : K[X]) :
    pullback G source two (embed (coefficients G).1 (coefficients G).2 (algebraMap K[X] (RatFunc K) P))=
      rationalSubstitution G two (algebraMap K[X] (RatFunc K) P) := by
  rw [embed_polynomial]
  change IsFractionRing.lift _ (algebraMap (C₁ G).CoordinateRing (F₁ G) (base (C₁ G) P))=_
  rw [IsFractionRing.lift_algebraMap,coordinate_base] <;> rfl

theorem restriction :
    (pullback G source two).comp (embed (coefficients G).1 (coefficients G).2)=rationalSubstitution G two := by
  apply RingHom.ext
  intro r
  change pullback G source two (embed (coefficients G).1 (coefficients G).2 r)=rationalSubstitution G two r
  rw [←RatFunc.num_div_denom r,map_div₀,map_div₀,map_div₀,pullback_poly,pullback_poly]

theorem pullback_x : pullback G source two (xField (C₁ G))=pulledX G := by
  have h := pullback_poly G source two (X:K[X])
  rw [embed_polynomial] at h
  change pullback G source two (algebraMap (C₁ G).CoordinateRing (F₁ G) (base (C₁ G) X))=
    polynomialSubstitution G two X at h
  rw [←x_base,polynomial_eval,eval₂_X] at h
  exact h

theorem pullback_constant (c : K) :
    pullback G source two (constantField (C₁ G) c)=constantField (C₀ (a:=a) (b:=b)) c := by
  have h := pullback_poly G source two (C c)
  rw [embed_polynomial] at h
  change pullback G source two (algebraMap (C₁ G).CoordinateRing (F₁ G) (base (C₁ G) (C c)))=
    polynomialSubstitution G two (C c) at h
  rw [const_base,polynomial_eval,eval₂_C] at h
  exact h

def pullbackEquiv : F₁ G≃+*(pullback G source two).fieldRange :=
  RingEquiv.ofBijective (pullback G source two).rangeRestrictField
    ⟨(pullback G source two).rangeRestrictField.injective,fun z=>by
      obtain ⟨v,e⟩:=RingHom.mem_fieldRange.mp z.2
      exact ⟨v,Subtype.ext e⟩⟩

theorem degree :
    Module.finrank (pullback G source two).fieldRange (F₀ (a:=a) (b:=b) (K:=K)) =
      Nat.card G := by
  let B := RatFunc K
  let T := F₀ (a:=a) (b:=b) (K:=K)
  let r := rationalX G
  let good := rational_positive G two
  let D : Subfield B := RationalMapEmbedding.subfield r good
  let I := (pullback G source two).fieldRange
  letI : Algebra D B := D.toAlgebra
  letI : Algebra B T := EllipticShortFunctionField.viaAbscissa _ _
  let J := pullbackEquiv G source two
  let e := RationalMapEmbedding.transported r good
  let jD : D →+* T := srcEmbed.comp (Subfield.subtype D)
  letI : Algebra D T := jD.toAlgebra
  haveI : IsScalarTower D B T := IsScalarTower.of_algebraMap_eq (R:=D) (S:=B) (A:=T) fun _=>rfl
  let jI : D →+* I := (J.toRingHom.comp (embed (coefficients G).1 (coefficients G).2)).comp e.symm.toRingHom
  letI : Algebra D I := jI.toAlgebra
  have compatibility (v : B) :
      (J (algebraMap B (F₁ G) v):T) = jD (e v) := by
    change pullback G source two (embed (coefficients G).1 (coefficients G).2 v) =
      rationalSubstitution G two v
    exact DFunLike.congr_fun (restriction G source two) v
  haveI : IsScalarTower D I T := IsScalarTower.of_algebraMap_eq fun d=>by
    change jD d=(J (embed (coefficients G).1 (coefficients G).2 (e.symm d)):T)
    have h := compatibility (e.symm d)
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  have degreeB : Module.finrank B T=2 := EllipticShortFunctionField.degree _ _
  have degreeI : Module.finrank D I=2 := by
    have comm (v : B) : J (algebraMap B (F₁ G) v) = algebraMap D I (e v) := by
      change J (embed (coefficients G).1 (coefficients G).2 v) =
        J (embed (coefficients G).1 (coefficients G).2 (e.symm (e v)))
      rw [RingEquiv.symm_apply_apply]
    exact (FiniteDegreeAlongIsomorphisms.actual e J comm).symm.trans (EllipticShortFunctionField.degree _ _)
  have degreeD : Module.finrank D B=Nat.card G :=
    (RationalMapFiniteDegree.actual r good).trans
      ((rationalDegrees G two).1.trans (EllipticVeluPolynomial.degree G two))
  have top := Module.finrank_mul_finrank D B T
  have mid := Module.finrank_mul_finrank D I T
  rw [degreeD,degreeB] at top
  rw [degreeI] at mid
  change Module.finrank I T=Nat.card G
  omega

end EllipticVeluFunctionField
set_option linter.hashCommand false in
#print axioms EllipticVeluFunctionField.restriction
set_option linter.hashCommand false in
#print axioms EllipticVeluFunctionField.degree
