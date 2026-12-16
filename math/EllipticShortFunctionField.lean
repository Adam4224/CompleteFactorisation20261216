module

public import EllipticFrobeniusDegree
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-! Astra 6.2. The literal short-curve function field is quadratic over
its abscissa field, over the same coefficient field as the geometric
points. This is the source and target field calculation for Vélu. -/
noncomputable section
namespace EllipticShortFunctionField
open Polynomial EllipticFrobeniusDegree EllipticAffinePoleShape EllipticCoordinateIsomorphism
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial
set_option maxHeartbeats 9500000
set_option maxRecDepth 15000

variable {K : Type*} [Field K] (A B : K)

abbrev W := curve A B
abbrev F := (W A B).FunctionField
abbrev coordMap : (W A B).CoordinateRing→+*F A B := algebraMap _ _
abbrev polyMap : K[X]→+*F A B := (coordMap A B).comp (base (W A B))

private theorem polyInjective : Function.Injective (polyMap A B) := by
  intro P Q eq
  have e := (IsFractionRing.injective (W A B).CoordinateRing (F A B)) eq
  have shape (R : K[X]) : write (W A B) R 0=base (W A B) R := by
    rw [write_algebra,map_zero,zero_mul,add_zero]
  exact (write_injective _ ((shape P).trans (e.trans (shape Q).symm))).1

theorem safe : nonZeroDivisors K[X]≤(nonZeroDivisors (F A B)).comap (polyMap A B) := by
  intro P hp
  change polyMap A B P∈nonZeroDivisors _
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact fun e=>(mem_nonZeroDivisors_iff_ne_zero.mp hp)
    (polyInjective A B (e.trans (map_zero _).symm))

def embed : RatFunc K→+*F A B := RatFunc.liftRingHom (polyMap A B) (safe A B)

instance viaAbscissa : Algebra (RatFunc K) (F A B) := (embed A B).toAlgebra

theorem embed_polynomial (P : K[X]) :
    embed A B (algebraMap K[X] (RatFunc K) P)=polyMap A B P := by
  have e := RatFunc.liftRingHom_apply_div (polyMap A B) (safe A B) P 1
  simpa only [embed,map_one,div_one] using e

theorem cubic_degree : (cubic A B).natDegree=3 := by
  have low : (C A*X+C B).natDegree≤1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le A X).trans_eq natDegree_X) (by simp))
  unfold cubic
  rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

abbrev cubicFunc := algebraMap K[X] (RatFunc K) (cubic A B)

theorem notSquare (z : RatFunc K) : z^2≠cubicFunc A B := by
  have cf : cubicFunc A B≠0 := RatFunc.algebraMap_ne_zero (fun h=>by
    have e := cubic_degree A B
    rw [h,natDegree_zero] at e
    omega)
  intro eq
  have nz : z≠0 := fun h=>cf (by rw [←eq,h,zero_pow (by decide : 2≠0)])
  have d := congrArg RatFunc.intDegree eq
  change (z^2).intDegree=(cubicFunc A B).intDegree at d
  rw [pow_two,RatFunc.intDegree_mul nz nz,RatFunc.intDegree_polynomial,cubic_degree] at d
  omega

theorem y_square_field : (yField (W A B))^2=embed A B (cubicFunc A B) := by
  rw [embed_polynomial]
  have e := congrArg (coordMap A B) (y_square A B)
  simpa only [map_pow] using! e

theorem y_not_abscissa (z : RatFunc K) : embed A B z≠yField (W A B) := by
  intro e
  apply notSquare A B z
  apply (embed A B).injective
  rw [map_pow,e,y_square_field]

private def ordinatePolynomial : (RatFunc K)[X] := X^2-C (cubicFunc A B)

private theorem monic_ordinate : (ordinatePolynomial A B).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem irreducible_ordinate : Irreducible (ordinatePolynomial A B) := by
  classical
  have d : (ordinatePolynomial A B).natDegree=2 := natDegree_X_pow_sub_C (cubicFunc A B)
  refine ((monic_ordinate A B).irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr ?_
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro r hr
  have e := (mem_roots (monic_ordinate A B).ne_zero).mp hr
  unfold ordinatePolynomial IsRoot at e
  simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at e
  exact notSquare A B r e

private theorem ordinate_root : aeval (yField (W A B)) (ordinatePolynomial A B)=0 := by
  unfold ordinatePolynomial
  rw [map_sub,map_pow,aeval_X,aeval_C]
  change (yField (W A B))^2-embed A B (cubicFunc A B)=0
  rw [y_square_field,sub_self]

theorem generated :
    IntermediateField.adjoin (RatFunc K) ({yField (W A B)}:Set (F A B))=⊤ := by
  let L := IntermediateField.adjoin (RatFunc K) ({yField (W A B)}:Set (F A B))
  let c := coordMap A B
  have sy : yField (W A B) ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have pol (P : K[X]) : c (base (W A B) P)∈L := by
    have h := L.algebraMap_mem (algebraMap K[X] (RatFunc K) P)
    change embed A B (algebraMap K[X] (RatFunc K) P)∈L at h
    rwa [embed_polynomial] at h
  have gen (u : (W A B).CoordinateRing) : c u∈L := by
    obtain ⟨P,Q,e⟩ := exists_smul_basis_eq u
    change write (W A B) P Q=u at e
    rw [←e,write_algebra,map_add,map_mul]
    exact L.add_mem (pol P) (L.mul_mem (pol Q) sy)
  apply top_unique
  intro z _
  obtain ⟨⟨u,v⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (W A B).CoordinateRing) z
  change z*c v.val=c u at h
  have v0 : c v.val≠0 := fun ve=>
    (mem_nonZeroDivisors_iff_ne_zero.mp v.2) ((IsFractionRing.injective _ (F A B)) (ve.trans c.map_zero.symm))
  rw [←(div_eq_iff v0).mpr h.symm]
  exact L.div_mem (gen _) (gen _)

theorem degree : Module.finrank (RatFunc K) (F A B)=2 := by
  have int : IsIntegral (RatFunc K) (yField (W A B)) := ⟨_,monic_ordinate A B,ordinate_root A B⟩
  have mp := minpoly.eq_of_irreducible_of_monic (irreducible_ordinate A B) (ordinate_root A B) (monic_ordinate A B)
  have eq := IntermediateField.adjoin.finrank int
  rw [generated A B,IntermediateField.finrank_top',←mp] at eq
  exact eq.trans (natDegree_X_pow_sub_C (cubicFunc A B))

theorem rational_pair (z : F A B) :
    ∃ r s : RatFunc K,z=embed A B r+yField (W A B)*embed A B s := by
  let Y := yField (W A B)
  let S := cubicFunc A B
  let E := embed A B
  have source : Y^2=E S := y_square_field A B
  obtain ⟨⟨p,q⟩,rel⟩ := IsLocalization.surj (nonZeroDivisors (W A B).CoordinateRing) z
  obtain ⟨P₀,P₁,pShape⟩ := exists_smul_basis_eq p
  obtain ⟨Q₀,Q₁,qShape⟩ := exists_smul_basis_eq q.val
  let rational (P : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) P
  let P := rational P₀
  let U := rational P₁
  let Q := rational Q₀
  let V := rational Q₁
  have split (w : (W A B).CoordinateRing) {M N : K[X]} (e : write (W A B) M N=w) :
      coordMap A B w=E (rational M)+Y*E (rational N) := by
    rw [←e,write_algebra,map_add,map_mul]
    change coordMap A B (base (W A B) M)+coordMap A B (base (W A B) N)*Y=_
    rw [mul_comm (coordMap A B (base (W A B) N))]
    exact congrArg₂ (fun f g=>f+Y*g) (embed_polynomial A B M).symm (embed_polynomial A B N).symm
  change write (W A B) P₀ P₁=p at pShape
  change write (W A B) Q₀ Q₁=q.val at qShape
  have pEq : coordMap A B p=E P+Y*E U := split p pShape
  have qEq : coordMap A B q.val=E Q+Y*E V := split q.val qShape
  have q0 : E Q+Y*E V≠0 := by
    intro e
    rw [←qEq] at e
    exact (mem_nonZeroDivisors_iff_ne_zero.mp q.2)
      ((IsFractionRing.injective _ (F A B)) (e.trans (map_zero _).symm))
  let J := Q^2-S*V^2
  have J0 : J≠0 := by
    intro e
    have h : Q^2=S*V^2 := sub_eq_zero.mp e
    by_cases v0 : V=0
    · rw [v0,zero_pow (by decide : 2≠0),mul_zero] at h
      have qz : Q=0 := sq_eq_zero_iff.mp h
      exact q0 (by simp only [qz,v0,map_zero,mul_zero,add_zero])
    · exact notSquare A B (Q/V) (by rw [div_pow,div_eq_iff (pow_ne_zero 2 v0)]; exact h)
  have Jv : E J=(E Q+Y*E V)*(E Q-Y*E V) := by
    dsimp only [J]
    simp only [map_sub,map_mul,map_pow,←source]
    ring
  have ej0 : E J≠0 := fun h=>J0 (E.injective (h.trans E.map_zero.symm))
  change z*coordMap A B q.val=coordMap A B p at rel
  rw [pEq,qEq] at rel
  refine ⟨(P*Q-S*U*V)/J,(U*Q-P*V)/J,?_⟩
  change z=E ((P*Q-S*U*V)/J)+Y*E ((U*Q-P*V)/J)
  have zr : z*E J=(E P+Y*E U)*(E Q-Y*E V) := by rw [Jv,←mul_assoc,rel]
  rw [map_div₀,map_div₀,←mul_div_assoc,←add_div]
  apply (eq_div_iff ej0).mpr
  calc
    _ = (E P+Y*E U)*(E Q-Y*E V) := zr
    _ = _ := by simp only [map_sub,map_mul,←source]; ring

section Pullback
variable {L : Type*} [Field L] (k : K→+*L) (u v : L)

abbrev polyAt : K[X]→+*L := eval₂RingHom k u

variable (inj : Function.Injective (polyAt k u))
variable (relation : v^2=u^3+k A*u+k B)

include inj in
private theorem evalSafe :
    nonZeroDivisors K[X]≤(nonZeroDivisors L).comap (polyAt k u) := by
  intro p hp
  rw [Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero]
  exact fun e=>(mem_nonZeroDivisors_iff_ne_zero.mp hp) (inj (e.trans (map_zero _).symm))

private def fractionsAt : RatFunc K→+*L := RatFunc.liftRingHom (polyAt k u) (evalSafe k u inj)

private theorem fractionsAt_polynomial (p : K[X]) :
    fractionsAt k u inj (algebraMap K[X] (RatFunc K) p)=polyAt k u p := by
  have e := RatFunc.liftRingHom_apply_div (polyAt k u) (evalSafe k u inj) p 1
  simpa only [fractionsAt,map_one,div_one] using e

include relation in
theorem coordinateEquation :
    ((W A B).polynomial).eval₂ (polyAt k u) v=0 := by
  have e : (W A B).polynomial=(X:K[X][X])^2-C (cubic A B) := by
    simp only [W,curve,GuardedEllipticArithmetic.model,WeierstrassCurve.toAffine,polynomial,cubic,C_0,zero_mul,add_zero]
  rw [e,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  simpa only [polyAt,coe_eval₂RingHom,cubic,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
    sub_eq_zero] using relation

def coordPullback : (W A B).CoordinateRing→+*L :=
  AdjoinRoot.lift (polyAt k u) v (coordinateEquation A B k u v relation)

private theorem coordPullback_base (P : K[X]) :
    coordPullback A B k u v relation (base (W A B) P)=polyAt k u P := AdjoinRoot.lift_of _

private theorem coordPullback_y :
    coordPullback A B k u v relation (y (W A B))=v := by
  rw [y_basis]
  exact AdjoinRoot.lift_root _

include inj in
theorem coordPullback_injective : Function.Injective (coordPullback A B k u v relation) := by
  let f := coordPullback A B k u v relation
  let j := fractionsAt k u inj
  suffices zero : ∀ r : (W A B).CoordinateRing, f r=0 → r=0 by
    intro r s h
    exact sub_eq_zero.mp (zero (r-s) (by rw [map_sub,h,sub_self]))
  intro r h
  obtain ⟨P,Q,e⟩ := exists_smul_basis_eq r
  change write (W A B) P Q=r at e
  rw [←e,write_algebra,map_add,map_mul] at h
  have im (T : K[X]) : f (base (W A B) T)=j (algebraMap K[X] (RatFunc K) T) := by
    rw [coordPullback_base,fractionsAt_polynomial]
  rw [im,im,show f (y (W A B))=v from coordPullback_y A B k u v relation] at h
  by_cases q : Q=0
  · rw [q,map_zero,map_zero,zero_mul,add_zero] at h
    have p : P=0 := (RatFunc.algebraMap_injective K)
      ((j.injective (h.trans j.map_zero.symm)).trans (map_zero _).symm)
    rw [←e,p,q,write,zero_smul,zero_smul,add_zero]
  · exfalso
    let D := -algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
    have dd : v=j D := by
      change v=j (-algebraMap K[X] (RatFunc K) P/algebraMap K[X] (RatFunc K) Q)
      rw [map_div₀,map_neg,eq_div_iff]
      · rw [mul_comm]
        exact eq_neg_of_add_eq_zero_right h
      · exact fun z=>RatFunc.algebraMap_ne_zero q (j.injective (z.trans j.map_zero.symm))
    have yy : v^2=j (cubicFunc A B) := by
      rw [show j (cubicFunc A B)=polyAt k u (cubic A B) from fractionsAt_polynomial k u inj _]
      simpa only [polyAt,coe_eval₂RingHom,cubic,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C] using relation
    exact notSquare A B D (j.injective (by rw [map_pow,←dd,yy]))

/-- A genuine affine formula with transcendental abscissa induces its
actual function-field pullback. -/
def pointPullback : F A B→+*L :=
  IsFractionRing.lift (coordPullback_injective A B k u v inj relation)

theorem pointPullback_constant (c : K) :
    pointPullback A B k u v inj relation (constantField (W A B) c)=k c := by
  change pointPullback A B k u v inj relation (coordMap A B (algebraMap K (W A B).CoordinateRing c))=_
  rw [←const_base,pointPullback,IsFractionRing.lift_algebraMap,coordPullback_base]
  exact eval₂_C _ _

theorem pointPullback_x :
    pointPullback A B k u v inj relation (xField (W A B))=u := by
  change pointPullback A B k u v inj relation (coordMap A B (x (W A B)))=_
  rw [x_base,pointPullback,IsFractionRing.lift_algebraMap,coordPullback_base]
  exact eval₂_X _ _

theorem pointPullback_y :
    pointPullback A B k u v inj relation (yField (W A B))=v := by
  rw [pointPullback,IsFractionRing.lift_algebraMap,coordPullback_y]

end Pullback

theorem ext_xy {L : Type*} [Field L] {f g : F A B→+*L}
    (constants : ∀ c : K,f (constantField (W A B) c)=g (constantField (W A B) c))
    (hx : f (xField (W A B))=g (xField (W A B))) (hy : f (yField (W A B))=g (yField (W A B))) : f=g := by
  have polynomial (p : K[X]) : f (polyMap A B p)=g (polyMap A B p) := by
    refine Polynomial.induction_on' p (fun P Q hp hq=>?_) (fun n c=>?_)
    · rw [map_add,map_add,map_add,hp,hq]
    · rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_mul,map_pow,map_pow]
      change f (coordMap A B (base (W A B) (C c)))*f (coordMap A B (base (W A B) X))^n =
        g (coordMap A B (base (W A B) (C c)))*g (coordMap A B (base (W A B) X))^n
      rw [const_base,←x_base]
      change f (constantField (W A B) c)*f (xField (W A B))^n =
        g (constantField (W A B) c)*g (xField (W A B))^n
      rw [constants c,hx]
  have coordinate (v : (W A B).CoordinateRing) : f (coordMap A B v)=g (coordMap A B v) := by
    obtain ⟨P,Q,e⟩ := exists_smul_basis_eq v
    change write (W A B) P Q=v at e
    rw [←e,write_algebra,map_add,map_mul,map_add,map_add,map_mul,map_mul]
    change f (polyMap A B P)+f (polyMap A B Q)*f (yField (W A B)) =
      g (polyMap A B P)+g (polyMap A B Q)*g (yField (W A B))
    rw [polynomial P,polynomial Q,hy]
  apply RingHom.ext
  intro s
  obtain ⟨⟨u,v⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (W A B).CoordinateRing) s
  change s*coordMap A B v.val=coordMap A B u at h
  have v0 : coordMap A B v.val≠0 := by
    exact fun z=>(mem_nonZeroDivisors_iff_ne_zero.mp v.2)
      ((IsFractionRing.injective _ (F A B)) (z.trans (map_zero _).symm))
  rw [(eq_div_iff v0).mpr h,map_div₀,map_div₀,coordinate u,coordinate v.val]

end EllipticShortFunctionField
set_option linter.hashCommand false in
#print axioms EllipticShortFunctionField.degree
set_option linter.hashCommand false in
#print axioms EllipticShortFunctionField.ext_xy
