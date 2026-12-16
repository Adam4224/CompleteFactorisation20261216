module

public import RationalMapFiniteDegree
public import FiniteDegreeAlongIsomorphisms
public import BitVeluInfinityOrder

@[expose] public section

/-! Astra 6.2. For the actual rational substitution used on the two
Frobenius secants, the positive-degree fields form a literal tower.
This proves the reduced numerator degree multiplies, independently
of separability. -/
noncomputable section
namespace BitRatFuncCompositionDegree
open Polynomial RationalMapEmbedding BitVeluInfinityOrder
open scoped Polynomial
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 400000

variable {K : Type*} [Field K]

theorem positive_degree (u v : RatFunc K) (hu : 0<u.intDegree) (hv : 0<v.intDegree) :
    (substit u hu v).intDegree=v.intDegree*u.intDegree := by
  have v0 : v≠0 := fun e=>by rw [e,RatFunc.intDegree_zero] at hv; omega
  have n := evaluate u hu v.num (RatFunc.num_ne_zero v0)
  have d := evaluate u hu v.denom v.denom_ne_zero
  have eq : substit u hu v=evalAt u v.num/evalAt u v.denom := by
    conv_lhs=>rw [←RatFunc.num_div_denom v]
    rw [map_div₀,poly,poly]
  rw [eq,div_eq_mul_inv,RatFunc.intDegree_mul n.1 (inv_ne_zero d.1),rational_inverse_degree d.1,n.2,d.2]
  unfold RatFunc.intDegree
  ring

private theorem comp_eq (u v : RatFunc K) (hu : 0<u.intDegree) (hv : 0<v.intDegree)
    (h : 0<(substit u hu v).intDegree) :
    (substit u hu).comp (substit v hv)=substit (substit u hu v) h := by
  let f := substit u hu
  let g := substit v hv
  let j := substit (f v) h
  have pol (P : K[X]) : f (g (algebraMap K[X] (RatFunc K) P))=j (algebraMap K[X] (RatFunc K) P) := by
    rw [show g=substit v hv from rfl]
    rw [poly,show j=substit (f v) h from rfl,poly]
    refine Polynomial.induction_on' P (fun A B ha hb=>?_) (fun n c=>?_)
    · rw [map_add,map_add,map_add,ha,hb]
    · rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,
        RationalMapEmbedding.eval_C,RationalMapEmbedding.eval_C,
        RationalMapEmbedding.eval_X,RationalMapEmbedding.eval_X]
      have constant : f (RatFunc.C c)=RatFunc.C c := by
        rw [show RatFunc.C c=algebraMap K[X] (RatFunc K) (C c) from rfl]
        exact (poly u hu (C c)).trans (RationalMapEmbedding.eval_C u c)
      rw [constant]
  apply RingHom.ext
  intro r
  change f (g r)=j r
  rw [←RatFunc.num_div_denom r,map_div₀,map_div₀,map_div₀,pol,pol]

/-- The reduced numerator degree of a composition is the product of
the two reduced numerator degrees when both arguments have positive
degree at infinity. -/
theorem numerator_degree (u v : RatFunc K) (hu : 0<u.intDegree) (hv : 0<v.intDegree) :
    (substit u hu v).num.natDegree=v.num.natDegree*u.num.natDegree := by
  let R := RatFunc K
  let f := substit u hu
  let g := substit v hv
  have good : 0<(f v).intDegree := by
    change 0<(substit u hu v).intDegree
    rw [positive_degree u v hu hv]
    exact mul_pos hv hu
  let j := substit (f v) good
  have comp : f.comp g=j := comp_eq u v hu hv good
  let U := f.fieldRange
  let V := g.fieldRange
  let W := j.fieldRange
  have mem (x : V) : f x.val∈W := by
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp x.2
    refine RingHom.mem_fieldRange.mpr ⟨z,?_⟩
    rw [←comp]
    change f (g z)=f x.val
    rw [hz]
  have wle : W≤U := by
    intro x hx
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp hx
    refine RingHom.mem_fieldRange.mpr ⟨g z,?_⟩
    exact (DFunLike.congr_fun comp z).trans hz
  letI : Algebra V R := V.toAlgebra
  letI : Algebra U R := U.toAlgebra
  letI : Algebra W R := W.toAlgebra
  letI : Algebra W U := (Subfield.inclusion wle).toAlgebra
  letI : IsScalarTower W U R := IsScalarTower.of_algebraMap_eq (R:=W) (S:=U) (A:=R) fun _=>rfl
  let i : V→+*W := (f.comp V.subtype).codRestrict W mem
  have onto : Function.Surjective i := by
    intro x
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp x.2
    let y : V := ⟨g z,RingHom.mem_fieldRange.mpr ⟨z,rfl⟩⟩
    refine ⟨y,Subtype.ext ?_⟩
    exact (DFunLike.congr_fun comp z).trans hz
  let a : V≃+*W := RingEquiv.ofBijective i ⟨i.injective,onto⟩
  let b : R≃+*U := transported u hu
  have compat (x : V) : b (algebraMap V R x)=algebraMap W U (a x) := Subtype.ext rfl
  have low : Module.finrank W U=v.num.natDegree :=
    (FiniteDegreeAlongIsomorphisms.actual a b compat).symm.trans (RationalMapFiniteDegree.actual v hv)
  have high : Module.finrank U R=u.num.natDegree := RationalMapFiniteDegree.actual u hu
  have top : Module.finrank W R=(f v).num.natDegree := RationalMapFiniteDegree.actual (f v) good
  have d := Module.finrank_mul_finrank W U R
  rw [low,high,top] at d
  exact d.symm

end BitRatFuncCompositionDegree

set_option linter.hashCommand false in
#print axioms BitRatFuncCompositionDegree.numerator_degree
