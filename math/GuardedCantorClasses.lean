module

public import GuardedCantorStep
public import Mathlib.RingTheory.ClassGroup
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-! Astra 6.2. Specialization of a successful guarded group step,
from polynomial certificates to the divisor-class arithmetic. -/
noncomputable section
namespace GuardedCantorClasses
open Polynomial GuardedCantorStep GuardedCantorArithmetic CantorIdealCore
open scoped Polynomial Classical nonZeroDivisors
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {K S : Type*} [Field K] [CommRing S] [IsDomain S] [IsDedekindDomain S]

def pairIdeal (φ : K[X]→+*S) (y : S) (a : Pair K) : Ideal S :=
  pair (φ a.u) (y-φ a.v)

def integralPair (φ : K[X]→+*S) (inj : Function.Injective φ) (y : S) (a : Pair K)
    (non : a.u≠0) : (Ideal S)⁰ :=
  ⟨pairIdeal φ y a,mem_nonZeroDivisors_iff_ne_zero.mpr (by
    intro eq
    apply non
    apply inj
    rw [map_zero]
    have mem : φ a.u∈pairIdeal φ y a := first _ _
    rw [eq] at mem
    exact Ideal.mem_bot.mp mem)⟩

def classOf (φ : K[X]→+*S) (inj : Function.Injective φ) (y : S) (a : Pair K)
    (non : a.u≠0) : ClassGroup S := ClassGroup.mk0 (integralPair φ inj y a non)

private theorem changeV (φ : K[X]→+*S) (y : S) (u v : K[X]) (mo : u.Monic) :
    pairIdeal φ y ⟨u,v %ₘ u⟩=pairIdeal φ y ⟨u,v⟩ := by
  change pair (φ u) (y-φ (v %ₘ u))=pair (φ u) (y-φ v)
  apply CantorReduction.generator _ _ _ _ (-(φ (v /ₘ u)))
  have e := congrArg φ (modByMonic_add_div v u)
  simp only [map_add,_root_.map_mul] at e
  linear_combination e

theorem composeClass (φ : K[X]→+*S) (inj : Function.Injective φ) (y : S) (f : K[X])
    (sq : Squarefree f) (odd : IsUnit (2:K[X])) (curve : y^2=φ f)
    (a b z : Pair K) (an : a.u≠0) (bn : b.u≠0) (h : compositionAt f a b z) :
    classOf φ inj y z h.1.1.ne_zero=classOf φ inj y a an*classOf φ inj y b bn := by
  rcases h with ⟨hz,⟨g,ge,ga,gb,gva,gvb,gu,gv⟩⟩
  have sf : Squarefree g.f := ge.symm ▸ sq
  have cy : y^2=φ g.f := ge.symm ▸ curve
  have eq := CantorCurveProduct.product φ g sf odd y cy
  rw [ga,gb,gva,gvb,←gu] at eq
  have rem : pairIdeal φ y z=pair (φ z.u) (y-φ g.W) := by
    rw [show z=⟨z.u,g.W %ₘ z.u⟩ from by cases z; simp_all]
    exact changeV φ y _ _ hz.1
  rw [←rem] at eq
  unfold classOf
  rw [←_root_.map_mul]
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨φ g.d,1,fun e => g.nonzero (inj (e.trans (map_zero φ).symm)),one_ne_zero,?_⟩
  change Ideal.span {φ g.d}*pairIdeal φ y z =
    Ideal.span {(1:S)}*(pairIdeal φ y a*pairIdeal φ y b)
  simp only [Ideal.span_singleton_one,Ideal.top_mul]
  exact eq.symm

theorem reduceClass (φ : K[X]→+*S) (inj : Function.Injective φ) (y : S) (f : K[X])
    (sq : Squarefree f) (odd : IsUnit (2:K[X])) (curve : y^2=φ f)
    (a z : Pair K) (am : a.u.Monic) (h : reductionAt f a z) :
    classOf φ inj y z h.1.1.ne_zero=classOf φ inj y a am.ne_zero := by
  rcases h with ⟨zm,h⟩
  rcases h with rfl | ⟨l,lu,eq,gv⟩
  · rfl
  have lU : IsUnit (C l) := lu.map C
  obtain ⟨eqA,eqB⟩ := CantorReduction.curveReduction φ f a.u a.v z.u (C l) y sq odd lU eq curve
  have rem : pairIdeal φ y z=pair (φ z.u) (y+φ a.v) := by
    have zv : z=⟨z.u,(-a.v) %ₘ z.u⟩ := by cases z; simp_all
    rw [zv,changeV φ y _ _ zm.1]
    simp only [pairIdeal,_root_.map_neg,sub_neg_eq_add]
  rw [←rem] at eqB
  have an : y-φ a.v≠0 := by
    intro zero
    have e : y=φ a.v := sub_eq_zero.mp zero
    have ef : φ (f-a.v^2)=0 := by
      rw [_root_.map_sub,_root_.map_pow,←e,curve,sub_self]
    have non : f-a.v^2≠0 := by
      rw [eq]
      exact mul_ne_zero (mul_ne_zero lU.ne_zero am.ne_zero) zm.1.ne_zero
    exact non (inj (ef.trans (map_zero φ).symm))
  have zn : φ z.u≠0 := fun e => zm.1.ne_zero (inj (e.trans (map_zero φ).symm))
  let b : Pair K := ⟨z.u,a.v⟩
  have first : classOf φ inj y a am.ne_zero= (classOf φ inj y b zm.1.ne_zero)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,an,eqA⟩
  have second : classOf φ inj y b zm.1.ne_zero= (classOf φ inj y z zm.1.ne_zero)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,zn,eqB⟩
  rw [second,inv_inv] at first
  exact first.symm

theorem classIdentity (φ : K[X]→+*S) (inj : Function.Injective φ) (y : S) :
    classOf φ inj y (⟨1,0⟩ : Pair K) one_ne_zero=1 := by
  unfold classOf
  convert (ClassGroup.mk0 (R:=S)).map_one using 2
  apply Subtype.ext
  change pair (φ 1) (y-φ 0)=(1:Ideal S)
  rw [map_one,map_zero,sub_zero,Ideal.one_eq_top]
  exact (Ideal.eq_top_iff_one _).mpr (first _ _)

#print axioms composeClass
#print axioms reduceClass
#print axioms classIdentity

end GuardedCantorClasses
