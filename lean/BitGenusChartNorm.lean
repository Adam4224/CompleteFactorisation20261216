module

public import BitGenusChartAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! The norm on the coordinate ring of a quintic. A nonzero element
dividing a monic quadratic in x has norm of degree at most four. -/
noncomputable section
namespace BitGenusChartNorm
open BitGenusChartAlgebra Polynomial
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {K : Type} [Field K] (f : K[X])

abbrev mk := Ideal.Quotient.mkₐ K (chartIdeal f)
def x : CoordinateRing f := mk f (MvPolynomial.X false)
def y : CoordinateRing f := mk f (MvPolynomial.X true)
abbrev lift : K[X] →ₐ[K] CoordinateRing f := aeval (x f)

theorem relation : y f ^ 2 = lift f f := by
  have h : mk f (chartRelation f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [chartRelation,map_sub,map_pow,← aeval_algHom_apply (mk f)] at h
  exact sub_eq_zero.mp h

theorem represent (z : CoordinateRing f) :
    ∃ a b : K[X], z = lift f a + lift f b * y f := by
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (chartIdeal f) z
  change ∃ a b : K[X], mk f q = _
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c,0,?_⟩
    rw [map_zero,zero_mul,add_zero, lift,aeval_C]
    exact (mk f).commutes c
  | add p q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,d,j⟩ := hq
    exact ⟨a+c,b+d,by rw [map_add,h,j,map_add,map_add]; ring⟩
  | mul_X p n hp =>
    obtain ⟨a,b,h⟩ := hp
    rw [map_mul,h]
    cases n with
    | false =>
      refine ⟨a*X,b*X,?_⟩
      rw [map_mul,map_mul,show lift f X = x f from aeval_X _]
      change (_ + _ * _) * x f = _
      ring
    | true =>
      refine ⟨b*f,a,?_⟩
      rw [map_mul,← relation]
      change (_ + _ * _) * y f = _
      ring

def atPoint (s t : K) (ht : t^2 = f.eval s) : CoordinateRing f →ₐ[K] K :=
  Ideal.Quotient.liftₐ (chartIdeal f) (MvPolynomial.aeval fun i => if i then t else s) (by
    intro q h
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [map_mul,chartRelation,map_sub,map_pow,← aeval_algHom_apply]
    simp [ht,aeval_def])

theorem at_x (s t : K) (ht : t^2 = f.eval s) : atPoint f s t ht (x f) = s := by
  change MvPolynomial.aeval (fun i : Bool => if i then t else s) (MvPolynomial.X false) = _
  simp

theorem at_y (s t : K) (ht : t^2 = f.eval s) : atPoint f s t ht (y f) = t := by
  change MvPolynomial.aeval (fun i : Bool => if i then t else s) (MvPolynomial.X true) = _
  simp

theorem eval_lift (e : CoordinateRing f →ₐ[K] K) (a : K[X]) :
    e (lift f a) = a.eval (e (x f)) := by
  rw [lift,← aeval_algHom_apply]
  simp [aeval_def]

theorem point_relation (e : CoordinateRing f →ₐ[K] K) :
    e (y f)^2 = f.eval (e (x f)) := by
  rw [← map_pow,relation,eval_lift]

def normPoly (a b : K[X]) := a^2 - b^2 * f

theorem norm_eval (a b : K[X]) (s t : K) (ht : t^2 = f.eval s) :
    (normPoly f a b).eval s =
      atPoint f s t ht (lift f a + lift f b * y f) *
      atPoint f s (-t) (by simpa using ht) (lift f a + lift f b * y f) := by
  simp only [normPoly,eval_sub,eval_pow,eval_mul,map_add,map_mul,eval_lift,at_x,at_y]
  rw [← ht]
  ring

variable [IsAlgClosed K]

theorem lift_inj : Function.Injective (lift f) := by
  intro a b h
  apply Polynomial.funext
  intro s
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval s) (by decide : 0 < 2)
  have e := congrArg (atPoint f s t ht) h
  rwa [eval_lift,eval_lift,at_x] at e

theorem norm_dvd {a b h : K[X]} (dv : lift f a + lift f b * y f ∣ lift f h) :
    normPoly f a b ∣ h^2 := by
  obtain ⟨z,eq⟩ := dv
  obtain ⟨c,d,rfl⟩ := represent f z
  refine ⟨normPoly f c d,?_⟩
  apply Polynomial.funext
  intro s
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval s) (by decide : 0 < 2)
  have plus := congrArg (atPoint f s t ht) eq
  have minus := congrArg (atPoint f s (-t) (by simpa using ht)) eq
  rw [eval_lift,at_x,map_mul] at plus minus
  rw [eval_pow,sq,eval_mul,norm_eval f a b s t ht,norm_eval f c d s t ht,
    mul_mul_mul_comm,← plus,← minus]

omit [IsAlgClosed K] in
theorem low_norm {a b : K[X]} (deg : f.natDegree = 5) (bound : (normPoly f a b).natDegree ≤ 4) :
    b = 0 := by
  by_contra nz
  have fn : f ≠ 0 := by intro e; simp [e] at deg
  have bd : (b^2 * f).natDegree = 2 * b.natDegree + 5 := by
    rw [natDegree_mul (pow_ne_zero _ nz) fn,natDegree_pow,deg]
  have ad := natDegree_pow a 2
  unfold normPoly at bound
  rcases lt_or_gt_of_ne (show (a^2).natDegree ≠ (b^2*f).natDegree by omega) with l|l
  · rw [natDegree_sub_eq_right_of_natDegree_lt l] at bound
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt l] at bound
    omega

end BitGenusChartNorm
set_option linter.hashCommand false in
#print axioms BitGenusChartNorm.norm_dvd
