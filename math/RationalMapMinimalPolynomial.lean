module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Basic

@[expose] public section

/-! Astra 6.2. The bivariate rational-map minimal polynomial is
irreducible. The two polynomial axes are interchanged explicitly. -/
noncomputable section
namespace RationalMapMinimalPolynomial
open Polynomial
open scoped Polynomial
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

section Swap
variable (K : Type*) [CommRing K]

abbrev Bivariate := K[X][X]
def innerToOuter : K[X]→+*Bivariate K := mapRingHom (C : K→+*K[X])
def swapHom : Bivariate K→+*Bivariate K :=
  eval₂RingHom (innerToOuter K) (C (X:K[X]))

@[simp] lemma swap_X : swapHom K (X:Bivariate K) = C (X:K[X]) := by
  simp [swapHom]
@[simp] lemma swap_C (P : K[X]) : swapHom K (C P)=innerToOuter K P := by
  simp [swapHom]
@[simp] lemma inner_C (a : K) : innerToOuter K (C a)=C (C a) := by
  simp [innerToOuter]
@[simp] lemma inner_X : innerToOuter K (X:K[X])=X := by
  simp [innerToOuter]
lemma swap_inner (P : K[X]) : swapHom K (innerToOuter K P)=C P := by
  refine Polynomial.induction_on' P (fun P Q e f=>by simp only [map_add,e,f])
    (fun n a=>by rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,inner_X,inner_C,swap_C,inner_C,swap_X,map_mul,map_pow])
lemma swap_inv (P : Bivariate K) : swapHom K (swapHom K P)=P := by
  refine Polynomial.induction_on' P (fun P Q e f=>by simp only [map_add,e,f])
    (fun n a=>by simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,swap_X,swap_C,swap_inner,inner_X])
def swap : Bivariate K≃+*Bivariate K :=
  {swapHom K with
    invFun := swapHom K
    left_inv := swap_inv K
    right_inv := swap_inv K}
end Swap

section Field
variable {K : Type*} [Field K]

/-- Clear the rational denominator and regard its value as the inner variable. -/
def cleared (P Q : K[X]) : Bivariate K := innerToOuter K P-C (X:K[X])*innerToOuter K Q

private lemma unitCoeff_of_dvd_both (P Q : K[X]) (cp : IsCoprime P Q)
    (U : K[X]) (up : U∣P) (uq : U∣Q) : IsUnit U :=
  cp.isUnit_of_dvd' up uq

private lemma primitiveLinear {P Q : K[X]} (cp : IsCoprime P Q) :
    (C P - (X:Bivariate K)*C Q).IsPrimitive := by
  refine isPrimitive_iff_isUnit_of_C_dvd.mpr (fun U h=>unitCoeff_of_dvd_both P Q cp U ?_ ?_)
  · have e := (C_dvd_iff_dvd_coeff _ _).mp h 0
    simpa only [coeff_sub,coeff_C_zero,coeff_X_mul_zero,sub_zero] using e
  · have e := (C_dvd_iff_dvd_coeff _ _).mp h 1
    rw [coeff_sub,coeff_C_ne_zero (by decide : 1≠0),show (1:ℕ)=0+1 from rfl,coeff_X_mul,coeff_C_zero,zero_sub] at e
    exact (dvd_neg.mp e)

/-- The cleared polynomial is irreducible over the two-variable ring.
After swapping variables, degree one and coprime coefficients imply it. -/
theorem clearedIrreducible {P Q : K[X]} (hq : Q≠0) (cp : IsCoprime P Q) :
    Irreducible (cleared P Q) := by
  classical
  have pr := primitiveLinear cp
  let M := (C P-(X:Bivariate K)*C Q)
  have hMd : ((M.map (algebraMap K[X] (RatFunc K))).degree) = 1 := by
    change ((C P-X*C Q).map (algebraMap K[X] (RatFunc K))).degree=(1 : WithBot ℕ)
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_X,map_C]
    rw [mul_comm (X:(RatFunc K)[X])]
    have dn : (C (algebraMap K[X] (RatFunc K) Q)*X : (RatFunc K)[X]).degree=1 :=
      degree_C_mul_X (RatFunc.algebraMap_ne_zero hq)
    rw [degree_sub_eq_right_of_degree_lt,dn]
    rw [dn]
    exact degree_C_le.trans_lt (by decide)
  have pe := pr.irreducible_iff_irreducible_map_fraction_map (K:=RatFunc K)
  have irr : Irreducible M := pe.mpr (irreducible_of_degree_eq_one hMd)
  have hs : swap K (cleared P Q)=M := by
    change swapHom K (innerToOuter K P-C (X:K[X])*innerToOuter K Q)=M
    rw [map_sub,map_mul,swap_inner,swap_C,inner_X,swap_inner]
  refine ⟨fun u=>irr.not_isUnit (hs ▸ u.map (swap K)), fun A B fact=>?_⟩
  have eq : M=swap K A*swap K B := hs ▸ (congrArg (swap K) fact).trans (map_mul _ _ _)
  have ec := irr.isUnit_or_isUnit eq
  rcases ec with h|h
  · exact Or.inl (by simpa only [RingEquiv.symm_apply_apply] using h.map (swap K).symm)
  · exact Or.inr (by simpa only [RingEquiv.symm_apply_apply] using h.map (swap K).symm)

end Field
end RationalMapMinimalPolynomial
set_option linter.hashCommand false in
#print axioms RationalMapMinimalPolynomial.clearedIrreducible
