module

public import EllipticTraceHasseInvariant
public import EllipticCoordinateIsomorphism
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-! Astra 6.2. Poles on the rational abscissa of the actual Frobenius
difference. All finite pole orders are counted before taking a degree. -/
noncomputable section
namespace EllipticFrobeniusSecant
open Finset Polynomial GuardedEllipticArithmetic FastEllipticModelFibres
open EllipticCoordinateIsomorphism
open scoped Classical Polynomial BigOperators
set_option maxHeartbeats 15000000
set_option maxRecDepth 9000

variable {p:ℕ} [Fact p.Prime]

abbrev gap (p:ℕ) [Fact p.Prime] : (ZMod p)[X] := X^p-X
abbrev denominator (p:ℕ) [Fact p.Prime] : (ZMod p)[X] := (gap p)^2
def numerator (a b : ZMod p) : (ZMod p)[X] :=
  cubic a b * ((cubic a b)^((p-1)/2)+1)^2-(X^p+X)*denominator p

private lemma oddAt (p3 : 3<p) : p%2=1 :=
  Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))

/-- Exact polynomial cancellation of degree 3p from the secant formula. -/
lemma expanded (p3 : 3<p) (a b : ZMod p) :
    numerator a b = X^(2*p+1) + (X^(p+2)+C (2:ZMod p)*(cubic a b)^((p+1)/2)
      + C a*X^p + C a*X + C (2*b)) := by
  have h := oddAt p3
  let f := cubic a b
  have h1 : f^((p-1)/2) * f^((p-1)/2) * f = f^p := by
    rw [←pow_add,←pow_succ]
    congr 1
    omega
  have h2 : f^((p-1)/2)*f=f^((p+1)/2) := by
    rw [←pow_succ]
    congr 1
    omega
  have hp : f^p = X^p*X^p*X^p+C a*X^p+C b := by
    dsimp [f,cubic]
    rw [add_pow_char,add_pow_char,mul_pow,←C_pow,←C_pow,ZMod.pow_card,ZMod.pow_card]
    rw [pow_right_comm X 3 p]
    ring
  have s1 : (X:(ZMod p)[X])^(2*p+1)=(X^p)^2*X := by
    rw [pow_add,pow_one,Nat.mul_comm 2 p,pow_mul]
  have s2 : (X:(ZMod p)[X])^(p+2)=X^p*X^2 := pow_add _ _ _
  change f*(f^((p-1)/2)+1)^2-(X^p+X)*(X^p-X)^2=_
  have eq : f*(f^((p-1)/2)+1)^2 =
      (f^((p-1)/2)*f^((p-1)/2)*f) + (2:((ZMod p)[X]))*(f^((p-1)/2)*f)+f := by ring
  rw [eq,h1,h2,hp,s1,s2,C_mul,map_ofNat]
  dsimp [f,cubic]
  ring

private lemma cubicBound (a b : ZMod p) : (cubic a b).natDegree≤3 := by
  have h1 : (C a * X : (ZMod p)[X]).natDegree≤1 := by
    simpa only [natDegree_X] using natDegree_C_mul_le a X
  have h2 : (X^3+C a*X : (ZMod p)[X]).natDegree≤3 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (h1.trans (by decide)))
  exact (natDegree_add_le _ _).trans (max_le h2 (by simp))

/-- The uncancelled numerator has one more degree than the denominator. -/
lemma numeratorDegree (p3 : 3<p) (a b : ZMod p) : (numerator a b).natDegree=2*p+1 := by
  have bound1 : (C (2:ZMod p)*(cubic a b)^((p+1)/2)).natDegree≤2*p := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    have g := Nat.mul_le_mul_left ((p+1)/2) (cubicBound a b)
    exact g.trans (by omega)
  have bound2 : (X^(p+2) : (ZMod p)[X]).natDegree≤2*p := by
    rw [natDegree_X_pow]
    omega
  have bound3 : (C a*X^p : (ZMod p)[X]).natDegree≤2*p :=
    (natDegree_C_mul_X_pow_le a p).trans (by omega)
  have bound4 : (C a*X : (ZMod p)[X]).natDegree≤2*p :=
    (natDegree_C_mul_le a X).trans (by rw [natDegree_X]; omega)
  have bound5 : (C (2*b) : (ZMod p)[X]).natDegree≤2*p := by rw [natDegree_C]; exact Nat.zero_le _
  have sm : (X^(p+2)+C (2:ZMod p)*(cubic a b)^((p+1)/2)+C a*X^p+C a*X+C (2*b)).natDegree≤2*p :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le bound2 bound1)) bound3)) bound4)) bound5)
  rw [expanded p3,natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    omega

private lemma numeratorNonzero (p3 : 3<p) (a b : ZMod p) : numerator a b≠0 := by
  intro hz
  have e := numeratorDegree p3 a b
  rw [hz,natDegree_zero] at e
  omega

/-- Each rational abscissa occurs exactly twice in the denominator. -/
lemma denominatorRoot (p3 : 3<p) (c : ZMod p) :
    (denominator p).rootMultiplicity c=2 := by
  have hG : gap p ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < p)
  have hGc : IsRoot (gap p) c := by simp [IsRoot,ZMod.pow_card]
  have hDer : derivative (gap p)=(-1:(ZMod p)[X]) := by
    simp [derivative_pow,derivative_X,ZMod.natCast_self]
  have r : (gap p).rootMultiplicity c=1 := by
    have low := (rootMultiplicity_pos hG).mpr hGc
    have hi : ¬1<(gap p).rootMultiplicity c := by
      rw [one_lt_rootMultiplicity_iff_isRoot hG,hDer]
      simp [IsRoot]
    omega
  change ((gap p)^2).rootMultiplicity c=2
  rw [pow_two,rootMultiplicity_mul (mul_ne_zero hG hG),r]

private lemma eval_cubic (a b c : ZMod p) : (cubic a b).eval c=c^3+a*c+b := by
  simp [cubic]

private lemma derivative_cubic (a b c : ZMod p) :
    (derivative (cubic a b)).eval c=3*c^2+a := by
  simp only [cubic,map_add,derivative_pow,derivative_X,derivative_C,derivative_mul,
    mul_one,mul_zero,zero_mul,zero_add,add_zero,eval_add,eval_mul,eval_pow,eval_natCast,eval_X,eval_C]
  rfl

/-- The smooth-model discriminant prevents a common root of the cubic and
its derivative, including the a=0 and b=0 models. -/
lemma cubicSimple (a b c : ZMod p) (smooth : (model a b).Δ≠0)
    (hc : (cubic a b).eval c=0) : (derivative (cubic a b)).eval c≠0 := by
  rw [eval_cubic] at hc
  rw [derivative_cubic]
  intro hd
  have ae : a=-(3*c^2) := eq_neg_of_add_eq_zero_right hd
  have be : b=2*c^3 := by
    rw [ae] at hc
    linear_combination hc
  apply smooth
  rw [ae,be]
  simp only [model,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

private lemma eval_num (a b c : ZMod p) :
    (numerator a b).eval c = (cubic a b).eval c*((cubic a b).eval c^((p-1)/2)+1)^2 := by
  simp [numerator,ZMod.pow_card]

private lemma eval_der_num (a b c : ZMod p) :
    (derivative (numerator a b)).eval c =
      (derivative (cubic a b)).eval c*((cubic a b).eval c^((p-1)/2)+1)^2 +
      (cubic a b).eval c*(derivative (((cubic a b)^((p-1)/2)+1)^2)).eval c := by
  simp [numerator,derivative_pow,derivative_mul,ZMod.pow_card]

/-- The literal affine ordinate multiplicity equals the uncancelled
denominator order over each rational abscissa. -/
theorem finitePole (p3 : 3<p) (a b c : ZMod p) (smooth : (model a b).Δ≠0) :
    (denominator p).rootMultiplicity c-(numerator a b).rootMultiplicity c =
      Fintype.card {y : ZMod p // y^2=(cubic a b).eval c} := by
  let f := (cubic a b).eval c
  have nz := numeratorNonzero p3 a b
  have ch : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hχ : ((quadraticChar (ZMod p) f):ZMod p)=f^((p-1)/2) := by
    have h := oddAt p3
    rw [quadraticChar_eq_pow_of_char_ne_two' ch,ZMod.card]
    congr 1
    omega
  have nc := quadraticChar_card_sqrts ch f
  rw [Set.toFinset_card] at nc
  change (Fintype.card {y : ZMod p // y^2=f} : ℤ)=_ at nc
  rw [denominatorRoot p3]
  change 2-(numerator a b).rootMultiplicity c = Fintype.card {y : ZMod p // y^2=f}
  have eval : (numerator a b).eval c=f*(f^((p-1)/2)+1)^2 := eval_num a b c
  by_cases h0 : f=0
  · have ep : 0<(p-1)/2 := by omega
    rw [h0,zero_pow ep.ne',zero_mul] at eval
    have rpos := (rootMultiplicity_pos nz).mpr eval
    have der : (derivative (numerator a b)).eval c≠0 := by
      rw [eval_der_num,show (cubic a b).eval c=0 from h0,zero_pow ep.ne',zero_add,one_pow,mul_one,zero_mul,add_zero]
      exact cubicSimple a b c smooth h0
    have rhi : ¬1<(numerator a b).rootMultiplicity c := by
      rw [one_lt_rootMultiplicity_iff_isRoot nz]
      exact fun h=>der h.2
    have hchar : quadraticChar (ZMod p) f=0 := by rw [h0,MulChar.map_zero]
    rw [hchar,zero_add] at nc
    omega
  · by_cases hs : IsSquare f
    · have χ : quadraticChar (ZMod p) f=1 := (quadraticChar_one_iff_isSquare h0).mpr hs
      rw [χ,Int.cast_one] at hχ
      have two : (1+1:ZMod p)≠0 := by rw [one_add_one_eq_two]; exact Ring.two_ne_zero ch
      rw [←hχ] at eval
      have nr : ¬IsRoot (numerator a b) c := by
        rw [IsRoot,eval]
        exact mul_ne_zero h0 (pow_ne_zero _ two)
      rw [rootMultiplicity_eq_zero nr]
      rw [χ] at nc
      omega
    · have χ : quadraticChar (ZMod p) f= -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hs
      rw [χ,Int.cast_neg,Int.cast_one] at hχ
      have he : IsRoot ((cubic a b)^((p-1)/2)+1) c := by
        rw [IsRoot,eval_add,eval_pow,eval_one,show (cubic a b).eval c=f from rfl,←hχ]
        simp
      have dv : X-C c ∣ (cubic a b)^((p-1)/2)+1 := dvd_iff_isRoot.mpr he
      have dg : X-C c ∣ gap p := dvd_iff_isRoot.mpr (by simp [IsRoot,ZMod.pow_card])
      have square : (X-C c)^2 ∣ numerator a b :=
        dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dv 2) _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dg 2) _)
      have rm := (le_rootMultiplicity_iff nz).mpr square
      rw [χ] at nc
      omega

end EllipticFrobeniusSecant
set_option linter.hashCommand false in
#print axioms EllipticFrobeniusSecant.numeratorDegree
set_option linter.hashCommand false in
#print axioms EllipticFrobeniusSecant.finitePole
