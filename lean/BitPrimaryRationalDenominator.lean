module

public import EllipticPrimeLocalBasis
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! Astra 6.2. Common-denominator reduction for the two local
coordinates. At the largest prime-power denominator, one of the
integer coefficients is a unit at the prime. -/
noncomputable section
namespace BitPrimaryRationalDenominator
open EllipticPrimeLocalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

def exponent (ℓ : ℕ) (x : ℚ) : ℕ := x.den.factorization ℓ

private lemma x_mul_den (x : ℚ) : x*(x.den:ℚ)=(x.num:ℚ) := by
  have d : (x.den:ℚ)≠0 := by exact_mod_cast x.den_nz
  exact (eq_div_iff d).mp (Rat.num_div_den x).symm

private lemma scale_equation (x : ℚ) (d n u : ℕ) (pos : 0<n)
    (e : d*n=u*x.den) : (d:ℚ)*x=(((u:ℤ)*x.num:ℤ):ℚ)/(n:ℚ) := by
  have nz : (n:ℚ)≠0 := by exact_mod_cast pos.ne'
  apply (eq_div_iff nz).mpr
  have castE : (d:ℚ)*(n:ℚ)=(u:ℚ)*(x.den:ℚ) := by exact_mod_cast e
  calc
    _ = x*((d:ℚ)*(n:ℚ)) := by ring
    _ = (u:ℚ)*(x*(x.den:ℚ)) := by rw [castE]; ring
    _ = _ := by rw [x_mul_den,Int.cast_mul,Int.cast_natCast]

private lemma num_unit (x : ℚ) (positive : 0<exponent ℓ x) : ¬(ℓ:ℤ)∣x.num := by
  intro h
  have den : ℓ∣x.den := by
    exact (Nat.Prime.dvd_iff_one_le_factorization (Fact.out : ℓ.Prime) x.den_nz).mpr positive
  have num : ℓ∣x.num.natAbs := by
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  have bad := Nat.dvd_gcd num den
  rw [x.reduced.gcd_eq_one,Nat.dvd_one] at bad
  exact (Fact.out : ℓ.Prime).ne_one bad

private lemma unit_coefficient (x y : ℚ) (positive : 0<exponent ℓ x) :
    ¬(ℓ:ℤ)∣((ordCompl[ℓ] y.den:ℕ):ℤ)*x.num := by
  intro h
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr h
  rw [Int.cast_mul,Int.cast_natCast,mul_eq_zero] at e
  rcases e with e|e
  · exact Nat.not_dvd_ordCompl (Fact.out : ℓ.Prime) y.den_nz
      ((ZMod.natCast_eq_zero_iff _ _).mp e)
  · exact num_unit x positive ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)

theorem primitive_at_level (x y : ℚ) {h : ℕ} (positive : 0<h) (large : h≤max (exponent ℓ x) (exponent ℓ y)) :
    ∃ d : ℕ,∃ m n : ℤ,
      (d:ℚ)*x=(m:ℚ)/(ℓ^h:ℕ) ∧ (d:ℚ)*y=(n:ℚ)/(ℓ^h:ℕ) ∧ ¬((ℓ:ℤ)∣m ∧ (ℓ:ℤ)∣n) := by
  let e := max (exponent ℓ x) (exponent ℓ y)
  let u := ordCompl[ℓ] x.den
  let v := ordCompl[ℓ] y.den
  let d := u*v*ℓ^(e-h)
  let m := v*ℓ^(e-exponent ℓ x)
  let n := u*ℓ^(e-exponent ℓ y)
  have powpos : 0<ℓ^h := pow_pos (Fact.out : ℓ.Prime).pos _
  have denx : ℓ^(exponent ℓ x)*u=x.den := Nat.ordProj_mul_ordCompl_eq_self x.den ℓ
  have deny : ℓ^(exponent ℓ y)*v=y.den := Nat.ordProj_mul_ordCompl_eq_self y.den ℓ
  have eh : e-h+h=e := Nat.sub_add_cancel large
  have ex : e-exponent ℓ x+exponent ℓ x=e := Nat.sub_add_cancel (le_max_left _ _)
  have ey : e-exponent ℓ y+exponent ℓ y=e := Nat.sub_add_cancel (le_max_right _ _)
  have mx : d*ℓ^h=m*x.den := by
    change u*v*ℓ^(e-h)*ℓ^h=(v*ℓ^(e-exponent ℓ x))*x.den
    rw [mul_assoc,←pow_add,eh,←denx]
    calc
      _ = u*v*(ℓ^(e-exponent ℓ x)*ℓ^(exponent ℓ x)) := by rw [←pow_add,ex]
      _ = _ := by ac_rfl
  have ny : d*ℓ^h=n*y.den := by
    change u*v*ℓ^(e-h)*ℓ^h=(u*ℓ^(e-exponent ℓ y))*y.den
    rw [mul_assoc,←pow_add,eh,←deny]
    calc
      _ = u*v*(ℓ^(e-exponent ℓ y)*ℓ^(exponent ℓ y)) := by rw [←pow_add,ey]
      _ = _ := by ac_rfl
  refine ⟨d,(m:ℤ)*x.num,(n:ℤ)*y.num,scale_equation x d (ℓ^h) m powpos mx,
    scale_equation y d (ℓ^h) n powpos ny,?_⟩
  intro both
  by_cases hxy : exponent ℓ y≤exponent ℓ x
  · have em : e=exponent ℓ x := max_eq_left hxy
    have mq : m=v := by dsimp only [m]; rw [em,Nat.sub_self,pow_zero,mul_one]
    rw [mq] at both
    exact unit_coefficient x y (positive.trans_le (em ▸ large)) both.1
  · have en : e=exponent ℓ y := max_eq_right (le_of_not_ge hxy)
    have nq : n=u := by dsimp only [n]; rw [en,Nat.sub_self,pow_zero,mul_one]
    rw [nq] at both
    exact unit_coefficient y x (positive.trans_le (en ▸ large)) both.2

theorem integral_of_dvd (x : ℚ) (d : ℤ) (clears : ((ℓ^(exponent ℓ x):ℕ):ℤ)∣d) :
    integral ℓ ((d:ℚ)*x) := by
  obtain ⟨c,rfl⟩ := clears
  let u := ordCompl[ℓ] x.den
  have cU : ¬(ℓ:ℤ)∣(u:ℤ) := fun h=>Nat.not_dvd_ordCompl (Fact.out : ℓ.Prime) x.den_nz
    (Int.natCast_dvd_natCast.mp h)
  have nz : (u:ℚ)≠0 := by exact_mod_cast (Nat.ordCompl_pos ℓ x.den_nz).ne'
  have e : (ℓ^(exponent ℓ x):ℕ)*u=x.den := Nat.ordProj_mul_ordCompl_eq_self x.den ℓ
  have eQ : (ℓ:ℚ)^(exponent ℓ x)*(u:ℚ)=(x.den:ℚ) := by exact_mod_cast e
  have eq : (((ℓ^(exponent ℓ x):ℕ):ℤ)*c:ℤ)*x=((c*x.num:ℤ):ℚ)/(u:ℤ) := by
    apply (eq_div_iff nz).mpr
    push_cast
    calc
      _ = (c:ℚ)*x*((ℓ:ℚ)^(exponent ℓ x)*(u:ℚ)) := by ring
      _ = _ := by rw [eQ,mul_assoc,x_mul_den]
  refine eq.symm ▸ fraction cU

end BitPrimaryRationalDenominator

set_option linter.hashCommand false in
#print axioms BitPrimaryRationalDenominator.primitive_at_level
set_option linter.hashCommand false in
#print axioms BitPrimaryRationalDenominator.integral_of_dvd
