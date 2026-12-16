module

public import EllipticPrimeLocalBasis
public import EllipticOrdinaryLocalMass

@[expose] public section

/-! Astra 6.2. The characteristic-prime condition on the quotient
intertwiners follows from actual scalar trace and norm conditions, and
the explicit cyclic basis. Only the prime-to-characteristic Tate
lattice computation is needed from the quotient construction. -/
noncomputable section
namespace EllipticPrimeToPComparison
open EllipticTraceExceptions EllipticOrdinaryTarget EllipticFrobeniusForms
open EllipticLocalLatticeGlue EllipticOrdinaryLocalMass EllipticPrimeLocalBasis
open scoped Matrix
set_option maxHeartbeats 5800000
set_option maxRecDepth 10000
set_option autoImplicit false

def scalarMatrix (p : ℕ) (t : ℤ) (x y : ℚ) : RMatrix := !![x,-(p:ℚ)*y;y,x+(t:ℚ)*y]

def scalarTrace (t : ℤ) (x y : ℚ) : ℚ := 2*x+(t:ℚ)*y

def scalarNorm (p : ℕ) (t : ℤ) (x y : ℚ) : ℚ :=
  x^2+(t:ℚ)*x*y+(p:ℚ)*y^2

lemma discriminantUnit (p : ℕ) [Fact p.Prime] {t : ℤ} (ord : ¬(p:ℤ)∣t) :
    ¬(p:ℤ)∣t^2-4*(p:ℤ) := by
  intro d
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,
    sub_zero] at eq
  exact ord ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero eq))

theorem scalarIntegral {p : ℕ} [Fact p.Prime] (p3 : 3<p) {t : ℤ}
    (ord : ¬(p:ℤ)∣t) {x y : ℚ}
    (trace : integral p (scalarTrace t x y)) (norm : integral p (scalarNorm p t x y)) :
    integral p x ∧ integral p y := by
  have pp : p.Prime := Fact.out
  have tr2 : integral p ((scalarTrace t x y)^2) := by
    rw [pow_two]
    exact EllipticPrimeLocalBasis.mul pp trace trace
  have nm4 : integral p (4*(scalarNorm p t x y)) := by
    exact EllipticPrimeLocalBasis.mul pp (int p pp 4) norm
  have ds := EllipticPrimeLocalBasis.sub pp tr2 nm4
  let d : ℤ := t^2-4*(p:ℤ)
  have dInv : integral p ((d:ℚ)⁻¹) := by
    rw [←one_div]
    exact fraction (a:=1) (discriminantUnit p ord)
  have eq : (scalarTrace t x y)^2-4*(scalarNorm p t x y)=(d:ℚ)*y^2 := by
    simp only [scalarTrace,scalarNorm,d,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    norm_num only [Int.cast_ofNat]
    ring
  rw [eq] at ds
  have sy := EllipticPrimeLocalBasis.mul pp dInv ds
  have dn : (d:ℚ)≠0 := by
    have hd : d≠0 := by
      intro h
      apply discriminantUnit p ord
      change (p:ℤ)∣d
      rw [h]
      exact dvd_zero _
    exact_mod_cast hd
  rw [←mul_assoc,inv_mul_cancel₀ dn,one_mul] at sy
  have yi : integral p y := by
    intro h
    apply sy
    rw [Rat.den_pow,pow_two]
    exact dvd_mul_of_dvd_left h _
  have two : ¬(p:ℤ)∣(2:ℤ) := by
    intro hv
    have hd : p∣(2:ℕ) := Int.natCast_dvd_natCast.mp hv
    have hp := Nat.le_of_dvd (by decide : 0<(2:ℕ)) hd
    omega
  have xt := EllipticPrimeLocalBasis.sub pp trace
    (EllipticPrimeLocalBasis.mul pp (int p pp t) yi)
  have half : integral p ((2:ℚ)⁻¹) := by
    rw [←one_div]
    exact fraction (a:=1) two
  have xi := EllipticPrimeLocalBasis.mul pp xt half
  have e : (scalarTrace t x y-(t:ℚ)*y)*(2:ℚ)⁻¹=x := by unfold scalarTrace; ring
  rw [e] at xi
  exact ⟨xi,yi⟩

lemma scalarMatrixIntegral {p : ℕ} [Fact p.Prime] {t : ℤ} {x y : ℚ}
    (hx : integral p x) (hy : integral p y) : IntegralAt p (scalarMatrix p t x y) := by
  have pp : p.Prime := Fact.out
  intro i j
  fin_cases i <;> fin_cases j
  · exact hx
  · exact EllipticPrimeLocalBasis.mul pp (EllipticPrimeLocalBasis.neg (int p pp (p:ℤ))) hy
  · exact hy
  · exact EllipticPrimeLocalBasis.add pp hx (EllipticPrimeLocalBasis.mul pp (int p pp t) hy)

lemma companionCommutes (p : ℕ) (t : ℤ) (x y : ℚ) :
    rational (companion p t)*scalarMatrix p t x y=scalarMatrix p t x y*rational (companion p t) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply,Fin.sum_univ_two]
  · change (0:ℚ)*x+(-(p:ℚ))*y=x*0+(-(p:ℚ)*y)*1
    ring
  · change (0:ℚ)*(-(p:ℚ)*y)+(-(p:ℚ))*(x+(t:ℚ)*y)=x*(-(p:ℚ))+(-(p:ℚ)*y)*(t:ℚ)
    ring
  · change (1:ℚ)*x+(t:ℚ)*y=y*0+(x+(t:ℚ)*y)*1
    ring
  · change (1:ℚ)*(-(p:ℚ)*y)+(t:ℚ)*(x+(t:ℚ)*y)=y*(-(p:ℚ))+(x+(t:ℚ)*y)*(t:ℚ)
    ring

structure QuasiScalar (p : ℕ) (t : ℤ) where
  x : ℚ
  y : ℚ
  trace : integral p (scalarTrace t x y)
  norm : integral p (scalarNorm p t x y)

def QuasiScalar.matrix {p : ℕ} {t : ℤ} (s : QuasiScalar p t) : RMatrix :=
  scalarMatrix p t s.x s.y

def inBases {p : ℕ} {t : ℤ} {A B : MatrixTwo} (a : Normalization p t A)
    (b : Normalization p t B) (s : QuasiScalar p t) : RMatrix :=
  rational a.C*s.matrix*reciprocal b.C

lemma inBasesIntegral {p : ℕ} [Fact p.Prime] (p3 : 3<p) {t : ℤ} (ord : ¬(p:ℤ)∣t)
    {A B : MatrixTwo} (a : Normalization p t A) (b : Normalization p t B)
    (s : QuasiScalar p t) : IntegralAt p (inBases a b s) := by
  have pp : p.Prime := Fact.out
  obtain ⟨x,y⟩ := scalarIntegral p3 ord s.trace s.norm
  exact matrixMul pp (matrixMul pp (rational_entries p pp a.C) (scalarMatrixIntegral x y))
    (reciprocalIntegral b.unit)

lemma normalizationNe {p : ℕ} {t : ℤ} {A : MatrixTwo} (a : Normalization p t A) :
    det a.C≠0 := fun eq=>a.unit (eq ▸ dvd_zero _)

lemma normalizationInverse {p : ℕ} {t : ℤ} {A : MatrixTwo} (a : Normalization p t A) :
    reciprocal a.C*rational A=rational (companion p t)*reciprocal a.C := by
  calc
    _ = reciprocal a.C*(rational A*rational a.C)*reciprocal a.C := by
      simp only [mul_assoc,reciprocalRight (normalizationNe a),mul_one]
    _ = reciprocal a.C*(rational a.C*rational (companion p t))*reciprocal a.C := by
      rw [a.commutes]
    _ = _ := by
      rw [←mul_assoc (reciprocal a.C),reciprocalLeft (normalizationNe a),one_mul]

/-- The exact geometric information furnished by a rational isomorphism
between the chosen prime-to-characteristic quotients. At the characteristic
prime only trace and norm of the scalar are used. -/
structure AwayChange (p : ℕ) {t : ℤ} {A B : MatrixTwo}
    (a : Normalization p t A) (b : Normalization p t B) where
  forward : QuasiScalar p t
  backward : QuasiScalar p t
  reciprocalScalars : forward.matrix*backward.matrix=1
  away : ∀ ℓ : ℕ,ℓ.Prime → ℓ≠p →
    IntegralAt ℓ (inBases a b forward) ∧ IntegralAt ℓ (inBases b a backward)

def close {p : ℕ} [Fact p.Prime] (p3 : 3<p) {t : ℤ} (ord : ¬(p:ℤ)∣t) {A B : MatrixTwo}
    {a : Normalization p t A} {b : Normalization p t B} (D : AwayChange p a b) :
    LocalChange p A B where
  map := inBases a b D.forward
  inverse := inBases b a D.backward
  inverse_right := by
    unfold inBases
    calc
      _ = rational a.C*D.forward.matrix*(reciprocal b.C*rational b.C)*D.backward.matrix*
        reciprocal a.C := by simp only [mul_assoc]
      _ = _ := by
        rw [reciprocalLeft (normalizationNe b),mul_one,mul_assoc (rational a.C),
          D.reciprocalScalars,mul_one,reciprocalRight (normalizationNe a)]
  commutes := by
    unfold inBases
    have s : rational (companion p t)*D.forward.matrix=
        D.forward.matrix*rational (companion p t) :=
      companionCommutes p t D.forward.x D.forward.y
    calc
      _ = (rational A*rational a.C)*D.forward.matrix*reciprocal b.C := by
        simp only [mul_assoc]
      _ = rational a.C*(rational (companion p t)*D.forward.matrix)*reciprocal b.C := by
        rw [a.commutes,mul_assoc (rational a.C)]
      _ = rational a.C*D.forward.matrix*(rational (companion p t)*reciprocal b.C) := by
        rw [s]; simp only [mul_assoc]
      _ = _ := by rw [←normalizationInverse b]; simp only [mul_assoc]
  away := D.away
  atPrime := ⟨inBasesIntegral p3 ord a b D.forward,inBasesIntegral p3 ord b a D.backward⟩

end EllipticPrimeToPComparison
set_option linter.hashCommand false in
#print axioms EllipticPrimeToPComparison.close
