module

public import EllipticLocalLatticeGlue
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-! Astra 6.2. Ordinary rank-two lattices have an explicit cyclic basis
at the characteristic prime. No approximation or geometric choice is
needed to normalize their completion before taking a separable quotient. -/
noncomputable section
namespace EllipticPrimeLocalBasis
open EllipticFrobeniusForms EllipticLocalLatticeGlue
open scoped Matrix
open EllipticLocalLatticeGlue (rational_mul det_rational)
set_option maxHeartbeats 4800000
set_option maxRecDepth 9000

def integral (p : ℕ) (q : ℚ) : Prop := ¬p ∣ q.den

theorem int (p : ℕ) (pp : p.Prime) (x : ℤ) : integral p x := by
  simpa only [integral,Rat.den_intCast,Nat.dvd_one] using pp.ne_one

theorem add {p : ℕ} (pp : p.Prime) {x y : ℚ} (hx : integral p x) (hy : integral p y) :
    integral p (x+y) :=
  fun d => (pp.dvd_mul.mp (d.trans (Rat.add_den_dvd x y))).elim hx hy

theorem mul {p : ℕ} (pp : p.Prime) {x y : ℚ} (hx : integral p x) (hy : integral p y) :
    integral p (x*y) :=
  fun d => (pp.dvd_mul.mp (d.trans (Rat.mul_den_dvd x y))).elim hx hy

theorem neg {p : ℕ} {x : ℚ} (hx : integral p x) : integral p (-x) := by
  simpa only [integral,Rat.neg_den] using hx

theorem sub {p : ℕ} (pp : p.Prime) {x y : ℚ} (hx : integral p x) (hy : integral p y) :
    integral p (x-y) := by rw [sub_eq_add_neg]; exact add pp hx (neg hy)

theorem fraction {p : ℕ} {a b : ℤ} (unit : ¬(p:ℤ)∣b) : integral p ((a:ℚ)/b) := by
  intro d
  apply unit
  rw [←Rat.divInt_eq_div] at d
  exact (Int.natCast_dvd_natCast.mpr d).trans (Rat.den_dvd _ _)

theorem rational_entries (p : ℕ) (pp : p.Prime) (A : MatrixTwo) :
    IntegralAt p (rational A) := by
  intro i j
  fin_cases i <;> fin_cases j
  exacts [int p pp A.a,int p pp A.b,int p pp A.c,int p pp A.d]

theorem matrixMul {p : ℕ} (pp : p.Prime) {A B : RMatrix}
    (ha : IntegralAt p A) (hb : IntegralAt p B) : IntegralAt p (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact add pp (mul pp (ha i 0) (hb 0 j)) (mul pp (ha i 1) (hb 1 j))

def companion (p t : ℤ) : MatrixTwo := ⟨0,-p,1,t⟩

def cyclic (A : MatrixTwo) (x y : ℤ) : MatrixTwo :=
  ⟨x,A.a*x+A.b*y,y,A.c*x+A.d*y⟩

theorem cyclicCommute (A : MatrixTwo) (x y : ℤ) :
    EllipticFrobeniusForms.mul A (cyclic A x y)=
      EllipticFrobeniusForms.mul (cyclic A x y) (companion (det A) (trace A)) := by
  ext <;> simp only [cyclic,companion,EllipticFrobeniusForms.mul,trace,det] <;> ring

theorem cyclicUnit {p : ℕ} [Fact p.Prime] {t : ℤ} (A : Positive (p:ℤ) t)
    (ord : ¬(p:ℤ)∣t) :
    ∃ x y : ℤ, ¬(p:ℤ)∣det (cyclic A.1 x y) := by
  by_contra no
  push_neg at no
  have a : (p:ℤ)∣A.1.c := by
    simpa only [det,cyclic,mul_one,mul_zero,add_zero,one_mul,zero_mul,sub_zero] using no 1 0
  have b : (p:ℤ)∣ - A.1.b := by
    simpa only [det,cyclic,mul_one,mul_zero,zero_add,one_mul,zero_mul,zero_sub] using no 0 1
  have c : (p:ℤ)∣A.1.c+A.1.d-A.1.a-A.1.b := by
    convert no 1 1 using 1
    simp only [det,cyclic,mul_one,one_mul]
    ring
  have d : (p:ℤ)∣A.1.d-A.1.a := by
    have h := dvd_sub (dvd_sub c a) b
    convert h using 1
    ring
  apply ord
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have dz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  have az := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr a
  have bz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr b
  have hdet := congrArg (fun z : ℤ => (z:ZMod p)) A.2.2.1
  have htrace := congrArg (fun z : ℤ => (z:ZMod p)) A.2.1
  simp only [det,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self] at hdet
  simp only [trace,Int.cast_add] at htrace
  simp only [Int.cast_sub,sub_eq_zero] at dz
  simp only [Int.cast_neg,neg_eq_zero] at bz
  rw [az,bz,mul_zero,sub_zero,dz] at hdet
  have u : (A.1.a:ZMod p)=0 := (mul_eq_zero.mp hdet).elim id id
  rw [←htrace,dz,u,zero_add]

def adjugate (C : MatrixTwo) : MatrixTwo := ⟨C.d,-C.b,-C.c,C.a⟩

private lemma adjugate_right (C : MatrixTwo) :
    rational C * rational (adjugate C) = (det C:ℚ) • (1:RMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals rw [Matrix.mul_apply,Fin.sum_univ_two]
  · change (C.a:ℚ)*C.d+C.b*(-C.c)=(det C:ℚ)*1
    simp only [det,Int.cast_sub,Int.cast_mul]
    ring
  · change (C.a:ℚ)*(-C.b)+C.b*C.a=(det C:ℚ)*0
    ring
  · change (C.c:ℚ)*C.d+C.d*(-C.c)=(det C:ℚ)*0
    ring
  · change (C.c:ℚ)*(-C.b)+C.d*C.a=(det C:ℚ)*1
    simp only [det,Int.cast_sub,Int.cast_mul]
    ring

def reciprocal (C : MatrixTwo) : RMatrix := ((det C:ℚ)⁻¹) • rational (adjugate C)

theorem reciprocalRight {C : MatrixTwo} (nz : det C≠0) :
    rational C*reciprocal C=1 := by
  rw [reciprocal,Matrix.mul_smul,adjugate_right,smul_smul,inv_mul_cancel₀,one_smul]
  exact_mod_cast nz

theorem reciprocalLeft {C : MatrixTwo} (nz : det C≠0) :
    reciprocal C*rational C=1 := by
  exact mul_eq_one_comm.mp (reciprocalRight nz)

theorem reciprocalIntegral {p : ℕ} {C : MatrixTwo} (unit : ¬(p:ℤ)∣det C) :
    IntegralAt p (reciprocal C) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change integral p ((det C:ℚ)⁻¹*(C.d:ℚ))
    rw [mul_comm,←div_eq_mul_inv]; exact fraction unit
  · change integral p ((det C:ℚ)⁻¹*((-C.b:ℤ):ℚ))
    rw [mul_comm,←div_eq_mul_inv]; exact fraction unit
  · change integral p ((det C:ℚ)⁻¹*((-C.c:ℤ):ℚ))
    rw [mul_comm,←div_eq_mul_inv]; exact fraction unit
  · change integral p ((det C:ℚ)⁻¹*(C.a:ℚ))
    rw [mul_comm,←div_eq_mul_inv]; exact fraction unit

structure Normalization (p : ℕ) (t : ℤ) (A : MatrixTwo) where
  C : MatrixTwo
  unit : ¬(p:ℤ)∣det C
  commutes : rational A*rational C=rational C*rational (companion (p:ℤ) t)

def normal {p : ℕ} [Fact p.Prime] {t : ℤ} (A : Positive (p:ℤ) t)
    (ord : ¬(p:ℤ)∣t) : Normalization p t A.1 := by
  let x := Classical.choose (cyclicUnit A ord)
  let y := Classical.choose (Classical.choose_spec (cyclicUnit A ord))
  refine ⟨cyclic A.1 x y,Classical.choose_spec (Classical.choose_spec (cyclicUnit A ord)),?_⟩
  rw [←rational_mul,←rational_mul,cyclicCommute,A.2.2.1,A.2.1]

end EllipticPrimeLocalBasis
set_option linter.hashCommand false in
#print axioms EllipticPrimeLocalBasis.normal
