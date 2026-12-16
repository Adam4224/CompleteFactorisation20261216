module

public import ProbeCanonicalPopulation
public import ProbePolynomialDiscriminant
public import ProbePrintedWindow

@[expose] public section

/-! Astra 6.2. The printed window excludes the bad support and
the primes where the public polynomial has a multiple root. -/

noncomputable section
namespace ProbePrintedArithmetic
open Polynomial NumberField SignedCertificates IsDedekindDomain Finset ProbeCanonicalPopulation
open scoped NumberField Classical

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)

theorem int_unit_of_lt {p : ℕ} {a : ℤ} (ha : a ≠ 0) (lt : a.natAbs < p) :
    (a : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hd' : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (not_le_of_gt lt) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd')

theorem outside_support {x D : ℕ} (hD : 0 < D) (P : PrimeWindow K x) (large : D < (data P).p) :
    (data P).P ∉ ProbeMinkowskiAllowance.support (K := K) D := by
  let q := data P
  letI : Fact q.p.Prime := ⟨q.prime⟩
  intro h
  change (D : R) ∈ q.P.asIdeal at h
  have hzero := congrArg q.residue (Ideal.Quotient.eq_zero_iff_mem.mpr h :
    Ideal.Quotient.mk q.P.asIdeal (D : R) = 0)
  rw [map_natCast, map_natCast, map_zero] at hzero
  have hd : q.p ∣ D := (ZMod.natCast_eq_zero_iff D q.p).mp hzero
  exact (not_le_of_gt large) (Nat.le_of_dvd hD hd)

private theorem norm_zero_of_degenerate_root {p : ℕ} [Fact p.Prime] (b : R) (r : ZMod p)
    (root : aeval r (minpoly ℤ b) = 0) (g : ℤ[X]) (zero : aeval r g = 0) :
    (Algebra.norm ℤ (aeval b g) : ZMod p) = 0 := by
  let a := aeval b g
  let basis := NumberField.RingOfIntegers.basis K
  let M := Algebra.leftMulMatrix basis a
  have hc : aeval a M.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly M
  have vanishes : aeval b (M.charpoly.comp g) = 0 := by rwa [Polynomial.aeval_comp]
  have hdiv := minpoly.isIntegrallyClosed_dvd b.isIntegral vanishes
  have reduce := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv root
  rw [Polynomial.aeval_comp, zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at reduce
  change ((M.charpoly.coeff 0 : ℤ) : ZMod p) = 0 at reduce
  rw [Algebra.norm_eq_matrix_det basis, Matrix.det_eq_sign_charpoly_coeff, Int.cast_mul]
  change _ * ((M.charpoly.coeff 0 : ℤ) : ZMod p) = 0
  rw [reduce, mul_zero]

theorem simple_of_order_discr {p : ℕ} [Fact p.Prime] (b : R) (r : ZMod p)
    (gen : Algebra.adjoin ℚ {algebraMap R K b} = ⊤)
    (root : aeval r (minpoly ℤ b) = 0)
    (discr : (ProbeGlobalDiscriminant.orderDiscriminant b : ZMod p) ≠ 0) :
    aeval r (derivative (minpoly ℤ b)) ≠ 0 := by
  intro h
  apply discr
  rw [ProbePolynomialDiscriminant.order_discr_eq_signed_derivative_norm b gen _ rfl, Int.cast_mul,
    norm_zero_of_degenerate_root b r root _ h, mul_zero]

theorem simple_public {f : ℤ[X]} {p : ℕ} [Fact p.Prime] (b : R) (A : ℤ) (r : ZMod p)
    (gen : Algebra.adjoin ℚ {algebraMap R K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : (A : ZMod p) ≠ 0) (root : aeval r f = 0)
    (discr : (ProbeGlobalDiscriminant.orderDiscriminant b : ZMod p) ≠ 0) :
    aeval r (derivative f) ≠ 0 := by
  let Aunit := isUnit_iff_ne_zero.mpr unitA
  have e := Polynomial.scaleRoots_eval₂_eq_zero (p := f) (s := A) (Int.castRingHom (ZMod p)) root
  change aeval ((A : ZMod p) * r) (f.scaleRoots A) = 0 at e
  rw [scaled, map_mul, aeval_C] at e
  have root' := Aunit.mul_left_cancel (e.trans (mul_zero _).symm)
  exact fun h => simple_of_order_discr b _ gen root' discr
    ((PublicAnchorGuards.scaled_derivative_zero A r scaled Aunit).mpr h)

end ProbePrintedArithmetic

#print axioms ProbePrintedArithmetic.outside_support
#print axioms ProbePrintedArithmetic.simple_public
