module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Clearing a field square in a possibly nonmaximal monogenic order. -/

open NumberField Polynomial
open scoped NumberField
namespace FieldReconstruction

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 2000000 in
/-- The derivative of the minimal polynomial belongs to the conductor, even
when the power order fails to be maximal at primes dividing the input. -/
theorem derivativeClears (b x : 𝓞 K)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤) :
    aeval b (derivative (minpoly ℤ b)) * x ∈ Algebra.adjoin ℤ {b} := by
  let d : 𝓞 K := aeval b (derivative (minpoly ℤ b))
  have hEq : conductor ℤ b * differentIdeal ℤ (𝓞 K) = Ideal.span {d} :=
    conductor_mul_differentIdeal ℤ ℚ K (B := 𝓞 K) b gen
  have hProd : d ∈ conductor ℤ b * differentIdeal ℤ (𝓞 K) :=
    hEq.symm ▸ Ideal.mem_span_singleton_self d
  have hCond : d ∈ conductor ℤ b := Ideal.mul_le_left hProd
  exact (mem_conductor_iff.mp hCond) x

/-- From a square in the actual field, produce an integer polynomial for a
square root after multiplying by the derivative squared. -/
theorem integralPolynomialRoot (b target : 𝓞 K)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (square : ∃ w : K, w^2 = algebraMap (𝓞 K) K target) :
    ∃ p : ℤ[X], (aeval b p)^2 = (aeval b (derivative (minpoly ℤ b)))^2 * target := by
  obtain ⟨w,hw⟩ := square
  have iw : IsIntegral ℤ w := IsIntegral.of_pow (show 0<2 by decide)
    (hw.symm ▸ RingOfIntegers.isIntegral_coe target)
  let z : 𝓞 K := ⟨w,iw⟩
  have hz : z^2 = target := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact hw
  have clear := derivativeClears b z gen
  rw [Algebra.adjoin_singleton_eq_range_aeval] at clear
  obtain ⟨p,hp⟩ := clear
  refine ⟨p,?_⟩
  change aeval b p = _ at hp
  rw [hp,mul_pow,hz]


/-- A polynomial witness in the exact public order. The input identity is in
the number field. Evaluation at a modular root then transports the resulting
polynomial divisibility certificate to a composite residue ring. -/
theorem certificate (b : 𝓞 K) (U V : ℤ[X]) (N : ℕ) (m : ZMod N)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (square : ∃ w : K, algebraMap (𝓞 K) K (aeval b U) =
      w^2 * algebraMap (𝓞 K) K (aeval b V))
    (root : aeval m (minpoly ℤ b) = 0)
    (unitD : IsUnit (aeval m (derivative (minpoly ℤ b))))
    (unitV : IsUnit (aeval m V)) :
    let g := minpoly ℤ b
    ∃ p : ℤ[X], g ∣ p^2 - (derivative g)^2 * U * V ∧
      (aeval m p * (aeval m (derivative g))⁻¹ * (aeval m V)⁻¹)^2 =
        aeval m U * (aeval m V)⁻¹ := by
  obtain ⟨w,hw⟩ := square
  let coeK := algebraMap (𝓞 K) K
  have sq : ∃ x : K, x^2 = coeK (aeval b (U*V)) := by
    refine ⟨w * coeK (aeval b V),?_⟩
    rw [map_mul,map_mul]
    change _ = algebraMap (𝓞 K) K (aeval b U) * _
    rw [hw]; ring
  obtain ⟨p,hp⟩ := integralPolynomialRoot b _ gen sq
  have hdiv : minpoly ℤ b ∣ p^2 - (derivative (minpoly ℤ b))^2*U*V := by
    apply minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral b)
    rw [map_sub,map_pow,map_mul,map_mul,map_pow,hp,map_mul,mul_assoc,sub_self]
  refine ⟨p,hdiv,?_⟩
  have hmod := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv root
  simp only [map_sub,map_pow,map_mul,sub_eq_zero] at hmod
  let d := aeval m (derivative (minpoly ℤ b))
  let v := aeval m V
  have hd : d*d⁻¹=1 := ZMod.mul_inv_of_unit _ unitD
  have hv : v*v⁻¹=1 := ZMod.mul_inv_of_unit _ unitV
  change (aeval m p * d⁻¹ * v⁻¹)^2 = aeval m U * v⁻¹
  change (aeval m p)^2 = d^2 * _ * v at hmod
  calc
    _ = (aeval m p)^2 * (d⁻¹)^2 * (v⁻¹)^2 := by ring
    _ = (d*d⁻¹)^2 * (v*v⁻¹) * (aeval m U * v⁻¹) := by rw [hmod]; ring
    _ = _ := by rw [hd,hv]; ring

#print axioms certificate

#print axioms derivativeClears
#print axioms integralPolynomialRoot
end FieldReconstruction
