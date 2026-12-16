module

public import QuadraticProbeExtension
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

/-! Astra 6.2. Normalize the actual supported square class at each
finite prime, and bound the valuation of the quadratic different. -/

noncomputable section
namespace ProbeDiscriminantLocal
open Polynomial IsDedekindDomain PublicFieldSquares
open scoped NumberField Classical nonZeroDivisors

section Normalize
variable {K : Type*} [Field K] [NumberField K]

abbrev q : Kˣ →* SquareClass K := QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range

theorem normalized_integral_representative (v : HeightOneSpectrum (𝓞 K))
    (u : Kˣ) (ε : ℕ) (parity : (2 : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) + ε) :
    ∃ a : 𝓞 K, ∃ y : Kˣ, (y : K) = algebraMap (𝓞 K) K a ∧ q y = q u ∧
      Multiplicative.toAdd (v.valuationOfNeZero y) = -(ε : ℤ) := by
  obtain ⟨k, hk⟩ := parity
  obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
  let π := algebraMap (𝓞 K) K p
  have vp : v.valuation K π = Multiplicative.ofAdd (-1 : ℤ) := by
    rw [show π = algebraMap (𝓞 K) K p by rfl, v.valuation_of_algebraMap]
    exact hp
  have pn : π ≠ 0 := (Valuation.ne_zero_iff _).mp (vp.trans_ne WithZero.coe_ne_zero)
  let pu := Units.mk0 π pn
  have plog : Multiplicative.toAdd (v.valuationOfNeZero pu) = -1 := by
    apply congrArg Multiplicative.toAdd
    exact WithZero.coe_inj.mp ((v.valuationOfNeZero_eq _).trans vp)
  let z := u * (pu ^ k)^2
  have zlog : Multiplicative.toAdd (v.valuationOfNeZero z) = -(ε : ℤ) := by
    simp only [z, map_mul, map_pow, map_zpow, toAdd_mul, Int.toAdd_pow, Int.toAdd_zpow, plog]
    norm_num
    linarith only [hk]
  let t := z / pu^ε
  have vt : v.valuation K (t : K) = 1 := by
    rw [← v.valuationOfNeZero_eq, ← WithZero.coe_one]
    apply WithZero.coe_inj.mpr
    apply Multiplicative.toAdd.injective
    simp only [t, _root_.map_div, map_pow, toAdd_div, Int.toAdd_pow, toAdd_one, zlog, plog]
    ring
  obtain ⟨a, b, _, hb, hdiv⟩ := ProbeLocalRepresentative.fraction_of_valuation_one v (t : K) vt
  have bn : algebraMap (𝓞 K) K b ≠ 0 := by
    intro hz
    have zeroB : b = 0 := IsFractionRing.injective (𝓞 K) K (hz.trans (map_zero _).symm)
    exact hb (zeroB ▸ v.asIdeal.zero_mem)
  let bu := Units.mk0 (algebraMap (𝓞 K) K b) bn
  have bval : v.valuationOfNeZero bu = 1 := by
    apply WithZero.coe_inj.mp
    rw [v.valuationOfNeZero_eq, WithZero.coe_one]
    exact (ProbeLocalRepresentative.integral_valuation_one_iff v).mpr hb
  have mulb : (z : K) * algebraMap (𝓞 K) K b = π^ε * algebraMap (𝓞 K) K a := by
    have hd := hdiv
    change (↑(z / pu^ε) : K) * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a at hd
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] at hd
    change ((z : K) / π^ε) * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a at hd
    field_simp [pn] at hd
    exact hd
  refine ⟨p^ε * a * b, z * bu^2, ?_, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_mul, map_pow]
    change (z : K) * (algebraMap (𝓞 K) K b)^2 =
      π^ε * algebraMap (𝓞 K) K a * algebraMap (𝓞 K) K b
    rw [pow_two, ← mul_assoc, mulb]
  · have sq (w : Kˣ) : q (w^2 : Kˣ) = 1 := by
      change (QuotientGroup.mk (w^2) : SquareClass K) = 1
      exact (QuotientGroup.eq_one_iff (w^2)).mpr ⟨w, rfl⟩
    have multiply_square (a b : Kˣ) : q (a * b^2) = q a :=
      (map_mul q a (b^2)).trans ((congrArg (q a * ·) (sq b)).trans (mul_one (q a)))
    exact (multiply_square z bu).trans (multiply_square u (pu^k))
  · simp only [map_mul, map_pow, bval, one_pow, mul_one, zlog]

end Normalize

section Different
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsScalarTower (𝓞 K) (𝓞 L) L] [IsIntegralClosure (𝓞 L) (𝓞 K) L]
  [NoZeroSMulDivisors (𝓞 K) (𝓞 L)] [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem quadratic_different_local_exponent (v : HeightOneSpectrum (𝓞 L))
    (a : 𝓞 K) (x : 𝓞 L) (xn : x ≠ 0)
    (gen : Algebra.adjoin K {algebraMap (𝓞 L) L x} = ⊤)
    (minpolyX : minpoly (𝓞 K) x = X^2 - C a) (xsq : x^2 = algebraMap (𝓞 K) (𝓞 L) a) :
    (2 : ℤ) * FractionalIdeal.count L v (differentIdeal (𝓞 K) (𝓞 L)) ≤
      FractionalIdeal.count L v
        (Ideal.span {algebraMap (𝓞 K) (𝓞 L) (4*a)} : Ideal (𝓞 L)) := by
  have D : aeval x (derivative (minpoly (𝓞 K) x)) = 2 * x := by
    rw [minpolyX]
    simp [derivative_pow] <;> exact Or.inl (map_ofNat (algebraMap (𝓞 K) (𝓞 L)) 2)
  have mem : 2 * x ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [← D]
    exact aeval_derivative_mem_differentIdeal (𝓞 K) K L x gen
  let J : Ideal (𝓞 L) := Ideal.span {(2 : 𝓞 L) * x}
  have leDI : J ≤ differentIdeal (𝓞 K) (𝓞 L) :=
    (Ideal.span_singleton_le_iff_mem _).mpr mem
  have Jn : J ≠ 0 := by
    rw [Ideal.zero_eq_bot, show J = Ideal.span {(2 : 𝓞 L) * x} by rfl,
      ne_eq, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (by norm_num) xn
  have cmp := FractionalIdeal.count_mono L v (FractionalIdeal.coeIdeal_ne_zero.mpr Jn)
    ((FractionalIdeal.coeIdeal_le_coeIdeal L).mpr leDI)
  have JJ : J^2 = Ideal.span {algebraMap (𝓞 K) (𝓞 L) (4*a)} := by
    change Ideal.span {(2 : 𝓞 L)*x}^2 = _
    rw [Ideal.span_singleton_pow, mul_pow, xsq, map_mul, map_ofNat]
    norm_num
  rw [← JJ, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
  exact mul_le_mul_of_nonneg_left cmp (by norm_num)

end Different
end ProbeDiscriminantLocal

#print axioms ProbeDiscriminantLocal.normalized_integral_representative
#print axioms ProbeDiscriminantLocal.quadratic_different_local_exponent
