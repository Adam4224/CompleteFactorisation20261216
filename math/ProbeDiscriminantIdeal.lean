module

public import ProbeDiscriminantLocal
public import ProbeHalfClass
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

/-! Astra 6.2. For the quadratic extension attached to a supported
square class, the field-norm ideal of the different divides (4r),
where the single element r covers the allowed prime ideals. -/

noncomputable section
namespace ProbeDiscriminantIdeal
open IsDedekindDomain Polynomial UniqueFactorizationMonoid PublicFieldSquares
open scoped NumberField Classical nonZeroDivisors

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsScalarTower (𝓞 K) (𝓞 L) L] [IsIntegralClosure (𝓞 L) (𝓞 K) L]
  [NoZeroSMulDivisors (𝓞 K) (𝓞 L)] [FiniteDimensional K L] [Algebra.IsSeparable K L]

local notation "R" => (𝓞 K)
local notation "B" => (𝓞 L)

def differentNorm : Ideal R :=
  Ideal.span ((NumberField.RingOfIntegers.norm K) '' (differentIdeal R B : Set B))

theorem norm_of_double_in_different (deg : Module.finrank K L = 2)
    (a : R) (x : B) (gen : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (minpolyX : minpoly R x = X^2 - C a) (xsq : x^2 = algebraMap R B a) :
    4*a ∈ differentNorm (K := K) (L := L) := by
  have D : aeval x (derivative (minpoly R x)) = 2 * x := by
    rw [minpolyX]
    simp [derivative_pow] <;> exact Or.inl (map_ofNat (algebraMap R B) 2)
  have mem : 2 * x ∈ differentIdeal R B := by
    rw [← D]
    exact aeval_derivative_mem_differentIdeal R K L x gen
  have fromNorm : NumberField.RingOfIntegers.norm K (2*x) ∈ differentNorm (K := K) (L := L) :=
    Ideal.subset_span ⟨_, mem, rfl⟩
  have square : ((2 : B) * x)^2 = algebraMap R B (4*a) := by
    rw [mul_pow, xsq, map_mul, map_ofNat]
    norm_num
  have hsq := congrArg (NumberField.RingOfIntegers.norm K) square
  rw [map_pow, NumberField.RingOfIntegers.norm_algebraMap K (L := L) (4*a), deg] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h ▸ fromNorm
  · rw [h] at fromNorm
    simpa only [neg_neg] using (differentNorm (K := K) (L := L)).neg_mem fromNorm

private theorem span_count_of_unit (v : HeightOneSpectrum R) (a : R) (y : Kˣ)
    (rep : (y : K) = algebraMap R K a) :
    FractionalIdeal.count K v (Ideal.span {a} : Ideal R) =
      -Multiplicative.toAdd (v.valuationOfNeZero y) := by
  rw [← ProbeHalfClass.principal_count, coe_toPrincipalIdeal, rep,
    ← FractionalIdeal.coeIdeal_span_singleton]

private theorem prime_count_pos (v : HeightOneSpectrum R) (r : R) (rn : r ≠ 0)
    (hr : r ∈ v.asIdeal) :
    1 ≤ FractionalIdeal.count K v (Ideal.span {r} : Ideal R) := by
  have spanNZ : Ideal.span ({r} : Set R) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact rn
  have div : v.asIdeal ∣ Ideal.span {r} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hr)
  rw [FractionalIdeal.count_coe K v spanNZ]
  exact_mod_cast (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr spanNZ)
    v.associates_irreducible).mp (by
      simpa only [pow_one, Associates.dvd_eq_le] using Associates.mk_dvd_mk.mpr div)

private theorem span_product_count (v : HeightOneSpectrum R) (a b : R)
    (an : a ≠ 0) (bn : b ≠ 0) :
    FractionalIdeal.count K v (Ideal.span {a*b} : Ideal R) =
      FractionalIdeal.count K v (Ideal.span {a} : Ideal R) +
        FractionalIdeal.count K v (Ideal.span {b} : Ideal R) := by
  rw [← Ideal.span_singleton_mul_span_singleton, FractionalIdeal.coeIdeal_mul]
  apply FractionalIdeal.count_mul
  all_goals
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero, Ideal.span_singleton_eq_bot]
    assumption

private theorem count_assoc_eq_normalized (I P : Ideal R) (In : I ≠ 0) (Pp : P.IsPrime)
    (Pn : P ≠ ⊥) :
    (Associates.mk P).count (Associates.mk I).factors = Multiset.count P (normalizedFactors I) := by
  letI : P.IsPrime := Pp
  have hI : Associates.mk I ≠ 0 := Associates.mk_ne_zero.mpr In
  have hP : Irreducible (Associates.mk P) :=
    Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime Pn Pp).irreducible
  apply (Ideal.count_normalizedFactors_eq (p := P) (x := I) _ _).symm
  all_goals
    rw [← Ideal.dvd_iff_le, ← Associates.mk_dvd_mk, Associates.mk_pow]
    simp only [Associates.dvd_eq_le]
    rw [Associates.prime_pow_dvd_iff_le hI hP]
  omega

private theorem ideal_le_of_counts {I J : Ideal R} (i : I ≠ 0) (j : J ≠ 0)
    (counts : ∀ v : HeightOneSpectrum R, FractionalIdeal.count K v J ≤ FractionalIdeal.count K v I) :
    I ≤ J := by
  apply Ideal.dvd_iff_le.mp
  apply (dvd_iff_normalizedFactors_le_normalizedFactors j i).mpr
  apply Multiset.le_iff_count.mpr
  intro P
  by_cases hP : P ∈ normalizedFactors J
  · have pr := prime_of_normalized_factor _ hP
    let v : HeightOneSpectrum R := ⟨P, Ideal.isPrime_of_prime pr, pr.ne_zero⟩
    have hv := counts v
    rw [FractionalIdeal.count_coe K v j, FractionalIdeal.count_coe K v i] at hv
    change ((Associates.mk P).count (Associates.mk J).factors : ℤ) ≤
      ((Associates.mk P).count (Associates.mk I).factors : ℤ) at hv
    rw [count_assoc_eq_normalized J P j (Ideal.isPrime_of_prime pr) pr.ne_zero,
      count_assoc_eq_normalized I P i (Ideal.isPrime_of_prime pr) pr.ne_zero] at hv
    exact_mod_cast hv
  · rw [Multiset.count_eq_zero.mpr hP]
    exact Nat.zero_le _

theorem differentNorm_dvd_bound (deg : Module.finrank K L = 2)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (gen : Algebra.adjoin K {τ} = ⊤) (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (S : Set (HeightOneSpectrum R)) (support : (QuotientGroup.mk u : SquareClass K) ∈
      @selmerGroup R _ _ K _ _ _ S 2)
    (r : R) (rn : r ≠ 0) (cover : ∀ v ∈ S, r ∈ v.asIdeal) :
    differentNorm (K := K) (L := L) ∣ Ideal.span {4*r} := by
  have localRep (v : HeightOneSpectrum R) :
      ∃ a : R, a ≠ 0 ∧ (4*a) ∈ differentNorm (K := K) (L := L) ∧
        FractionalIdeal.count K v (Ideal.span {a} : Ideal R) ≤
          FractionalIdeal.count K v (Ideal.span {r} : Ideal R) := by
    let ε : ℕ := if (2 : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) then 0 else 1
    have εone : (ε : ℤ) ≤ 1 := by
      dsimp only [ε]
      split <;> norm_num
    have parity : (2 : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) + ε := by
      by_cases h : (2 : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u)
      · simp [ε, h]
      · simp only [ε, if_neg h, Nat.cast_one]
        omega
    obtain ⟨a, y, rep, same, val⟩ :=
      ProbeDiscriminantLocal.normalized_integral_representative v u ε parity
    obtain ⟨x, xsq, xgen, xpoly⟩ := QuadraticProbeExtension.integral_generator τsq gen rep same nontriv
    have an : a ≠ 0 := by
      intro h
      exact y.ne_zero (by rw [rep, h, map_zero])
    refine ⟨a, an, norm_of_double_in_different deg a x xgen xpoly xsq, ?_⟩
    rw [span_count_of_unit v a y rep, val, neg_neg]
    by_cases hv : v ∈ S
    · exact εone.trans (prime_count_pos v r rn (cover v hv))
    · have h := ProbeLocalRepresentative.valuation_even v u (support v hv)
      simpa [ε, h] using FractionalIdeal.count_coe_nonneg K v (Ideal.span {r} : Ideal R)
  let D := differentNorm (K := K) (L := L)
  have dn : D ≠ 0 := by
    intro hd
    obtain ⟨p, hp⟩ := Ideal.exists_maximal (α := R)
    let v : HeightOneSpectrum R := ⟨p, hp.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)⟩
    obtain ⟨a, an, hmem, _⟩ := localRep v
    change 4*a ∈ D at hmem
    rw [hd, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact mul_ne_zero (by norm_num : (4 : R) ≠ 0) an hmem
  apply Ideal.dvd_iff_le.mpr
  apply ideal_le_of_counts (j := dn)
  · rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (by norm_num) rn
  · intro v
    obtain ⟨a, an, hmem, less⟩ := localRep v
    have Jn : (Ideal.span ({4*a} : Set R)) ≠ 0 := by
      rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
      exact mul_ne_zero (by norm_num) an
    have leD : Ideal.span ({4*a} : Set R) ≤ D := (Ideal.span_singleton_le_iff_mem _).mpr hmem
    refine (FractionalIdeal.count_mono K v (FractionalIdeal.coeIdeal_ne_zero.mpr Jn)
      ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr leD)).trans ?_
    rw [span_product_count v _ _ (by norm_num) an, span_product_count v _ _ (by norm_num) rn]
    exact add_le_add_right less _

end ProbeDiscriminantIdeal

#print axioms ProbeDiscriminantIdeal.norm_of_double_in_different
#print axioms ProbeDiscriminantIdeal.differentNorm_dvd_bound
