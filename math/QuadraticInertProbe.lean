module

public import ProbeDegreeOne
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.KummerDedekind

@[expose] public section

/-! Astra 6.2. The algebraic Frobenius test for the actual residue at a
degree-one prime of a quadratic probe extension. -/

noncomputable section
namespace QuadraticInertProbe
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped NumberField Classical

section Relative
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsScalarTower (𝓞 K) (𝓞 L) L] [IsIntegralClosure (𝓞 L) (𝓞 K) L]
  [NoZeroSMulDivisors (𝓞 K) (𝓞 L)] [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {p : ℕ} [Fact p.Prime]

private theorem local_conductor_coprime (φ : 𝓞 K →+* ZMod p) (x : 𝓞 L) (a : 𝓞 K)
    (gen : Algebra.adjoin K {algebraMap (𝓞 L) L x} = ⊤)
    (minpolyX : minpoly (𝓞 K) x = X^2 - C a)
    (xsq : x^2 = algebraMap (𝓞 K) (𝓞 L) a) (odd : p ≠ 2) (unitA : φ a ≠ 0) :
    (conductor (𝓞 K) x).comap (algebraMap (𝓞 K) (𝓞 L)) ⊔ RingHom.ker φ = ⊤ := by
  let P := (ProbeDegreeOne.primeOfReduction φ).asIdeal
  have pMax : P.IsMaximal := (ProbeDegreeOne.primeOfReduction φ).isMaximal
  let Cn := (conductor (𝓞 K) x).comap (algebraMap (𝓞 K) (𝓞 L))
  have D : aeval x (derivative (minpoly (𝓞 K) x)) = 2 * x := by
    rw [minpolyX]
    simp [derivative_pow] <;> exact Or.inl (map_ofNat (algebraMap (𝓞 K) (𝓞 L)) 2)
  have Dmem : (2 : 𝓞 L) * x ∈ conductor (𝓞 K) x := by
    rw [← D]
    have hd := Ideal.mem_span_singleton_self (aeval x (derivative (minpoly (𝓞 K) x)))
    rw [← conductor_mul_differentIdeal (𝓞 K) K L x gen] at hd
    exact Ideal.mul_le_left hd
  have four : (4 : 𝓞 K) * a ∈ Cn := by
    change algebraMap (𝓞 K) (𝓞 L) ((4 : 𝓞 K) * a) ∈ conductor (𝓞 K) x
    rw [map_mul, map_ofNat, ← xsq]
    rw [show (4 : 𝓞 L) * x^2 = (2*x)*(2*x) by ring]
    exact (conductor (𝓞 K) x).mul_mem_left _ Dmem
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hp := (Fact.out : p.Prime).two_le
    exact odd (le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) hd) hp)
  have fourNot : (4 : 𝓞 K) * a ∉ P := by
    change φ ((4 : 𝓞 K) * a) ≠ 0
    rw [map_mul, map_ofNat, show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero two two) unitA
  change Cn ⊔ P = ⊤
  by_contra h
  have eq := pMax.eq_of_le h (le_sup_right : P ≤ Cn ⊔ P)
  exact fourNot (eq.symm ▸ (le_sup_left : Cn ≤ Cn ⊔ P) four)

set_option maxHeartbeats 800000 in
theorem inert_negative (φ : 𝓞 K →+* ZMod p) (x : 𝓞 L) (a : 𝓞 K)
    (gen : Algebra.adjoin K {algebraMap (𝓞 L) L x} = ⊤)
    (minpolyX : minpoly (𝓞 K) x = X^2 - C a)
    (xsq : x^2 = algebraMap (𝓞 K) (𝓞 L) a) (odd : p ≠ 2) (unitA : φ a ≠ 0)
    (inert : (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (RingHom.ker φ)).IsPrime) :
    quadraticChar (ZMod p) (φ a) = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  intro hSquare
  let v := ProbeDegreeOne.primeOfReduction φ
  let P := v.asIdeal
  letI : P.IsMaximal := v.isMaximal
  letI : Field ((𝓞 K) ⧸ P) := Ideal.Quotient.field P
  let mk := Ideal.Quotient.mk P
  let e : (𝓞 K) ⧸ P ≃+* ZMod p :=
    φ.quotientKerEquivOfSurjective (ProbeDegreeOne.reduction_surjective φ)
  obtain ⟨t, ht⟩ := hSquare
  let s := e.symm t
  have val : mk a = s * s := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    exact ht
  have sz : s ≠ 0 := by
    intro hz
    apply unitA
    have hm : mk a = 0 := by rw [val, hz, zero_mul]
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hm
  have two : (2 : (𝓞 K) ⧸ P) ≠ 0 := by
    intro h
    have eh := congrArg e h
    rw [map_ofNat, map_zero] at eh
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp eh
    exact odd (le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) hd) (Fact.out : p.Prime).two_le)
  have diff : (X - C s : ((𝓞 K) ⧸ P)[X]) ≠ X - C (-s) := by
    intro he
    have hh := congrArg (fun q : ((𝓞 K) ⧸ P)[X] => q.eval s) he
    simp only [eval_sub, eval_X, eval_C, sub_self, sub_neg_eq_add, ← two_mul] at hh
    exact (mul_ne_zero two sz) hh.symm
  have fac : (minpoly (𝓞 K) x).map mk = (X - C s) * (X - C (-s)) := by
    rw [minpolyX, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, val]
    have cm := (C : ((𝓞 K) ⧸ P) →+* ((𝓞 K) ⧸ P)[X]).map_mul s s
    have cn := (C : ((𝓞 K) ⧸ P) →+* ((𝓞 K) ⧸ P)[X]).map_neg s
    rw [cm, cn]
    ring
  let left := (X - C s : ((𝓞 K) ⧸ P)[X])
  let right := (X - C (-s) : ((𝓞 K) ⧸ P)[X])
  have il : Irreducible left := irreducible_X_sub_C _
  have ir : Irreducible right := irreducible_X_sub_C _
  have ml : normalize left = left := (monic_X_sub_C _).normalize_eq_self
  have mr : normalize right = right := (monic_X_sub_C _).normalize_eq_self
  have norms : normalizedFactors ((minpoly (𝓞 K) x).map mk) = {left} + {right} := by
    rw [fac, normalizedFactors_mul il.ne_zero ir.ne_zero, normalizedFactors_irreducible il,
      normalizedFactors_irreducible ir, ml, mr]
  let M := Ideal.map (algebraMap (𝓞 K) (𝓞 L)) P
  have injective : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hz : a • (1 : 𝓞 L) = 0 := by simpa only [Algebra.smul_def, mul_one] using ha
    exact (smul_eq_zero.mp hz).resolve_right one_ne_zero
  have Mne : M ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_of_injective injective]
    exact v.ne_bot
  have Mprime : Prime M := Ideal.prime_of_isPrime Mne inert
  have Mnorm : normalizedFactors M = {M} := by
    rw [normalizedFactors_irreducible Mprime.irreducible]
    simp
  have onlyM (J : Ideal (𝓞 L)) (hJ : J ∈ normalizedFactors M) : J = M := by
    rwa [Mnorm, Multiset.mem_singleton] at hJ
  let eqv := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
    (x := x) (I := P) (inferInstance : P.IsMaximal) v.ne_bot
    (local_conductor_coprime φ x a gen minpolyX xsq odd unitA)
    (IsIntegralClosure.isIntegral (𝓞 K) L x)
  have hl : left ∈ normalizedFactors ((minpoly (𝓞 K) x).map mk) := by simp [norms]
  have hr : right ∈ normalizedFactors ((minpoly (𝓞 K) x).map mk) := by simp [norms]
  have hl' := (eqv.symm ⟨left, hl⟩).property
  have hr' := (eqv.symm ⟨right, hr⟩).property
  change (eqv.symm ⟨left, hl⟩).val ∈ normalizedFactors M at hl'
  change (eqv.symm ⟨right, hr⟩).val ∈ normalizedFactors M at hr'
  have same := eqv.symm.injective (Subtype.ext ((onlyM _ hl').trans (onlyM _ hr').symm))
  exact diff (congrArg Subtype.val same)

end Relative
end QuadraticInertProbe

#print axioms QuadraticInertProbe.inert_negative
