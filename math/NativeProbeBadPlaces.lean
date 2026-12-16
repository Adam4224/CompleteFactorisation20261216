module

public import NativeInitializedField
public import ProbePrintedArithmetic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Astra 6.2. A residue polynomial of the actual monic presentation is
squarefree at every prime outside its order discriminant. -/
noncomputable section
namespace NativeProbeBadPlaces

open Polynomial NumberField NativeInitializedField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

private theorem derivative_norm_zero {K E : Type*} [Field K] [NumberField K] [Field E]
    (b : 𝓞 K) (s : E) (g : ℤ[X]) (root : aeval s (minpoly ℤ b) = 0) (zero : aeval s g = 0) :
    (Algebra.norm ℤ (aeval b g) : E) = 0 := by
  let a := aeval b g
  let basis := NumberField.RingOfIntegers.basis K
  let M := Algebra.leftMulMatrix basis a
  have charRoot : aeval a M.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly M
  have vanishes : aeval b (M.charpoly.comp g) = 0 := by rwa [Polynomial.aeval_comp]
  have hdiv := minpoly.isIntegrallyClosed_dvd b.isIntegral vanishes
  have reduce := aeval_eq_zero_of_dvd_aeval_eq_zero hdiv root
  rw [Polynomial.aeval_comp, zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at reduce
  change ((M.charpoly.coeff 0 : ℤ) : E) = 0 at reduce
  rw [Algebra.norm_eq_matrix_det basis, Matrix.det_eq_sign_charpoly_coeff, Int.cast_mul]
  change _ * ((M.charpoly.coeff 0 : ℤ) : E) = 0
  rw [reduce, mul_zero]

theorem coprime_of_order_discr {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (b : 𝓞 K) (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (disc : (ProbeGlobalDiscriminant.orderDiscriminant b : ZMod p) ≠ 0) :
    IsCoprime ((minpoly ℤ b).map (Int.castRingHom (ZMod p)))
      ((derivative (minpoly ℤ b)).map (Int.castRingHom (ZMod p))) := by
  let E := AlgebraicClosure (ZMod p)
  let g := minpoly ℤ b
  let G := g.map (Int.castRingHom (ZMod p))
  let J := (derivative g).map (Int.castRingHom (ZMod p))
  by_contra failed
  have notUnit : ¬ IsUnit (EuclideanDomain.gcd G J) :=
    fun h => failed (EuclideanDomain.gcd_isUnit_iff.mp h)
  have nonConstant : (EuclideanDomain.gcd G J).degree ≠ 0 :=
    fun h => notUnit (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨s,atGcd⟩ := IsAlgClosed.exists_aeval_eq_zero (k:=E) (EuclideanDomain.gcd G J) nonConstant
  have atG : aeval s G = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (EuclideanDomain.gcd_dvd_left G J) atGcd
  have atJ : aeval s J = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (EuclideanDomain.gcd_dvd_right G J) atGcd
  have atG' : aeval s g = 0 := by
    rw [← aeval_map_algebraMap (ZMod p)]
    exact atG
  have atJ' : aeval s (derivative g) = 0 := by
    rw [← aeval_map_algebraMap (ZMod p)]
    exact atJ
  have norm := derivative_norm_zero b s (derivative g) atG' atJ'
  apply disc
  apply (algebraMap (ZMod p) E).injective
  rw [map_zero,map_intCast,ProbePolynomialDiscriminant.order_discr_eq_signed_derivative_norm b gen g rfl,
    Int.cast_mul,norm,mul_zero]

theorem good_of_discr {N n p : ℕ} [Fact p.Prime] (P : Proposal N n)
    (lead : (P.A : ZMod p) ≠ 0) (disc : (ProbeGlobalDiscriminant.orderDiscriminant P.beta : ZMod p) ≠ 0) :
    PublicIdealParity.goodPrime P.g P.A p := by
  rw [← P.minpoly_beta]
  exact ⟨lead, coprime_of_order_discr P.beta P.input.generator disc⟩

theorem cover_of_scaled_disc {N n : ℕ} (P : Proposal N n) (content discF : ℤ)
    (scaling : ProbeGlobalDiscriminant.orderDiscriminant P.beta = P.A^((n+1)*n)*discF) :
    ProbeGlobalDiscriminant.orderDiscriminant P.beta ∣ (content*P.A*discF)^((n+1)*n+1) := by
  rw [scaling]
  refine ⟨content^((n+1)*n+1)*P.A*discF^((n+1)*n), ?_⟩
  simp only [mul_pow]
  set e := (n+1)*n
  rw [pow_succ P.A e, pow_succ discF e]
  ring

theorem kept_bad_support {N n : ℕ} (P : Proposal N n) (bad : ℤ)
    (hasA : P.A ∣ bad) (cover : ∃ m : ℕ, ProbeGlobalDiscriminant.orderDiscriminant P.beta ∣ bad^m) :
    PublicIdealParity.badPlaces P.K (minpoly ℤ P.beta) P.A (fun p => ¬ (p:ℤ) ∣ bad) ⊆
      ProbeMinkowskiAllowance.support (K:=P.K) bad.natAbs := by
  intro v member
  by_contra outside
  let R := 𝓞 P.K ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field R := Ideal.Quotient.field _
  letI : Finite R := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let p := ringChar R
  letI : CharP R p := ringChar.charP R
  haveI : Fact p.Prime := ⟨CharP.char_is_prime R p⟩
  have badUnit : ¬ (p:ℤ)∣bad := by
    intro hv
    have dvd : p∣bad.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hv
    apply outside
    change (bad.natAbs : 𝓞 P.K) ∈ v.asIdeal
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff R p bad.natAbs).mpr dvd
  have lead : (P.A : ZMod p) ≠ 0 := fun h =>
    badUnit (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h).trans hasA)
  have badNonzero : (bad : ZMod p) ≠ 0 := fun h =>
    badUnit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have discNonzero : (ProbeGlobalDiscriminant.orderDiscriminant P.beta : ZMod p) ≠ 0 := by
    intro h
    obtain ⟨m,divides⟩ := cover
    have hv := ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h).trans divides
    have powZero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    rw [Int.cast_pow] at powZero
    exact badNonzero (eq_zero_of_pow_eq_zero powZero)
  change ¬(PublicIdealParity.goodPrime (minpoly ℤ P.beta) P.A p ∧ ¬ (p:ℤ)∣bad) at member
  rw [P.minpoly_beta] at member
  exact member ⟨good_of_discr P lead discNonzero,badUnit⟩

end NativeProbeBadPlaces
