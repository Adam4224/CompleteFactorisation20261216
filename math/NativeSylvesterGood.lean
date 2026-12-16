module

public import NativeSylvester

@[expose] public section

/-! Astra 6.2. At a prime outside the actual primitive-polynomial bad
integer, the scaled monic reduction is separable. -/
noncomputable section
namespace NativeSylvesterGood

open Polynomial NativeInitializedField
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem scaling_derivative {E : Type*} [CommRing E] (f : ℤ[X]) (A : ℤ) (z : E) :
    (A:E)*aeval ((A:E)*z) (derivative (f.scaleRoots A)) =
      (A:E)^f.natDegree * aeval z (derivative f) := by
  have polynomial : (f.scaleRoots A).comp (C A * X) = C (A^f.natDegree)*f := by
    have h := Polynomial.scaleRoots_eval₂_mul (p:=f) (C : ℤ →+* ℤ[X]) X A
    simpa only [Polynomial.comp, Polynomial.eval₂_C_X, ← map_pow] using h
  have h := congrArg (fun g : ℤ[X] => aeval z (derivative g)) polynomial
  simp only [derivative_comp, derivative_mul, derivative_pow, derivative_C, derivative_X, zero_mul, add_zero,
    mul_zero, mul_one, zero_add, map_mul, aeval_comp, aeval_C, aeval_X, map_pow] at h
  simpa only [mul_comm] using! h

theorem pull_common_root {E : Type*} [Field E] {f g : ℤ[X]} (A : ℤ) (z : E)
    (nonzero : (A:E) ≠ 0) (scaled : f.scaleRoots A = C A*g)
    (root : aeval z g = 0) (stationary : aeval z (derivative g) = 0) :
    aeval (z/(A:E)) f = 0 ∧ aeval (z/(A:E)) (derivative f) = 0 := by
  let s := z/(A:E)
  have convert : (A:E)*s=z := by dsimp only [s];field_simp
  have value := Polynomial.scaleRoots_eval₂_mul (p:=f) (Int.castRingHom E) s A
  change aeval ((A:E)*s) (f.scaleRoots A) = (A:E)^f.natDegree * aeval s f at value
  rw [scaled, map_mul, aeval_C, convert, root, mul_zero] at value
  have slope := scaling_derivative f A s
  rw [scaled, derivative_mul, derivative_C, zero_mul, zero_add, map_mul, aeval_C,
    convert, stationary, mul_zero, mul_zero] at slope
  exact ⟨(mul_eq_zero.mp value.symm).resolve_left (pow_ne_zero _ nonzero),
    (mul_eq_zero.mp slope.symm).resolve_left (pow_ne_zero _ nonzero)⟩

theorem lead_dvd {N n : ℕ} (P : Proposal N n) (content : ℤ) :
    P.A ∣ NativeSylvester.bad n P.f content := by
  refine ⟨content * NativeSylvester.discriminant n P.f,?_⟩
  unfold NativeSylvester.bad
  rw [P.leading]
  ring

theorem good_at {N n p : ℕ} [Fact p.Prime] (P : Proposal N n) (content : ℤ)
    (outside : ¬ (p:ℤ) ∣ NativeSylvester.bad n P.f content) :
    PublicIdealParity.goodPrime P.g P.A p := by
  let E := AlgebraicClosure (ZMod p)
  let g := P.g
  let G := g.map (Int.castRingHom (ZMod p))
  let J := (derivative g).map (Int.castRingHom (ZMod p))
  have leading : (P.A : ZMod p) ≠ 0 := fun zero =>
    outside (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero).trans (lead_dvd P content))
  refine ⟨leading,?_⟩
  change IsCoprime G J
  by_contra failed
  have nc : ¬ IsUnit (EuclideanDomain.gcd G J) := fun h => failed (EuclideanDomain.gcd_isUnit_iff.mp h)
  obtain ⟨s,common⟩ := IsAlgClosed.exists_aeval_eq_zero (k:=E) (EuclideanDomain.gcd G J)
    (fun deg => nc (isUnit_iff_degree_eq_zero.mpr deg))
  have first : aeval s g = 0 := by
    rw [← aeval_map_algebraMap (ZMod p)]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (EuclideanDomain.gcd_dvd_left G J) common
  have second : aeval s (derivative g) = 0 := by
    rw [← aeval_map_algebraMap (ZMod p)]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (EuclideanDomain.gcd_dvd_right G J) common
  have aE : (P.A:E) ≠ 0 := by
    have inc := ((algebraMap (ZMod p) E).injective.ne leading)
    simpa only [map_intCast,map_zero] using inc
  obtain ⟨atF,atF'⟩ := pull_common_root P.A s aE P.scaled first second
  have zero := NativeSylvester.root_resultant n P.f P.degree.le _ atF atF'
  have zeroP : ((NativeSylvester.matrix n P.f).det : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) E).injective
    simpa only [map_intCast,map_zero] using zero
  have zbad : (NativeSylvester.bad n P.f content : ZMod p) = 0 := by
    rw [NativeSylvester.bad_resultant n P.f P.degree,Int.cast_mul,zeroP,mul_zero]
  exact outside ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zbad)

theorem supported_bad_places {N n : ℕ} (P : Proposal N n) (content : ℤ) :
    PublicIdealParity.badPlaces P.K (minpoly ℤ P.beta) P.A
        (fun p => ¬ (p:ℤ) ∣ NativeSylvester.bad n P.f content) ⊆
      ProbeMinkowskiAllowance.support (K:=P.K) (NativeSylvester.bad n P.f content).natAbs := by
  intro v member
  by_contra outside
  let b := NativeSylvester.bad n P.f content
  let R := 𝓞 P.K ⧸ v.asIdeal
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field R := Ideal.Quotient.field _
  letI : Finite R := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let p := ringChar R
  letI : CharP R p := ringChar.charP R
  haveI : Fact p.Prime := ⟨CharP.char_is_prime R p⟩
  have badUnit : ¬ (p:ℤ)∣b := by
    intro hv
    have dvd : p∣b.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hv
    apply outside
    change (b.natAbs : 𝓞 P.K) ∈ v.asIdeal
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff R p b.natAbs).mpr dvd
  change ¬(PublicIdealParity.goodPrime (minpoly ℤ P.beta) P.A p ∧ ¬ (p:ℤ)∣b) at member
  rw [P.minpoly_beta] at member
  exact member ⟨good_at P content badUnit,badUnit⟩

end NativeSylvesterGood
