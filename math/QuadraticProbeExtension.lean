module

public import QuadraticInertProbe

@[expose] public section

/-! Astra 6.2. The same quadratic extension detects a supported square
class after choosing an integral unit representative at a degree-one prime. -/

noncomputable section
namespace QuadraticProbeExtension
open Polynomial IsDedekindDomain PublicFieldSquares
open scoped NumberField Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

private theorem tower : IsScalarTower (𝓞 K) (𝓞 L) L :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

private theorem injective_integer_map :
    Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
  intro a b h
  apply NumberField.RingOfIntegers.coe_injective
  apply (algebraMap K L).injective
  exact congrArg (algebraMap (𝓞 L) L) h

private theorem relative_closure : IsIntegralClosure (𝓞 L) (𝓞 K) L := by
  refine ⟨NumberField.RingOfIntegers.coe_injective, ?_⟩
  intro x
  constructor
  · intro hx
    letI : IsScalarTower ℤ (𝓞 K) L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    letI : Algebra.IsIntegral ℤ (𝓞 K) := ⟨NumberField.RingOfIntegers.isIntegral⟩
    exact ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact (NumberField.RingOfIntegers.isIntegral_coe y).tower_top

theorem integral_generator [FiniteDimensional K L]
    {u y : Kˣ} {a : 𝓞 K} {τ : L} (τsq : τ^2 = algebraMap K L (u : K))
    (gen : Algebra.adjoin K {τ} = ⊤)
    (rep : (y : K) = algebraMap (𝓞 K) K a)
    (same : (QuotientGroup.mk y : SquareClass K) = QuotientGroup.mk u)
    (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1) :
    ∃ x : 𝓞 L, x^2 = algebraMap (𝓞 K) (𝓞 L) a ∧
      Algebra.adjoin K {algebraMap (𝓞 L) L x} = ⊤ ∧ minpoly (𝓞 K) x = X^2 - C a := by
  letI : IsScalarTower (𝓞 K) (𝓞 L) L := tower
  letI : IsIntegralClosure (𝓞 L) (𝓞 K) L := relative_closure
  have q : (QuotientGroup.mk (y / u) : SquareClass K) = 1 := by
    change (QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range) (y / u) = 1
    rw [_root_.map_div]
    change (QuotientGroup.mk y : SquareClass K) / QuotientGroup.mk u = 1
    rw [same, div_self']
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff (y / u)).mp q
  have wmul : w^2 * u = y := by
    change w ^ 2 = y / u at hw
    rw [hw, div_mul_cancel]
  let aK := algebraMap (𝓞 K) K a
  let z := algebraMap K L (w : K) * τ
  have zsq : z^2 = algebraMap K L aK := by
    rw [mul_pow, τsq, ← map_pow, ← map_mul]
    change algebraMap K L ((w : K)^2 * (u : K)) = _
    exact congrArg (algebraMap K L) ((congrArg Units.val wmul).trans rep)
  have zI : IsIntegral ℤ z := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [zsq]
    exact (NumberField.RingOfIntegers.isIntegral_coe a).algebraMap)
  let x : 𝓞 L := ⟨z, zI⟩
  have xsq : x^2 = algebraMap (𝓞 K) (𝓞 L) a := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow]
    exact zsq
  have xgen : Algebra.adjoin K {z} = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Algebra.adjoin_le
    intro t ht
    have ht' : t = τ := ht
    subst t
    have wx : algebraMap K L (↑w : K) ≠ 0 := (_root_.map_ne_zero _).mpr w.ne_zero
    have hz : z ∈ Algebra.adjoin K {z} := Algebra.subset_adjoin (Set.mem_singleton z)
    have h_inv := (Algebra.adjoin K {z}).algebraMap_mem ((w : K)⁻¹)
    have eq : algebraMap K L ((w : K)⁻¹) * z = τ := by
      rw [map_inv₀]
      change (algebraMap K L (w : K))⁻¹ * (algebraMap K L (w : K) * τ) = τ
      rw [← mul_assoc, inv_mul_cancel₀ wx, one_mul]
    exact eq ▸ (Algebra.adjoin K {z}).mul_mem h_inv hz
  have nonsquare (t : K) : t^2 ≠ aK := by
    intro eq
    have tn : t ≠ 0 := by
      intro h
      apply y.ne_zero
      rw [rep]
      change aK = 0
      rw [← eq, h]
      norm_num
    let tu := Units.mk0 t tn
    have yy : tu^2 = y := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact eq.trans rep.symm
    have one : (QuotientGroup.mk y : SquareClass K) = 1 :=
      (QuotientGroup.eq_one_iff y).mpr ⟨tu, yy⟩
    exact nontriv (same.symm.trans one)
  have minK : minpoly K z = X^2 - C aK := by
    symm
    apply minpoly.eq_of_irreducible_of_monic
    · exact X_pow_sub_C_irreducible_of_prime Nat.prime_two nonsquare
    · simp [zsq]
    · exact monic_X_pow_sub_C aK (by decide : 2 ≠ 0)
  have minR : minpoly (𝓞 K) x = X^2 - C a := by
    apply map_injective (algebraMap (𝓞 K) K) NumberField.RingOfIntegers.coe_injective
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions K L (IsIntegralClosure.isIntegral (𝓞 K) L x)]
    change minpoly K z = _
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] using minK
  exact ⟨x, xsq, xgen, minR⟩

theorem hits_of_inert {f : ℤ[X]} (b : 𝓞 K) (A : ℤ) (P : SignedCertificates.Probe f)
    (φ : 𝓞 K →+* ZMod P.p) (root : φ b = (A : ZMod P.p) * P.r)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (gen : Algebra.adjoin K {τ} = ⊤)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (support : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2)
    (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1) (odd : P.p ≠ 2)
    (good : letI : Fact P.p.Prime := ⟨P.prime⟩; ProbeDegreeOne.primeOfReduction φ ∉ S)
    (inert : (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (RingHom.ker φ)).IsPrime) :
    ProbeClassTest.Hits b A P (QuotientGroup.mk u) := by
  letI : Fact P.p.Prime := ⟨P.prime⟩
  letI : IsScalarTower (𝓞 K) (𝓞 L) L := tower
  letI : IsIntegralClosure (𝓞 L) (𝓞 K) L := relative_closure
  letI : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := by
    constructor
    intro scalar value zero
    rw [Algebra.smul_def, mul_eq_zero] at zero
    exact zero.imp_left (fun h => injective_integer_map (h.trans (map_zero _).symm))
  apply ProbeDegreeOne.hits_of_inert_representative b A P φ root S _ support good
  intro a y rep same unitA
  obtain ⟨x, xsq, xgen, xpoly⟩ := integral_generator τsq gen rep same nontriv
  exact QuadraticInertProbe.inert_negative φ x a xgen xpoly xsq odd unitA inert

end QuadraticProbeExtension

#print axioms QuadraticProbeExtension.integral_generator
#print axioms QuadraticProbeExtension.hits_of_inert
