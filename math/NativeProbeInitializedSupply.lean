module

public import NativeProbeParameters
public import NativeProbeKummer

@[expose] public section

/-! Astra 6.2. The actual kept field and its actual Kummer extension at the
printed precision. Lagarias--Odlyzko's signed endpoint estimates and Stark's
exceptional-zero gap remain explicit analytic hypotheses. -/
noncomputable section
namespace NativeProbeInitializedSupply

open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open NumberField Polynomial Finset ProbePrintedWindow ProbeExactLOTransfer
open scoped NumberField Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 17000
set_option synthInstance.maxHeartbeats 180000

variable {N n : ℕ} (P : Proposal N n)

theorem base_discr_le : (NumberField.discr P.K).natAbs ≤ G P :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr (Gne P)) (Int.natAbs_dvd_natAbs.mpr
    (ProbeGlobalDiscriminant.field_discr_dvd_order_discr P.beta))

theorem base_log_pos : 0 < Real.log ((NumberField.discr P.K).natAbs : ℝ) := by
  apply Real.log_pos
  have t := NumberField.abs_discr_gt_two (K:=P.K)
    (by rw [NativePrintedProbeBook.degreeK]; omega)
  have tn : 2 < (NumberField.discr P.K).natAbs := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact t
  exact_mod_cast (show 1 < (NumberField.discr P.K).natAbs by omega)

theorem base_log_lt (w : ℕ) :
    Real.log ((NumberField.discr P.K).natAbs : ℝ) < NativeProbeParameters.precision P w := by

  have gp : 0 < G P := Int.natAbs_pos.mpr (Gne P)
  have dp : 0 < (NumberField.discr P.K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
  have logG := termlog_below_threshold gp
    (precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)).2.2.2.2.2.2.1
  exact (Real.log_le_log (by exact_mod_cast dp) (by exact_mod_cast base_discr_le P)).trans_lt logG

theorem base_cutoff (w : ℕ) :
    4*(n+2 : ℕ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)^2 ≤
      Real.log (ProbeEffectiveWindow.window (NativeProbeParameters.precision P w)/2) := by
  let T := NativeProbeParameters.precision P w
  have h := precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)
  have hp : 0 < (NumberField.discr P.K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    (endpoint_cutoff (T:=T) (n:=n+2) h.1
      (h.2.2.1.trans (Nat.le_mul_of_pos_left T (by decide : 0 < 2))) hp (base_discr_le P) h.2.2.2.2.2.2.1)

theorem extension_discr_le (u : P.Kˣ) [Fact (Irreducible (quadratic u))]
    (non : (QuotientGroup.mk u : SquareClass P.K) ≠ 1)
    (support : (QuotientGroup.mk u : SquareClass P.K) ∈ Supported P) :
    (NumberField.discr (Extension u)).natAbs ≤ Delta P := by
  let L := Extension u
  letI : IsScalarTower (𝓞 P.K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsIntegralClosure (𝓞 L) (𝓞 P.K) L := by
    refine ⟨NumberField.RingOfIntegers.coe_injective, ?_⟩
    intro x
    constructor
    · intro hx
      letI : IsScalarTower ℤ (𝓞 P.K) L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
      letI : Algebra.IsIntegral ℤ (𝓞 P.K) := ⟨NumberField.RingOfIntegers.isIntegral⟩
      exact ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (NumberField.RingOfIntegers.isIntegral_coe y).tower_top
  have injective : Function.Injective (algebraMap (𝓞 P.K) (𝓞 L)) := by
    intro a b h
    apply NumberField.RingOfIntegers.coe_injective
    apply (algebraMap P.K L).injective
    exact congrArg (algebraMap (𝓞 L) L) h
  letI : NoZeroSMulDivisors (𝓞 P.K) (𝓞 L) := by
    constructor
    intro scalar value zero
    rw [Algebra.smul_def, mul_eq_zero] at zero
    exact zero.imp_left (fun h => injective (h.trans (map_zero _).symm))
  have small := ProbePolynomialDiscriminant.supported_quadratic_discriminant_bound (L:=L)
    P.beta P.input.generator P.g P.minpoly_beta (Dpos P).ne' (NativeProbeKummer.degree u)
    u (root u) (root_sq u) (generator u) non support
  rw [← ProbePolynomialDiscriminant.order_discr_eq_signed_derivative_norm
    P.beta P.input.generator P.g P.minpoly_beta, NativePrintedProbeBook.degreeK] at small
  refine small.trans ?_
  unfold Delta G
  rw [mul_pow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (4 : ℕ) ≤ 8) (n+2)))

theorem extension_cutoff (w : ℕ) (u : P.Kˣ) [Fact (Irreducible (quadratic u))]
    (non : (QuotientGroup.mk u : SquareClass P.K) ≠ 1)
    (support : (QuotientGroup.mk u : SquareClass P.K) ∈ Supported P) :
    4*(Module.finrank ℚ (Extension u) : ℝ)*
      Real.log ((NumberField.discr (Extension u)).natAbs : ℝ)^2 ≤
      Real.log (ProbeEffectiveWindow.window (NativeProbeParameters.precision P w)/2) := by
  let T := NativeProbeParameters.precision P w
  have h := precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)
  have dp : 0 < (NumberField.discr (Extension u)).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
  have dpow : Module.finrank ℚ (Extension u) = 2*(n+2) := by
    rw [← Module.finrank_mul_finrank ℚ P.K (Extension u),
      NativePrintedProbeBook.degreeK, NativeProbeKummer.degree u, Nat.mul_comm]
  exact endpoint_cutoff (T:=T) h.1 (dpow.symm ▸ Nat.mul_le_mul_left 2 h.2.2.1) dp
    (extension_discr_le P u non support) h.2.2.2.2.1

theorem stark_to_printed (w : ℕ) (β : Option ProbeExceptionalMass.Zero)
    (Stark : ∀ b : ProbeExceptionalMass.Zero, β = some b →
      1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) ≤ 1-(b : ℝ)) :
    ∀ b : ProbeExceptionalMass.Zero, β = some b →
      1/(4*((n+2).factorial : ℝ)*(NativeProbeParameters.precision P w : ℝ)) ≤ 1-(b : ℝ) := by
  intro b h
  have lo := base_log_pos P
  have hi := base_log_lt P w
  apply le_trans _ (Stark b h)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_left hi.le (by positivity)

abbrev roots := ProbeRootEnumeration.roots P.f

def accepted (w : ℕ) :=
  ProbeSamplerWeights.acceptedTrials (xNat (NativeProbeParameters.precision P w)) (n+2) (roots P)

theorem single_class (w : ℕ) (u : P.Kˣ) [Fact (Irreducible (quadratic u))]
    (non : (QuotientGroup.mk u : SquareClass P.K) ≠ 1)
    (keepClass : (QuotientGroup.mk u : SquareClass P.K) ∈ Kept P)
    {c : ℝ} (hc : 0 < c) (wide : ProbeEffectiveWindow.threshold c 2 ≤ NativeProbeParameters.precision P w)
    (β : Option ProbeExceptionalMass.Zero) (zero : RelativeZero)
    (Stark : ∀ b : ProbeExceptionalMass.Zero, β = some b →
      1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) ≤ 1-(b : ℝ))
    (LO : EndpointErrors (K:=P.K) (L:=Extension u) c (NativeProbeParameters.precision P w) β zero) :
    let T := NativeProbeParameters.precision P w
    let x := xNat T
    let ok := accepted P w
    let S := (ok.image (ProbePopulation.proposal (roots P))).filter
      (fun z : Option (SignedCertificates.Probe P.f) => z.isSome)
    (∃ q : SignedCertificates.Probe P.f,
      some q ∈ S ∧ ProbeClassTest.Hits P.beta P.A q (QuotientGroup.mk u) ∧
        ((ProbePopulation.trials x (n+2)).filter
          (fun z => ProbePopulation.proposal (roots P) z = some q)).card = 1) ∧
    3 * (ok.filter (fun z => ∀ q : SignedCertificates.Probe P.f,
      ProbePopulation.proposal (roots P) z = some q →
        ¬ ProbeClassTest.Hits P.beta P.A q (QuotientGroup.mk u))).card ≤ 2 * ok.card ∧
    15/(32*((n+2 : ℕ) : ℝ)*((n+2).factorial : ℝ)*(T : ℝ)^8) ≤
      (ok.card : ℝ)/(ProbePopulation.trials x (n+2)).card := by
  let T := NativeProbeParameters.precision P w
  have dg := NativePrintedProbeBook.degreeK P
  obtain ⟨complete,bound,unique,labels⟩ := NativeProbeParameters.roots P w
  have h := ProbePrintedSupply.printed_sampler P.beta P.A P.input.generator
    (by rw [P.minpoly_beta]; exact P.scaled)
    N.size (H P) (Delta P) (D P) (V P w) T
    (by rw [dg]; rfl)
    P.leading_ne_zero (Abound P w) (Dpos P) u (root u) (root_sq u) (generator u) non
    (supports P keepClass) (roots P) complete
    (by rw [dg]; exact bound) unique labels hc wide β zero
    (by rw [dg]; exact stark_to_printed P w β Stark)
    LO
  -- Reindex the independently uniform root index by the proved degree.
  rw [dg] at h
  exact h

end NativeProbeInitializedSupply
