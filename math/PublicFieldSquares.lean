module

public import FieldReconstruction
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Public reconstruction from prime-ideal parity and simultaneous probes. -/

open NumberField Polynomial IsDedekindDomain
open scoped NumberField
namespace PublicFieldSquares

variable {K : Type*} [Field K] [NumberField K]

abbrev SquareClass (F : Type*) [Field F] := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

/-- Probe separation on the actual Selmer group. The atoms are allowed to
have odd valuations: only the selected signed product has to be supported. -/
theorem squareOfSeparation {ι : Type*} (S : Set (HeightOneSpectrum (𝓞 K)))
    (gamma : Kˣ) (probe : ι → SquareClass K → Bool)
    (support : ∀ v ∉ S, (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZeroMod 2
        (QuotientGroup.mk gamma) = 1)
    (usable : ∀ c ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2, c≠1 → ∃ i, probe i c=false)
    (clean : ∀ i, probe i (QuotientGroup.mk gamma)=true) :
    ∃ w : K, w^2=(gamma:K) := by
  have h : (QuotientGroup.mk gamma : SquareClass K)=1 := by
    by_contra hn
    obtain ⟨i,hi⟩ := usable _ support hn
    rw [clean] at hi
    contradiction
  obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff gamma).mp h
  refine ⟨u,?_⟩
  exact congrArg Units.val (show u^2=gamma from hu)

/-- A selected product represented by integer polynomials U/V. The support
and vanishing probe columns are stated on its true number-field value. -/
theorem selectedCertificate {ι : Type*} (S : Set (HeightOneSpectrum (𝓞 K)))
    (b : 𝓞 K) (U V : ℤ[X]) (N : ℕ) (m : ZMod N)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (nu : algebraMap (𝓞 K) K (aeval b U) ≠ 0) (nv : algebraMap (𝓞 K) K (aeval b V) ≠ 0)
    (probe : ι → SquareClass K → Bool)
    (usable : ∀ c ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2, c≠1 → ∃ i, probe i c=false)
    (root : aeval m (minpoly ℤ b) = 0) (unitD : IsUnit (aeval m (derivative (minpoly ℤ b))))
    (unitV : IsUnit (aeval m V)) :
    let gamma := Units.mk0 (algebraMap (𝓞 K) K (aeval b U) / algebraMap (𝓞 K) K (aeval b V))
      (div_ne_zero nu nv)
    (∀ v ∉ S, (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZeroMod 2
        (QuotientGroup.mk gamma) = 1) →
    (∀ i, probe i (QuotientGroup.mk gamma)=true) →
    ∃ p : ℤ[X], minpoly ℤ b ∣ p^2-(derivative (minpoly ℤ b))^2*U*V ∧
      (aeval m p*(aeval m (derivative (minpoly ℤ b)))⁻¹*(aeval m V)⁻¹)^2 =
        aeval m U*(aeval m V)⁻¹ := by
  intro gamma support clean
  obtain ⟨w,hw⟩ := squareOfSeparation S gamma probe support usable clean
  change w^2=_/_ at hw
  exact FieldReconstruction.certificate b U V N m gen ⟨w,((eq_div_iff nv).mp hw).symm⟩
    root unitD unitV

#print axioms selectedCertificate
#print axioms squareOfSeparation
end PublicFieldSquares
