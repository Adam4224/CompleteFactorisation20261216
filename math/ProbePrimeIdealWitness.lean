module

public import ProbeFixedKummerSupply

@[expose] public section

/-! Astra 6.2. A degree-one prime ideal of the base field with
inert extension supplies the actual separating probe tuple. -/

noncomputable section
namespace ProbePrimeIdealWitness
open Polynomial SignedCertificates PublicFieldSquares IsDedekindDomain Finset
open scoped NumberField Classical

variable {K : Type*} [Field K] [NumberField K]

def reduction {p : ℕ} (P : HeightOneSpectrum (𝓞 K)) (e : ((𝓞 K) ⧸ P.asIdeal) ≃+* ZMod p) :
    𝓞 K →+* ZMod p :=
  e.toRingHom.comp (Ideal.Quotient.mk P.asIdeal)

theorem reduction_ker {p : ℕ} (P : HeightOneSpectrum (𝓞 K))
    (e : ((𝓞 K) ⧸ P.asIdeal) ≃+* ZMod p) : RingHom.ker (reduction P e) = P.asIdeal := by
  ext a
  change e (Ideal.Quotient.mk P.asIdeal a) = 0 ↔ a ∈ P.asIdeal
  rw [← e.map_zero, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem root_of_degree_one_prime {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (b : 𝓞 K) (A : ℤ) (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : (A : ZMod p) ≠ 0) (P : HeightOneSpectrum (𝓞 K))
    (e : ((𝓞 K) ⧸ P.asIdeal) ≃+* ZMod p) :
    ∃! r : ZMod p, aeval r f = 0 ∧ reduction P e b = (A : ZMod p) * r := by
  let φ := reduction P e
  let r := φ b / (A : ZMod p)
  have slope : φ b = (A : ZMod p) * r := by
    dsimp [r]
    field_simp
  exact ⟨r, ⟨ProbeDegreeOne.from_reduction b f A scaled unitA φ, slope⟩,
    fun _ h => mul_left_cancel₀ unitA (h.2.symm.trans slope)⟩

theorem accepted_hit_of_inert_prime {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {f : ℤ[X]} {p x d : ℕ} (hp : p.Prime)
    (b : 𝓞 K) (A : ℤ) (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : (A : ZMod p) ≠ 0) (P : HeightOneSpectrum (𝓞 K))
    (e : ((𝓞 K) ⧸ P.asIdeal) ≃+* ZMod p) (odd : p ≠ 2)
    (inert : (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) P.asIdeal).IsPrime)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K)) (gen : Algebra.adjoin K {τ} = ⊤)
    (nontrivial : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (S : Set (HeightOneSpectrum (𝓞 K))) (good : P ∉ S)
    (supported : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2)
    (band : p ∈ Ioc (x / 2) x) (roots : ℕ → List (Probe f))
    (complete : ∀ r (hr : aeval r f = 0), (⟨p, hp, r, hr⟩ : Probe f) ∈ roots p)
    (bounded : ∀ q, (roots q).length ≤ d) (unique : ∀ q, (roots q).Nodup)
    (primeLabel : ∀ q z, z ∈ roots q → z.p = q) :
    ∃ Q : Probe f, Q.p = p ∧ ProbeClassTest.Hits b A Q (QuotientGroup.mk u) ∧
      ((ProbePopulation.trials x d).filter (fun z => ProbePopulation.proposal roots z = some Q)).card = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, ⟨hr, slope⟩, _⟩ := root_of_degree_one_prime b A scaled unitA P e
  let Q : Probe f := ⟨p, hp, r, hr⟩
  let φ := reduction P e
  have k : RingHom.ker φ = P.asIdeal := reduction_ker P e
  have v : ProbeDegreeOne.primeOfReduction φ = P := HeightOneSpectrum.ext k
  have hit := QuadraticProbeExtension.hits_of_inert b A Q φ slope u τ τsq gen S supported nontrivial odd
    (by rwa [v]) (by rwa [k])
  exact ⟨Q, rfl, hit, ProbePopulation.eligible_mass roots bounded unique primeLabel Q band (complete r hr)⟩

end ProbePrimeIdealWitness

#print axioms ProbePrimeIdealWitness.accepted_hit_of_inert_prime
