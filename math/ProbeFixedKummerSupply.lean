module

public import ProbePopulation
public import QuadraticProbeExtension

@[expose] public section

/-! Astra 6.2. The signed count and the algebraic inertness test
give an actually sampled hit for one fixed nontrivial Kummer class. -/

noncomputable section
namespace ProbeFixedKummerSupply
open Polynomial NumberField SignedCertificates PublicFieldSquares IsDedekindDomain Finset
open scoped NumberField Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem accepted_hit_of_signed_counts {f : ℤ[X]} {x d : ℕ}
    (b : 𝓞 K) (A : ℤ) (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (gen : Algebra.adjoin K {τ} = ⊤) (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (support : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2)
    (population inert : Finset (Probe f)) (sub : inert ⊆ population)
    (reductions : ∀ q ∈ inert, q.p ≠ 2 ∧ ∃ φ : 𝓞 K →+* ZMod q.p,
      φ b = (A : ZMod q.p) * q.r ∧
      (letI : Fact q.p.Prime := ⟨q.prime⟩; ProbeDegreeOne.primeOfReduction φ ∉ S) ∧
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (RingHom.ker φ)).IsPrime)
    (roots : ℕ → List (Probe f)) (bounded : ∀ q, (roots q).length ≤ d)
    (unique : ∀ q, (roots q).Nodup) (primeLabel : ∀ q z, z ∈ roots q → z.p = q)
    (eligible : ∀ q ∈ population, q.p ∈ Ioc (x / 2) x ∧ q ∈ roots q.p)
    (w : Probe f → ℝ) (frob : QuadraticProbeMass.Correction) {I J M l h E : ℝ}
    (main : M = (x : ℝ)/2-J) (Jpos : 0 ≤ J) (Ipos : 0 ≤ I)
    (common : frob = .trivial → I = J)
    (base_err : |(∑ q ∈ population, w q)-M| ≤ E)
    (inert_err : |(∑ q ∈ inert, w q)-QuadraticProbeMass.inertMain frob x I| ≤ E)
    (mpos : 0 < M) (small : E ≤ M/16) (lp : 0 < l)
    (weighted : ∀ q ∈ population, l ≤ w q ∧ w q ≤ h) (span : h ≤ 9*l/8) :
    (∃ q ∈ population, ProbeClassTest.Hits b A q (QuotientGroup.mk u) ∧
      ((ProbePopulation.trials x d).filter (fun z => ProbePopulation.proposal roots z = some q)).card = 1) ∧
    3 * (population.filter (fun q => ¬ ProbeClassTest.Hits b A q (QuotientGroup.mk u))).card ≤
      2 * population.card := by
  obtain ⟨upper, lower⟩ := QuadraticProbeMass.signed frob main Jpos Ipos common base_err inert_err
  have actual (q : Probe f) (hq : q ∈ inert) : ProbeClassTest.Hits b A q (QuotientGroup.mk u) := by
    obtain ⟨odd, φ, root, good, hp⟩ := reductions q hq
    exact QuadraticProbeExtension.hits_of_inert b A q φ root u τ τsq gen S support nontriv odd good hp
  refine ⟨?_, ProbePopulation.hit_density_of_log_mass b A _ population inert w sub actual
    lp weighted span small upper lower⟩
  have nonempty : inert.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at lower
    linarith
  obtain ⟨q, hq⟩ := nonempty
  obtain ⟨band, listed⟩ := eligible q (sub hq)
  exact ⟨q, sub hq, actual q hq,
    ProbePopulation.eligible_mass roots bounded unique primeLabel q band listed⟩

end ProbeFixedKummerSupply

#print axioms ProbeFixedKummerSupply.accepted_hit_of_signed_counts
