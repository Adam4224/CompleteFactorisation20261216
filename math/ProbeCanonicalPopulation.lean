module

public import ProbePrimeIdealPopulation
public import ProbeSamplerWeights
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Astra 6.2. The actual finite degree-one window and its exact
correspondence with the accepted prime and root-index proposals. -/

noncomputable section
namespace ProbeCanonicalPopulation
open Polynomial NumberField SignedCertificates IsDedekindDomain Finset ProbePrimeIdealPopulation
open scoped NumberField Classical

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)

def PrimeWindow (K : Type*) [Field K] [NumberField K] (x : ℕ) :=
  {P : HeightOneSpectrum (𝓞 K) // (Ideal.absNorm P.asIdeal).Prime ∧ Ideal.absNorm P.asIdeal ∈ Ioc (x/2) x}

private def byNorm (K : Type*) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  if hp : 0 < p then (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) p).toFinset else ∅

instance (x : ℕ) : Finite (PrimeWindow K x) := by
  let U := (Ioc (x/2) x).biUnion (byNorm K)
  have mem (P : PrimeWindow K x) : P.val.asIdeal ∈ U := by
    refine mem_biUnion.mpr ⟨Ideal.absNorm P.val.asIdeal, P.property.2, ?_⟩
    simp [byNorm, P.property.1.pos]
  refine Finite.of_injective (fun P : PrimeWindow K x => (⟨P.val.asIdeal, mem P⟩ : U)) ?_
  intro P Q eq
  exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val eq))

def residueEquiv (P : HeightOneSpectrum R) (hp : (Ideal.absNorm P.asIdeal).Prime) :
    (R ⧸ P.asIdeal) ≃+* ZMod (Ideal.absNorm P.asIdeal) := by
  let A := R ⧸ P.asIdeal
  let p := Ideal.absNorm P.asIdeal
  letI : Fact p.Prime := ⟨hp⟩
  letI : P.asIdeal.IsMaximal := P.isMaximal
  letI : Field A := Ideal.Quotient.field P.asIdeal
  letI : Finite A := Ideal.finiteQuotientOfFreeOfNeBot P.asIdeal P.ne_bot
  letI : Fintype A := Fintype.ofFinite A
  have pzero : (p : A) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.absNorm_mem P.asIdeal
  have hdvd : ringChar A ∣ p := (CharP.cast_eq_zero_iff A (ringChar A) p).mp pzero
  let a : ZMod p →+* A := ZMod.castHom hdvd A
  have hcard : Fintype.card A = p := by
    change Fintype.card (R ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have bij : Function.Bijective a :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨a.injective, by rw [ZMod.card, hcard]⟩
  exact (RingEquiv.ofBijective a bij).symm

def data {x : ℕ} (P : PrimeWindow K x) : DegreeOneIdeal K :=
  ⟨Ideal.absNorm P.val.asIdeal, P.property.1, P.val, residueEquiv P.val P.property.1⟩

theorem data_unique {x : ℕ} (P Q : PrimeWindow K x) (eq : (data P).P = (data Q).P) : P = Q :=
  Subtype.ext eq

def primeIdeals (K : Type*) [Field K] [NumberField K] (x : ℕ) : Finset (PrimeWindow K x) := by
  letI := Fintype.ofFinite (PrimeWindow K x)
  exact univ

theorem every_prime_ideal {x : ℕ} (P : PrimeWindow K x) : P ∈ primeIdeals K x := by
  letI := Fintype.ofFinite (PrimeWindow K x)
  exact Finset.mem_univ _

private theorem norm_ker {p : ℕ} [Fact p.Prime] (φ : R →+* ZMod p) : Ideal.absNorm (RingHom.ker φ) = p := by
  let e := φ.quotientKerEquivOfSurjective (ProbeDegreeOne.reduction_surjective φ)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

section Polynomial

variable {f : ℤ[X]} {x : ℕ}

private theorem recover_probe {b : R} {A : ℤ}
    (scaled : f.scaleRoots A = C A * minpoly ℤ b) (V : DegreeOneIdeal K) (ua : (A : ZMod V.p) ≠ 0)
    (q : Probe f) (eqp : V.p = q.p) (φ : R →+* ZMod q.p) (slope : φ b = (A : ZMod q.p) * q.r)
    (ker : V.P.asIdeal = RingHom.ker φ) : probe b A scaled V ua = q := by
  rcases V with ⟨p, hp, P, res⟩
  rcases q with ⟨q, hq, r, hr⟩
  change p = q at eqp
  subst q
  letI : Fact p.Prime := ⟨hp⟩
  let ψ := ProbePrimeIdealWitness.reduction P res
  have hψ : ψ = φ := ProbeDegreeOne.reduction_eq_of_ker_eq ψ φ
    ((ProbePrimeIdealWitness.reduction_ker P res).trans ker)
  have root_eq : ψ b / (A : ZMod p) = r := by rw [hψ, slope]; field_simp
  subst r
  rfl

theorem all_window_roots {b : R} {A : ℤ}
    (gen : Algebra.adjoin ℚ {algebraMap R K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : ∀ p ∈ Ioc (x/2) x, ∀ _ : p.Prime, (A : ZMod p) ≠ 0)
    (simple : ∀ q : Probe f, q.p ∈ Ioc (x/2) x → aeval q.r (derivative f) ≠ 0)
    (q : Probe f) (hq : q.p ∈ Ioc (x/2) x) :
    ∃ P : PrimeWindow K x, probe b A scaled (data P) (unitA _ P.property.2 P.property.1) = q := by
  letI : Fact q.p.Prime := ⟨q.prime⟩
  obtain ⟨φ, slope, _⟩ := ProbeDegreeOne.reduce_at_public_root b f A q.r gen scaled
    (unitA _ hq q.prime) q.root (simple q hq)
  let v := ProbeDegreeOne.primeOfReduction φ
  have normv : Ideal.absNorm v.asIdeal = q.p := norm_ker φ
  let P : PrimeWindow K x := ⟨v, by rw [normv]; exact ⟨q.prime,hq⟩⟩
  exact ⟨P, recover_probe scaled (data P) (unitA _ P.property.2 P.property.1) q normv φ slope rfl⟩

def embedding {b : R} {A : ℤ}
    (gen : Algebra.adjoin ℚ {algebraMap R K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : ∀ p ∈ Ioc (x/2) x, ∀ _ : p.Prime, (A : ZMod p) ≠ 0)
    (simple : ∀ q : Probe f, q.p ∈ Ioc (x/2) x → aeval q.r (derivative f) ≠ 0) :
    PrimeWindow K x ↪ Probe f where
  toFun P := probe b A scaled (data P) (unitA _ P.property.2 P.property.1)
  inj' := by
    intro P Q eq
    apply data_unique
    exact ideal_eq_of_probe_eq b A gen scaled (data P) (data Q)
      (unitA _ P.property.2 P.property.1) (unitA _ Q.property.2 Q.property.1)
      (simple _ P.property.2) eq

theorem exact_population {b : R} {A : ℤ}
    (gen : Algebra.adjoin ℚ {algebraMap R K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : ∀ p ∈ Ioc (x/2) x, ∀ _ : p.Prime, (A : ZMod p) ≠ 0)
    (simple : ∀ q : Probe f, q.p ∈ Ioc (x/2) x → aeval q.r (derivative f) ≠ 0)
    (roots : ℕ → List (Probe f)) (complete : ∀ q : Probe f, q.p ∈ Ioc (x/2) x → q ∈ roots q.p)
    (q : Probe f) : q ∈ (primeIdeals K x).map (embedding gen scaled unitA simple) ↔
      q.p ∈ Ioc (x/2) x ∧ q ∈ roots q.p := by
  constructor
  · intro h
    obtain ⟨P, _, rfl⟩ := Finset.mem_map.mp h
    exact ⟨P.property.2, complete _ P.property.2⟩
  · rintro ⟨hq, _⟩
    obtain ⟨P, eq⟩ := all_window_roots gen scaled unitA simple q hq
    exact Finset.mem_map.mpr ⟨P, every_prime_ideal P, eq⟩

theorem exact_sampler {b : R} {A : ℤ} {d : ℕ}
    (gen : Algebra.adjoin ℚ {algebraMap R K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (unitA : ∀ p ∈ Ioc (x/2) x, ∀ _ : p.Prime, (A : ZMod p) ≠ 0)
    (simple : ∀ q : Probe f, q.p ∈ Ioc (x/2) x → aeval q.r (derivative f) ≠ 0)
    (roots : ℕ → List (Probe f)) (complete : ∀ q : Probe f, q.p ∈ Ioc (x/2) x → q ∈ roots q.p)
    (bound : ∀ p, (roots p).length ≤ d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q, q ∈ roots p → q.p = p) :
    ((ProbeSamplerWeights.acceptedTrials x d roots).card : ℚ) / (ProbePopulation.trials x d).card =
      ((primeIdeals K x).card : ℚ) / ((x-x/2)*d : ℕ) ∧
    ∀ P : PrimeWindow K x,
      let q := embedding gen scaled unitA simple P
      (((ProbePopulation.trials x d).filter (fun z => ProbePopulation.proposal roots z = some q)).card : ℚ) /
        (ProbeSamplerWeights.acceptedTrials x d roots).card = 1/((primeIdeals K x).card : ℚ) := by
  let e := embedding gen scaled unitA simple
  obtain ⟨h, uniform⟩ := ProbeSamplerWeights.acceptance_and_conditional ((primeIdeals K x).map e)
    roots (exact_population gen scaled unitA simple roots complete) bound unique labels
  refine ⟨by simpa only [Finset.card_map] using h, ?_⟩
  intro P
  simpa only [Finset.card_map] using uniform (e P) (Finset.mem_map.mpr ⟨P, every_prime_ideal P, rfl⟩)

end Polynomial
end ProbeCanonicalPopulation

#print axioms ProbeCanonicalPopulation.exact_population
#print axioms ProbeCanonicalPopulation.exact_sampler
