module

public import ProbePrimeIdealWitness

@[expose] public section

/-! Astra 6.2. Push the actual degree-one and inert prime populations
into the probe sampler while preserving every logarithmic weight. -/

noncomputable section
namespace ProbePrimeIdealPopulation
open Polynomial SignedCertificates PublicFieldSquares IsDedekindDomain Finset
open scoped NumberField Classical BigOperators

variable {K : Type*} [Field K] [NumberField K]

structure DegreeOneIdeal (K : Type*) [Field K] [NumberField K] where
  p : ℕ
  prime : p.Prime
  P : HeightOneSpectrum (𝓞 K)
  residue : ((𝓞 K) ⧸ P.asIdeal) ≃+* ZMod p

def probe {f : ℤ[X]} (b : 𝓞 K) (A : ℤ) (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (P : DegreeOneIdeal K) (unitA : (A : ZMod P.p) ≠ 0) : Probe f := by
  letI : Fact P.p.Prime := ⟨P.prime⟩
  let φ := ProbePrimeIdealWitness.reduction P.P P.residue
  exact ⟨P.p, P.prime, φ b / (A : ZMod P.p), ProbeDegreeOne.from_reduction b f A scaled unitA φ⟩

private theorem slope {f : ℤ[X]} (b : 𝓞 K) (A : ℤ) (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (P : DegreeOneIdeal K) (unitA : (A : ZMod P.p) ≠ 0) :
    let Q := probe b A scaled P unitA
    (ProbePrimeIdealWitness.reduction P.P P.residue b : ZMod Q.p) = (A : ZMod Q.p) * Q.r := by
  letI : Fact P.p.Prime := ⟨P.prime⟩
  change _ = (A : ZMod P.p) * (_ / (A : ZMod P.p))
  field_simp

theorem ideal_eq_of_probe_eq {f : ℤ[X]} (b : 𝓞 K) (A : ℤ)
    (gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b) (P Q : DegreeOneIdeal K)
    (uP : (A : ZMod P.p) ≠ 0) (uQ : (A : ZMod Q.p) ≠ 0)
    (simple : aeval (probe b A scaled P uP).r (derivative f) ≠ 0)
    (eq : probe b A scaled P uP = probe b A scaled Q uQ) : P.P = Q.P := by
  have hp := congrArg Probe.p eq
  cases P with
  | mk p pPr P eP =>
    cases Q with
    | mk q qPr Q eQ =>
      change p = q at hp
      subst q
      letI : Fact p.Prime := ⟨pPr⟩
      let PP : DegreeOneIdeal K := ⟨p,pPr,P,eP⟩
      let QQ : DegreeOneIdeal K := ⟨p,qPr,Q,eQ⟩
      let R := probe b A scaled PP uP
      letI : Fact R.p.Prime := ⟨R.prime⟩
      have roots : R.r = (probe b A scaled QQ uQ).r := by
        have h := congrArg (fun q : Probe f => q.r.val) eq
        exact ZMod.val_injective p h
      have ex := ProbeDegreeOne.reduce_at_public_root b f A R.r gen scaled uP R.root simple
      obtain ⟨φ, _, uniq⟩ := ex
      have hP := uniq (ProbePrimeIdealWitness.reduction P eP) (slope b A scaled PP uP)
      have hQ := uniq (ProbePrimeIdealWitness.reduction Q eQ) (by
        rw [roots]
        exact slope b A scaled QQ uQ)
      apply HeightOneSpectrum.ext
      calc
        P.asIdeal = RingHom.ker (ProbePrimeIdealWitness.reduction P eP) :=
          (ProbePrimeIdealWitness.reduction_ker P eP).symm
        _ = RingHom.ker (ProbePrimeIdealWitness.reduction Q eQ) :=
          congrArg (fun g : 𝓞 K →+* ZMod R.p => RingHom.ker g) (hP.trans hQ.symm)
        _ = Q.asIdeal := ProbePrimeIdealWitness.reduction_ker Q eQ

variable {L ι : Type*} [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem accepted_hit_of_prime_ideal_counts {f : ℤ[X]} {x d : ℕ}
    (b : 𝓞 K) (A : ℤ) (bgen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K b} = ⊤)
    (scaled : f.scaleRoots A = C A * minpoly ℤ b)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (τgen : Algebra.adjoin K {τ} = ⊤) (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (support : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2)
    (ideals : ι → DegreeOneIdeal K) (population inert : Finset ι) (sub : inert ⊆ population)
    (uniqueIdeal : ∀ i j, (ideals i).p = (ideals j).p → (ideals i).P = (ideals j).P → i = j)
    (unitA : ∀ i, (A : ZMod (ideals i).p) ≠ 0)
    (simple : ∀ i, aeval (probe b A scaled (ideals i) (unitA i)).r (derivative f) ≠ 0)
    (genuine : ∀ i ∈ inert, (ideals i).p ≠ 2 ∧ (ideals i).P ∉ S ∧
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (ideals i).P.asIdeal).IsPrime)
    (roots : ℕ → List (Probe f)) (bounded : ∀ q, (roots q).length ≤ d)
    (unique : ∀ q, (roots q).Nodup) (primeLabel : ∀ q z, z ∈ roots q → z.p = q)
    (eligible : ∀ i ∈ population, (ideals i).p ∈ Ioc (x / 2) x ∧
      probe b A scaled (ideals i) (unitA i) ∈ roots (ideals i).p)
    (frob : QuadraticProbeMass.Correction) {I J M l h E : ℝ}
    (main : M = (x : ℝ)/2-J) (Jpos : 0 ≤ J) (Ipos : 0 ≤ I)
    (common : frob = .trivial → I = J)
    (base_err : |(∑ i ∈ population, Real.log (ideals i).p)-M| ≤ E)
    (inert_err : |(∑ i ∈ inert, Real.log (ideals i).p)-QuadraticProbeMass.inertMain frob x I| ≤ E)
    (mpos : 0 < M) (small : E ≤ M/16) (lp : 0 < l)
    (weighted : ∀ i ∈ population, l ≤ Real.log (ideals i).p ∧ Real.log (ideals i).p ≤ h)
    (span : h ≤ 9*l/8) :
    (∃ i ∈ population, let q := probe b A scaled (ideals i) (unitA i)
      ProbeClassTest.Hits b A q (QuotientGroup.mk u) ∧
      ((ProbePopulation.trials x d).filter (fun z => ProbePopulation.proposal roots z = some q)).card = 1) ∧
    3 * (population.filter (fun i => ¬ ProbeClassTest.Hits b A (probe b A scaled (ideals i) (unitA i))
      (QuotientGroup.mk u))).card ≤ 2 * population.card := by
  let e : ι ↪ Probe f := ⟨fun i => probe b A scaled (ideals i) (unitA i), fun {i j} eq =>
    uniqueIdeal i j (congrArg Probe.p eq)
      (ideal_eq_of_probe_eq b A bgen scaled (ideals i) (ideals j) (unitA i) (unitA j) (simple i) eq)⟩
  have sub' : inert.map e ⊆ population.map e := Finset.map_subset_map.mpr sub
  have good : ∀ q ∈ inert.map e, q.p ≠ 2 ∧ ∃ φ : 𝓞 K →+* ZMod q.p,
      φ b = (A : ZMod q.p) * q.r ∧
      (letI : Fact q.p.Prime := ⟨q.prime⟩; ProbeDegreeOne.primeOfReduction φ ∉ S) ∧
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (RingHom.ker φ)).IsPrime := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨odd, outside, hp⟩ := genuine i hi
    let P := ideals i
    letI : Fact P.p.Prime := ⟨P.prime⟩
    let φ := ProbePrimeIdealWitness.reduction P.P P.residue
    have ker : RingHom.ker φ = P.P.asIdeal := ProbePrimeIdealWitness.reduction_ker P.P P.residue
    refine ⟨odd, φ, slope b A scaled P (unitA i), ?_, ?_⟩
    · have v : (letI : Fact (e i).p.Prime := ⟨(e i).prime⟩; ProbeDegreeOne.primeOfReduction φ) = P.P :=
        HeightOneSpectrum.ext ker
      exact fun h => outside (v ▸ h)
    · exact (congrArg (fun J : Ideal (𝓞 K) => (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) J).IsPrime) ker).mpr hp
  have listed : ∀ q ∈ population.map e, q.p ∈ Ioc (x / 2) x ∧ q ∈ roots q.p := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
    exact eligible i hi
  let w : Probe f → ℝ := fun q => Real.log q.p
  have base_err' : |(∑ q ∈ population.map e, w q)-M| ≤ E := by
    rw [Finset.sum_map]
    exact base_err
  have inert_err' : |(∑ q ∈ inert.map e, w q)-QuadraticProbeMass.inertMain frob x I| ≤ E := by
    rw [Finset.sum_map]
    exact inert_err
  have weighted' : ∀ q ∈ population.map e, l ≤ w q ∧ w q ≤ h := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
    exact weighted i hi
  obtain ⟨⟨q,hq, hit, count⟩, enough⟩ := ProbeFixedKummerSupply.accepted_hit_of_signed_counts b A u τ τsq
    τgen nontriv S support (population.map e) (inert.map e) sub' good roots bounded unique primeLabel
    listed w frob main Jpos Ipos common base_err' inert_err' mpos small lp weighted' span
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
  refine ⟨⟨i, hi, hit, count⟩, ?_⟩
  rwa [Finset.filter_map, Finset.card_map, Finset.card_map] at enough

end ProbePrimeIdealPopulation

#print axioms ProbePrimeIdealPopulation.accepted_hit_of_prime_ideal_counts
