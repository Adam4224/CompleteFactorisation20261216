module

public import ProbeQuadraticFibres
import all ProbeQuadraticFibres
import all QuadraticProbeExtension

@[expose] public section

/-! Astra 6.2. Inertia degrees and absolute norms in an unramified
quadratic prime-ideal fibre. -/

set_option linter.hashCommand false
set_option maxHeartbeats 2500000

noncomputable section
namespace ProbeTowerFibres
open Ideal NumberField Finset Polynomial UniqueFactorizationMonoid IsDedekindDomain
open ProbeQuadraticFibres
open scoped NumberField Classical BigOperators
open private relativeSum weightedPositive scaledFactors from ProbeQuadraticFibres
open private injective_integer_map from QuadraticProbeExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
local notation "R" => (𝓞 K)
local notation "B" => (𝓞 L)

theorem map_ne_bot (P : HeightOneSpectrum R) :
    P.asIdeal.map (algebraMap R B) ≠ ⊥ := by
  intro h
  exact P.ne_bot ((Ideal.map_eq_bot_iff_of_injective injective_integer_map).mp h)

theorem mem_above_iff (P : HeightOneSpectrum R) (Q : Ideal B) :
    Q ∈ above (L:=L) P.asIdeal ↔ Q.IsPrime ∧ P.asIdeal.map (algebraMap R B) ≤ Q := by
  rw [above, Multiset.mem_toFinset, factors_eq_normalizedFactors]
  exact Ideal.mem_normalizedFactors_iff (map_ne_bot P)

section Quadratic
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

private theorem classify_factors (P : HeightOneSpectrum R) (degree : Module.finrank K L = 2)
    (shape :
      (∃ Q : Ideal B, factors (P.asIdeal.map (algebraMap R B)) = {Q}) ∨
      (∃ Q S : Ideal B, Q ≠ S ∧ factors (P.asIdeal.map (algebraMap R B)) = {Q} + {S})) :
    ((P.asIdeal.map (algebraMap R B)).IsPrime ∧
      ∀ Q ∈ above (L:=L) P.asIdeal, Ideal.absNorm Q = Ideal.absNorm P.asIdeal ^ 2) ∨
    (¬ (P.asIdeal.map (algebraMap R B)).IsPrime ∧ ∃ Q S : Ideal B, Q ≠ S ∧
      above (L:=L) P.asIdeal = {Q, S} ∧
      Ideal.absNorm Q = Ideal.absNorm P.asIdeal ∧ Ideal.absNorm S = Ideal.absNorm P.asIdeal) := by
  let M := P.asIdeal.map (algebraMap R B)
  let e (Q : Ideal B) := Ideal.ramificationIdx' P.asIdeal Q
  let f (Q : Ideal B) := inertia (L:=L) P Q
  have nz : M ≠ ⊥ := map_ne_bot P
  have sum : ∑ Q ∈ above (L:=L) P.asIdeal, e Q * f Q = 2 :=
    (relativeSum (L:=L) P).trans degree
  have count (Q : above (L:=L) P.asIdeal) : e Q = (factors M).count (Q : Ideal B) :=
    Ideal.IsDedekindDomain.ramificationIdx'_eq_factors_count nz (Ideal.Factors.isPrime P.asIdeal Q)
      (Ideal.Factors.ne_bot P.asIdeal Q)
  rcases shape with ⟨Q, hQ⟩ | ⟨Q, S, hne, hQS⟩
  · change factors M = {Q} at hQ
    have single : above (L:=L) P.asIdeal = {Q} := by
      change (factors M).toFinset = {Q}
      rw [hQ]
      simp
    have memQ : Q ∈ above (L:=L) P.asIdeal := by simp [single]
    have primeQ := Ideal.Factors.isPrime P.asIdeal ⟨Q, memQ⟩
    have prod : M = Q := by
      have hf : (factors M).prod = M := by
        rw [factors_eq_normalizedFactors, prod_normalizedFactors_eq_self nz]
      simpa only [hQ, Multiset.prod_singleton] using hf.symm
    have eQ : e Q = 1 := by simpa only [hQ, Multiset.count_singleton_self] using count ⟨Q, memQ⟩
    have fQ : f Q = 2 := by simpa only [single, Finset.sum_singleton, eQ, one_mul] using sum
    left
    constructor
    · change M.IsPrime
      rw [prod]
      exact primeQ
    · intro J hJ
      have hJQ : J = Q := by simpa only [single, Finset.mem_singleton] using hJ
      subst J
      exact (normOfAbove P ⟨Q, memQ⟩).trans (congrArg (fun n => Ideal.absNorm P.asIdeal ^ n) fQ)
  · change factors M = {Q} + {S} at hQS
    have pair : above (L:=L) P.asIdeal = {Q, S} := by
      ext J
      change J ∈ (factors M).toFinset ↔ _
      rw [Multiset.mem_toFinset, hQS]
      simp
    have memQ : Q ∈ above (L:=L) P.asIdeal := by simp [pair]
    have memS : S ∈ above (L:=L) P.asIdeal := by simp [pair]
    have eQ : e Q = 1 := by
      have h := count ⟨Q, memQ⟩
      change e Q = (factors M).count Q at h
      rw [hQS, Multiset.count_add, Multiset.count_singleton_self, Multiset.count_singleton, if_neg hne, add_zero] at h
      exact h
    have eS : e S = 1 := by
      have h := count ⟨S, memS⟩
      change e S = (factors M).count S at h
      rw [hQS, Multiset.count_add, Multiset.count_singleton_self, Multiset.count_singleton,
        if_neg (Ne.symm hne), zero_add] at h
      exact h
    have fQpos : 0 < f Q := (weightedPositive P ⟨Q, memQ⟩).2
    have fSpos : 0 < f S := (weightedPositive P ⟨S, memS⟩).2
    have hsum : f Q + f S = 2 := by
      simpa [pair, Finset.sum_insert, hne, eQ, eS] using sum
    have norm (J : above (L:=L) P.asIdeal) (hj : f J = 1) :
        Ideal.absNorm (J : Ideal B) = Ideal.absNorm P.asIdeal := by
      have h := normOfAbove P J
      change Ideal.absNorm (J : Ideal B) = Ideal.absNorm P.asIdeal ^ f J at h
      simpa only [hj, pow_one] using h
    refine Or.inr ⟨?_, Q, S, hne, pair, norm ⟨Q, memQ⟩ (by change f Q = 1; omega),
      norm ⟨S, memS⟩ (by change f S = 1; omega)⟩
    intro primeM
    have hf : factors M = {M} := by
      rw [factors_eq_normalizedFactors, normalizedFactors_irreducible (Ideal.prime_of_isPrime nz primeM).irreducible]
      simp
    have hs : above (L:=L) P.asIdeal = {M} := by
      change (factors M).toFinset = _
      rw [hf]
      simp
    have eqQ : Q = M := by simpa only [hs, Finset.mem_singleton] using memQ
    have eqS : S = M := by simpa only [hs, Finset.mem_singleton] using memS
    exact hne (eqQ.trans eqS.symm)

theorem split_of_scaled_prime (P : HeightOneSpectrum R)
    (degree : Module.finrank K L = 2)
    {p : ℕ} [Fact p.Prime] (φ : R →+* ZMod p) (ker : RingHom.ker φ = P.asIdeal)
    (z : B) (a : R) (gen : Algebra.adjoin K {algebraMap B L z} = ⊤)
    (pol : minpoly R z = X^2 - C a) (sq : z^2 = algebraMap R B a) (odd : p ≠ 2) (unit : φ a ≠ 0) :
    ((P.asIdeal.map (algebraMap R B)).IsPrime ∧
      ∀ Q ∈ above (L:=L) P.asIdeal, Ideal.absNorm Q = Ideal.absNorm P.asIdeal ^ 2) ∨
    (¬ (P.asIdeal.map (algebraMap R B)).IsPrime ∧ ∃ Q S : Ideal B, Q ≠ S ∧
      above (L:=L) P.asIdeal = {Q, S} ∧
      Ideal.absNorm Q = Ideal.absNorm P.asIdeal ∧ Ideal.absNorm S = Ideal.absNorm P.asIdeal) := by
  apply classify_factors P degree
  simpa only [ker] using scaledFactors φ z a gen pol sq odd unit

end Quadratic
end ProbeTowerFibres

#print axioms ProbeTowerFibres.split_of_scaled_prime
