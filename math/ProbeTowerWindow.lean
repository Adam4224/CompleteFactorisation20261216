module

public import ProbeTowerFibres
import all QuadraticProbeExtension

@[expose] public section

/-! Astra 6.2. Contraction preserves the norm in the actual degree-one
window and the local quadratic alternatives give its exact fibres. -/

set_option linter.hashCommand false
set_option maxHeartbeats 2500000

noncomputable section
namespace ProbeTowerWindow
open Ideal NumberField Finset Polynomial IsDedekindDomain PublicFieldSquares
open ProbeQuadraticFibres ProbeTowerFibres ProbeCanonicalPopulation ProbeExactLOTransfer
open scoped NumberField Classical BigOperators
open private tower relative_closure from QuadraticProbeExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
local notation "R" => (𝓞 K)
local notation "B" => (𝓞 L)

theorem comap_ne_bot (Q : HeightOneSpectrum B) :
    Q.asIdeal.comap (algebraMap R B) ≠ ⊥ := by
  let : IsScalarTower R B L := tower
  let : IsIntegralClosure B R L := relative_closure
  let : Q.asIdeal.IsPrime := Q.isPrime
  exact Ideal.IsIntegral.under_ne_bot R Q.ne_bot

def restrictSpectrum (Q : HeightOneSpectrum B) : HeightOneSpectrum R := by
  letI : Q.asIdeal.IsPrime := Q.isPrime
  exact ⟨Q.asIdeal.comap (algebraMap R B), Ideal.comap_isPrime _ _, comap_ne_bot Q⟩

theorem mem_above_restrict (Q : HeightOneSpectrum B) :
    Q.asIdeal ∈ above (L:=L) (restrictSpectrum (K:=K) Q).asIdeal := by
  exact (mem_above_iff _ _).2 ⟨Q.isPrime, Ideal.map_comap_le⟩

theorem comap_of_mem_above (P : HeightOneSpectrum R) {Q : Ideal B}
    (h : Q ∈ above (L:=L) P.asIdeal) : Q.comap (algebraMap R B) = P.asIdeal := by
  obtain ⟨prime, le⟩ := (mem_above_iff P Q).1 h
  exact (P.isMaximal.eq_of_le (Ideal.comap_ne_top _ prime.ne_top)
    (Ideal.le_comap_of_map_le le)).symm

section Window
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] {x : ℕ}

theorem base_norm_eq (Q : PrimeWindow L x) :
    Ideal.absNorm (restrictSpectrum (K:=K) Q.val).asIdeal = Ideal.absNorm Q.val.asIdeal := by
  exact (Q.property.1.pow_eq_iff.mp
    (normOfAbove (restrictSpectrum (K:=K) Q.val) ⟨Q.val.asIdeal, mem_above_restrict Q.val⟩).symm).1

def restrictWindow (Q : PrimeWindow L x) : PrimeWindow K x := by
  refine ⟨restrictSpectrum Q.val, ?_⟩
  change (Ideal.absNorm (restrictSpectrum (K:=K) Q.val).asIdeal).Prime ∧
    Ideal.absNorm (restrictSpectrum (K:=K) Q.val).asIdeal ∈ Ioc (x/2) x
  rw [base_norm_eq Q]
  exact Q.property

theorem restrictWindow_norm (Q : PrimeWindow L x) :
    Ideal.absNorm (restrictWindow (K:=K) Q).val.asIdeal = Ideal.absNorm Q.val.asIdeal :=
  base_norm_eq Q

def windowFibre (P : PrimeWindow K x) : Finset (PrimeWindow L x) :=
  (primeIdeals L x).filter (fun Q => restrictWindow (K:=K) Q = P)

theorem mem_windowFibre (P : PrimeWindow K x) (Q : PrimeWindow L x) :
    Q ∈ windowFibre (L:=L) P ↔ Q.val.asIdeal ∈ above (L:=L) P.val.asIdeal := by
  rw [windowFibre, Finset.mem_filter]
  refine ⟨fun h => ?_, fun h => ⟨every_prime_ideal Q, ?_⟩⟩
  · rw [← h.2]
    exact mem_above_restrict Q.val
  · apply Subtype.ext
    exact HeightOneSpectrum.ext (comap_of_mem_above P.val h)

private def liftWindow (P : PrimeWindow K x) (J : above (L:=L) P.val.asIdeal)
    (n : Ideal.absNorm (J : Ideal B) = Ideal.absNorm P.val.asIdeal) : PrimeWindow L x := by
  refine ⟨⟨J, Ideal.Factors.isPrime P.val.asIdeal J, Ideal.Factors.ne_bot P.val.asIdeal J⟩, ?_⟩
  change (Ideal.absNorm (J : Ideal B)).Prime ∧ Ideal.absNorm (J : Ideal B) ∈ Ioc (x/2) x
  rw [n]
  exact P.property

theorem window_fibre_of_scaled (P : PrimeWindow K x)
    (degree : Module.finrank K L = 2)
    {p : ℕ} [Fact p.Prime] (φ : R →+* ZMod p) (ker : RingHom.ker φ = P.val.asIdeal)
    (z : B) (a : R) (gen : Algebra.adjoin K {algebraMap B L z} = ⊤)
    (pol : minpoly R z = X^2 - C a) (sq : z^2 = algebraMap R B a) (odd : p ≠ 2) (unit : φ a ≠ 0) :
    (P ∈ inertPrimes K L x ∧ windowFibre (L:=L) P = ∅) ∨
    (P ∉ inertPrimes K L x ∧ ∃ Q S : PrimeWindow L x, Q ≠ S ∧
      windowFibre (L:=L) P = {Q, S} ∧
      Ideal.absNorm Q.val.asIdeal = Ideal.absNorm P.val.asIdeal ∧
      Ideal.absNorm S.val.asIdeal = Ideal.absNorm P.val.asIdeal) := by
  have memInert : P ∈ inertPrimes K L x ↔ (P.val.asIdeal.map (algebraMap R B)).IsPrime := by
    rw [inertPrimes, Finset.mem_filter]
    exact and_iff_right (every_prime_ideal P)
  rcases split_of_scaled_prime P.val degree φ ker z a gen pol sq odd unit with
    ⟨primeM, hnorm⟩ | ⟨nonprimeM, J, I, jne, pair, nJ, nI⟩
  · refine Or.inl ⟨memInert.mpr primeM, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro Q hQ
    have norm := hnorm Q.val.asIdeal ((mem_windowFibre P Q).1 hQ)
    have hp : (Ideal.absNorm P.val.asIdeal ^ 2).Prime := by rw [← norm]; exact Q.property.1
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hp
  · have memJ : J ∈ above (L:=L) P.val.asIdeal := by simp [pair]
    have memI : I ∈ above (L:=L) P.val.asIdeal := by simp [pair]
    let Q := liftWindow P ⟨J, memJ⟩ nJ
    let S := liftWindow P ⟨I, memI⟩ nI
    have hne : Q ≠ S := fun h => jne (congrArg (fun W : PrimeWindow L x => W.val.asIdeal) h)
    refine Or.inr ⟨fun h => nonprimeM (memInert.mp h), Q, S, hne, ?_, nJ, nI⟩
    ext W
    rw [mem_windowFibre, pair, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext (HeightOneSpectrum.ext h))
      · exact Or.inr (Subtype.ext (HeightOneSpectrum.ext h))
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem window_fibre_of_supported (P : PrimeWindow K x)
    (degree : Module.finrank K L = 2)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (gen : Algebra.adjoin K {τ} = ⊤)
    (S : Set (HeightOneSpectrum R))
    (support : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup R _ _ K _ _ _ S 2)
    (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (odd : (data P).p ≠ 2) (outside : P.val ∉ S) :
    (P ∈ inertPrimes K L x ∧ windowFibre (L:=L) P = ∅) ∨
    (P ∉ inertPrimes K L x ∧ ∃ Q V : PrimeWindow L x, Q ≠ V ∧
      windowFibre (L:=L) P = {Q, V} ∧
      Ideal.absNorm Q.val.asIdeal = Ideal.absNorm P.val.asIdeal ∧
      Ideal.absNorm V.val.asIdeal = Ideal.absNorm P.val.asIdeal) := by
  let v := data P
  letI : Fact v.p.Prime := ⟨v.prime⟩
  let φ := ProbePrimeIdealWitness.reduction v.P v.residue
  have ker : RingHom.ker φ = P.val.asIdeal := ProbePrimeIdealWitness.reduction_ker v.P v.residue
  have same : ProbeDegreeOne.primeOfReduction φ = P.val := HeightOneSpectrum.ext ker
  obtain ⟨a, y, rep, cls, unit⟩ :=
    ProbeLocalRepresentative.integral_rep_of_supported (ProbeDegreeOne.primeOfReduction φ)
      S (QuotientGroup.mk u) support (by rw [same]; exact outside)
  change φ a ≠ 0 at unit
  obtain ⟨z, sq, genz, pol⟩ := QuadraticProbeExtension.integral_generator τsq gen rep cls nontriv
  exact window_fibre_of_scaled P degree φ ker z a genz pol sq odd unit

end Window
end ProbeTowerWindow

#print axioms ProbeTowerWindow.window_fibre_of_supported
