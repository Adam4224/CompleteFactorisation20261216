module

public import ProbeIdealCodes
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Astra 6.2. Construct the rational norm slots from the actual prime
ideals, using the fundamental ramification and inertia identity. -/

noncomputable section
namespace ProbePrimeSlots
open Finset UniqueFactorizationMonoid IsDedekindDomain
open scoped Classical BigOperators NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)
local notation "d" => Module.finrank ℚ K

def base (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

private theorem base_nonzero {p : ℕ} (hp : p.Prime) : base p ≠ ⊥ := by
  rw [base, ne_eq, Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.ne_zero

private theorem base_max {p : ℕ} (hp : p.Prime) : (base p).IsMaximal := by
  have pr : Prime (p : ℤ) := (Int.prime_iff_natAbs_prime).mpr (by simpa using hp)
  let v : HeightOneSpectrum ℤ :=
    ⟨base p, (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr pr, base_nonzero hp⟩
  exact v.isMaximal

def below (P : Ideal R) : ℕ := (Submodule.IsPrincipal.generator (P.comap (algebraMap ℤ R))).natAbs

private theorem below_eq (P : Ideal R) : base (below P) = P.comap (algebraMap ℤ R) := by
  rw [base, below, Int.span_natAbs, Ideal.span_singleton_generator]

theorem below_prime (P : Ideal R) (pr : Prime P) : (below P).Prime := by
  let Q := P.comap (algebraMap ℤ R)
  letI : P.IsPrime := Ideal.isPrime_of_prime pr
  have Qp : Q.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ R)
  have hQ : Q ≠ ⊥ := by
    intro h
    have absNZ : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr pr.ne_zero
    have mem : (Ideal.absNorm P : ℤ) ∈ Q := by
      change algebraMap ℤ R (Ideal.absNorm P : ℤ) ∈ P
      rw [map_natCast]
      exact Ideal.absNorm_mem P
    rw [h, Ideal.mem_bot] at mem
    exact absNZ (by exact_mod_cast mem)
  have hg : Submodule.IsPrincipal.generator Q ≠ 0 := by
    intro h
    apply hQ
    rw [← Ideal.span_singleton_generator Q, h, Ideal.span_singleton_eq_bot]
  apply Int.prime_iff_natAbs_prime.mp
  apply (Ideal.span_singleton_prime hg).mp
  simpa only [Ideal.span_singleton_generator] using Qp

def fiber (p : ℕ) : Finset (Ideal R) :=
  (factors (Ideal.map (algebraMap ℤ R) (base p))).toFinset

theorem mem_fiber (P : Ideal R) (pr : Prime P) : P ∈ fiber (below P) := by
  have bas : base (below P) ≠ ⊥ := base_nonzero (below_prime P pr)
  have mapnz : Ideal.map (algebraMap ℤ R) (base (below P)) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_of_injective (algebraMap ℤ R).injective_int]
    exact bas
  have le : Ideal.map (algebraMap ℤ R) (base (below P)) ≤ P := by
    rw [Ideal.map_le_iff_le_comap, below_eq]
  obtain ⟨J, hj, he⟩ := exists_mem_factors_of_dvd mapnz pr.irreducible (Ideal.dvd_iff_le.mpr le)
  exact Multiset.mem_toFinset.mpr ((associated_iff_eq.mp he).symm ▸ hj)

theorem count_fiber {p : ℕ} (hp : p.Prime) : (fiber (K := K) p).card ≤ d := by
  letI : (base p).IsMaximal := base_max hp
  exact Ideal.card_primesOverFinset_le_finrank (S := R) (K := ℚ) (L := K) (base_nonzero hp)

def inject_fiber {p : ℕ} (hp : p.Prime) : (fiber (K := K) p) ↪ Fin d :=
  (Finset.equivFin _).toEmbedding.trans (Fin.castLEEmb (count_fiber hp))

theorem norm_fiber {p : ℕ} (hp : p.Prime) (P : fiber (K := K) p) :
    Ideal.absNorm (P : Ideal R) = p ^ (P : Ideal R).inertiaDeg ℤ := by
  letI : (base p).IsMaximal := base_max hp
  have primeAbove := (IsDedekindDomain.mem_primesOverFinset_iff (base_nonzero hp) R).mp P.property
  letI : (P : Ideal R).IsPrime := primeAbove.1
  letI : (P : Ideal R).LiesOver (Ideal.span {(p : ℤ)}) := primeAbove.2
  exact (Ideal.pow_inertiaDeg p (P : Ideal R)).symm

def degree (P : Ideal R) : ℕ :=
  if Prime P then P.inertiaDeg ℤ else 0

theorem dpos : 0 < d := Module.finrank_pos

theorem inject_fiber_cast {p q : ℕ} (eq : p = q) (hp : p.Prime) (hq : q.Prime)
    (P : Ideal R) (hP : P ∈ fiber (K := K) p) (hQ : P ∈ fiber (K := K) q) :
    inject_fiber hp ⟨P, hP⟩ = inject_fiber hq ⟨P, hQ⟩ := by
  subst q
  rfl

def actualSlots : ProbeIdealCodes.PrimeSlots (K := K) d where
  p := below
  f := degree
  slot := fun P => if h : Prime P then inject_fiber (below_prime P h) ⟨P, mem_fiber P h⟩ else
    ⟨0,dpos⟩
  prime := below_prime
  degreePos P pr := by
    rw [degree, if_pos pr]
    letI : P.IsPrime := Ideal.isPrime_of_prime pr
    exact Ideal.inertiaDeg_pos P ℤ
  normPrime P pr := by
    rw [degree, if_pos pr]
    exact norm_fiber (below_prime P pr) ⟨P, mem_fiber P pr⟩
  distinct P Q pP pQ rational slotEq := by
    simp only [dif_pos pP, dif_pos pQ] at slotEq
    let p := below P
    let hp : p.Prime := below_prime P pP
    have hq : Q ∈ fiber (K := K) p := by simpa only [p, rational] using mem_fiber Q pQ
    have eq : inject_fiber hp ⟨P, mem_fiber P pP⟩ = inject_fiber hp ⟨Q, hq⟩ :=
      slotEq.trans (inject_fiber_cast rational.symm (below_prime Q pQ) hp Q _ hq)
    exact congrArg Subtype.val ((inject_fiber hp).injective eq)

theorem rational_dvd_of_mem (P : Ideal R) (N : ℕ) (h : (N : R) ∈ P) :
    (actualSlots (K := K)).p P ∣ N := by
  change below P ∣ N
  have hn : (N : ℤ) ∈ base (below P) := by
    rw [below_eq]
    change algebraMap ℤ R (N : ℤ) ∈ P
    rwa [map_natCast]
  change (N : ℤ) ∈ Ideal.span {(below P : ℤ)} at hn
  exact_mod_cast Ideal.mem_span_singleton.mp hn

end ProbePrimeSlots

#print axioms ProbePrimeSlots.actualSlots
#print axioms ProbePrimeSlots.rational_dvd_of_mem
