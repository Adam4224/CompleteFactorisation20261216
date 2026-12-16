module

public import ProbePrimePowerTrimming

@[expose] public section

/-! Astra 6.2. The prime-power prefix in the effective prime-ideal
theorem and the degree-one dyadic population used by the sampler. -/

noncomputable section
namespace ProbeActualPrimeSums
open Finset IsDedekindDomain NumberField Real ProbeCanonicalPopulation
open scoped NumberField Classical BigOperators

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)
local notation "V" => HeightOneSpectrum R
local notation "d" => Module.finrank ℚ K

def idealNorm (v : V) : ℕ := Ideal.absNorm v.asIdeal

private theorem norm_two (v : V) : 2 ≤ idealNorm v := by
  have zero : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have one : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
  unfold idealNorm
  omega

def boundedNorm (K : Type*) [Field K] [NumberField K] (x : ℕ) :=
  {v : HeightOneSpectrum (𝓞 K) // idealNorm v ≤ x}

local instance (x : ℕ) : Finite (boundedNorm K x) := by
  let N := fun n : ℕ => if h : 0 < n then (Ideal.finite_setOf_absNorm_eq (S := R) n).toFinset else ∅
  let B := (Icc 1 x).biUnion N
  have mem (v : boundedNorm K x) : v.val.asIdeal ∈ B := by
    have pr : 0 < Ideal.absNorm v.val.asIdeal := (by decide : 0 < 2).trans_le (norm_two v.val)
    apply mem_biUnion.mpr
    refine ⟨idealNorm v.val, mem_Icc.mpr ⟨pr, v.property⟩, ?_⟩
    simp [N, pr, idealNorm]
  refine Finite.of_injective (fun P : boundedNorm K x => (⟨P.val.asIdeal, mem P⟩ : B)) ?_
  intro a b eq
  exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val eq))

def primesThrough (K : Type*) [Field K] [NumberField K] (x : ℕ) : Finset (HeightOneSpectrum (𝓞 K)) := by
  letI := Fintype.ofFinite (boundedNorm K x)
  exact (univ : Finset (boundedNorm K x)).map ⟨Subtype.val, Subtype.val_injective⟩

private theorem mem_primesThrough {x : ℕ} {v : V} : v ∈ primesThrough K x ↔ idealNorm v ≤ x := by
  constructor
  · intro h
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp h
    exact p.property
  · intro h
    letI : Fintype {w : V // idealNorm w ≤ x} := Fintype.ofFinite (boundedNorm K x)
    change v ∈ (univ : Finset {w : V // idealNorm w ≤ x}).map ⟨Subtype.val, Subtype.val_injective⟩
    exact Finset.mem_map.mpr ⟨⟨v,h⟩, Finset.mem_univ _, rfl⟩

def powerTerms (x lower : ℕ) (g : V → ℕ → Prop) : Finset (V × ℕ) :=
  ((primesThrough K x).product (Icc 1 x)).filter
    (fun q => lower < idealNorm q.1^q.2 ∧ idealNorm q.1^q.2 ≤ x ∧ g q.1 q.2)

theorem mem_powerTerms {x lower : ℕ} {g : V → ℕ → Prop} {q : V × ℕ} :
    q ∈ powerTerms x lower g ↔ 0 < q.2 ∧ lower < idealNorm q.1^q.2 ∧ idealNorm q.1^q.2 ≤ x ∧ g q.1 q.2 := by
  have pair : q ∈ (primesThrough K x).product (Icc 1 x) ↔
      q.1 ∈ primesThrough K x ∧ q.2 ∈ Icc 1 x := Finset.mem_product
  simp only [powerTerms, mem_filter, pair, mem_primesThrough, mem_Icc]
  constructor
  · rintro ⟨⟨_, powPos, _⟩, rest⟩
    exact ⟨powPos, rest⟩
  · rintro ⟨powPos, lowerLt, upper, hg⟩
    have ge := norm_two q.1
    have normLe : idealNorm q.1 ≤ x :=
      ((pow_one (idealNorm q.1)).symm.trans_le (Nat.pow_le_pow_right (by omega) powPos)).trans upper
    have exponentLe : q.2 ≤ x :=
      (show q.2 < 2^q.2 from Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left ge _).trans upper)
    exact ⟨⟨normLe, powPos, exponentLe⟩, ⟨lowerLt, upper, hg⟩⟩

def vonMangoldtPrefix (g : V → ℕ → Prop) (x : ℕ) : ℝ :=
  ∑ q ∈ powerTerms x 0 g, log (idealNorm q.1)

def degreeOne (x : ℕ) (g : V → ℕ → Prop) : ℝ :=
  ∑ P ∈ (primeIdeals K x).filter (fun P => g P.val 1), log (idealNorm P.val)

theorem prefix_sub_eq_interval (g : V → ℕ → Prop) {x y : ℕ} (h : y ≤ x) :
    vonMangoldtPrefix g x - vonMangoldtPrefix g y = ∑ q ∈ powerTerms x y g, log (idealNorm q.1) := by
  let f : V × ℕ → ℝ := fun q => log (idealNorm q.1)
  let A := powerTerms x 0 g
  let B := powerTerms y 0 g
  let C := powerTerms x y g
  have form : A.filter (fun q => idealNorm q.1^q.2 ≤ y) = B := by
    ext q
    simp only [mem_filter, A, B, mem_powerTerms]
    exact ⟨fun ⟨⟨hp,h0,_,hg⟩,hy⟩ => ⟨hp,h0,hy,hg⟩,
      fun ⟨hp,h0,hy,hg⟩ => ⟨⟨hp,h0,hy.trans h,hg⟩,hy⟩⟩
  have form' : A.filter (fun q => ¬idealNorm q.1^q.2 ≤ y) = C := by
    ext q
    simp only [mem_filter, A, C, mem_powerTerms, not_le]
    exact ⟨fun ⟨⟨hp,_,hx,hg⟩,hy⟩ => ⟨hp,hy,hx,hg⟩,
      fun ⟨hp,hy,hx,hg⟩ => ⟨⟨hp,(Nat.zero_le _).trans_lt hy,hx,hg⟩,hy⟩⟩
  have hp := sum_filter_add_sum_filter_not A (fun q => idealNorm q.1^q.2 ≤ y) f
  rw [form, form'] at hp
  exact sub_eq_of_eq_add (by rw [add_comm]; exact hp.symm)

private theorem degree_one_eq_filter (g : V → ℕ → Prop) (x : ℕ) :
    (powerTerms x (x/2) g).filter (fun q => q.2 = 1 ∧ (idealNorm q.1).Prime) =
      ((primeIdeals K x).filter (fun P => g P.val 1)).map
        (⟨fun P => (P.val, 1), fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)⟩ : PrimeWindow K x ↪ V × ℕ) := by
  ext q
  constructor
  · intro h
    obtain ⟨hpow, hOne, hPrime⟩ := mem_filter.mp h
    obtain ⟨_, hLower, hUpper, hg⟩ := mem_powerTerms.mp hpow
    rw [hOne, pow_one] at hLower hUpper
    rw [hOne] at hg
    let P : PrimeWindow K x := ⟨q.1, hPrime, mem_Ioc.mpr ⟨hLower,hUpper⟩⟩
    exact mem_map.mpr ⟨P, mem_filter.mpr ⟨every_prime_ideal P, hg⟩, Prod.ext rfl hOne.symm⟩
  · intro h
    obtain ⟨P,hP,rfl⟩ := mem_map.mp h
    change (P.val, (1 : ℕ)) ∈ (powerTerms x (x/2) g).filter _
    obtain ⟨hLow,hHigh⟩ := mem_Ioc.mp P.property.2
    exact mem_filter.mpr ⟨mem_powerTerms.mpr ⟨zero_lt_one, by simpa only [pow_one, idealNorm] using hLow,
      by simpa only [pow_one, idealNorm] using hHigh, (mem_filter.mp hP).2⟩, rfl, P.property.1⟩

theorem exact_trimming (g : V → ℕ → Prop) {x : ℕ} (xpos : 0 < x) :
    0 ≤ vonMangoldtPrefix g x - vonMangoldtPrefix g (x/2) - degreeOne x g ∧
    vonMangoldtPrefix g x - vonMangoldtPrefix g (x/2) - degreeOne x g ≤ (d : ℝ) * sqrt x * log x := by
  rw [prefix_sub_eq_interval g (Nat.div_le_self _ _)]
  let A := powerTerms x (x/2) g
  let ex := fun (q : V × ℕ) => q.2 = 1 ∧ (idealNorm q.1).Prime
  let B := A.filter (fun q => ¬ex q)
  have sumEq := sum_filter_add_sum_filter_not A ex (fun q => log (idealNorm q.1))
  change (∑ q ∈ (powerTerms x (x/2) g).filter ex, log (idealNorm q.1)) + _ = _ at sumEq
  rw [degree_one_eq_filter, sum_map] at sumEq
  change degreeOne x g + (∑ q ∈ B, log (idealNorm q.1)) = _ at sumEq
  rw [← sumEq, add_sub_cancel_left]
  constructor
  · exact sum_nonneg (fun q _ => log_natCast_nonneg _)
  · apply ProbePrimePowerTrimming.dropped_log_mass B xpos
    intro q hq
    obtain ⟨hw, hex⟩ := mem_filter.mp hq
    obtain ⟨hExp,_, hNorm, _⟩ := mem_powerTerms.mp hw
    let T := ProbePrimeSlots.actualSlots (K := K)
    have prime := Ideal.prime_of_isPrime q.1.ne_bot q.1.isPrime
    have pos := T.degreePos _ prime
    refine ⟨hExp, ?_, hNorm⟩
    change 2 ≤ T.f q.1.asIdeal * q.2
    by_contra! h
    have fs : T.f q.1.asIdeal = 1 := by
      apply le_antisymm _ (Nat.succ_le_iff.mpr pos)
      exact (Nat.le_mul_of_pos_right _ hExp).trans (by omega)
    have ms : q.2 = 1 := by
      rw [fs, one_mul] at h
      omega
    apply hex
    refine ⟨ms, ?_⟩
    change (Ideal.absNorm q.1.asIdeal).Prime
    rw [T.normPrime _ prime, fs, pow_one]
    exact T.prime _ prime

end ProbeActualPrimeSums

#print axioms ProbeActualPrimeSums.mem_powerTerms
#print axioms ProbeActualPrimeSums.exact_trimming
