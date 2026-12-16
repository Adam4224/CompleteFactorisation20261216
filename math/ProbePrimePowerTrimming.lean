module

public import ProbeCanonicalPopulation
public import ProbePrimeSlots
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Astra 6.2. Discarding higher powers and higher residue degrees
costs at most d sqrt(x) log(x), with coefficient one. -/

noncomputable section
namespace ProbePrimePowerTrimming
open Finset IsDedekindDomain NumberField Real
open scoped NumberField Classical BigOperators

section Finite
variable {ι : Type*} {d x : ℕ}

private theorem trimming (P : Finset (ι × ℕ)) (p f : ι → ℕ) (slot : ι → Fin d)
    (inject : ∀ a b, p a = p b → slot a = slot b → a = b) (xpos : 0 < x)
    (bounds : ∀ q ∈ P, 2 ≤ p q.1 ∧ 0 < q.2 ∧ 2 ≤ f q.1 * q.2 ∧ p q.1^(f q.1*q.2) ≤ x) :
    ∑ q ∈ P, log ((p q.1 : ℝ)^(f q.1)) ≤ (d : ℝ) * sqrt x * log x := by
  let projection : ι × ℕ → ℕ × Fin d := fun q => (p q.1, slot q.1)
  let box := (Icc 1 x.sqrt).product (univ : Finset (Fin d))
  let w : ι × ℕ → ℝ := fun q => log ((p q.1 : ℝ)^(f q.1))
  have project (q : ι × ℕ) (hq : q ∈ P) : projection q ∈ box := by
    obtain ⟨hp, _, hex, hpow⟩ := bounds q hq
    change (p q.1, slot q.1) ∈ (Icc 1 x.sqrt).product univ
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans hp,
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right ((by decide : 1 ≤ 2).trans hp) hex).trans hpow)⟩,
      mem_univ _⟩
  have each (s : ℕ × Fin d) : ∑ q ∈ P.filter (fun i => projection i = s), w q ≤ log x := by
    let B := P.filter (fun i => projection i = s)
    by_cases emp : B = ∅
    · change _ ≤ _
      rw [show P.filter (fun i => projection i = s) = ∅ from emp, sum_empty]
      exact log_nonneg (by exact_mod_cast xpos)
    obtain ⟨q0, hq0⟩ := nonempty_iff_ne_empty.mpr emp
    have first (q : ι × ℕ) (hq : q ∈ B) : q.1 = q0.1 := by
      have eq := (mem_filter.mp hq).2.trans (mem_filter.mp hq0).2.symm
      exact inject _ _ (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    let l := w q0
    have lpos : 0 < l := by
      obtain ⟨hp, _, hm, _⟩ := bounds q0 (mem_filter.mp hq0).1
      have hfp : 0 < f q0.1 := by
        by_contra h; have hzero : f q0.1 = 0 := by omega
        simp [hzero] at hm
      exact log_pos (one_lt_pow₀ (by exact_mod_cast (Nat.lt_of_succ_le hp)) (by omega : f q0.1 ≠ 0))
    have powlog (q : ι × ℕ) (hq : q ∈ B) : (q.2 : ℝ)*l ≤ log x := by
      obtain ⟨hp, _, _, hz⟩ := bounds q (mem_filter.mp hq).1
      have expBound : ((p q.1 : ℝ)^(f q.1))^q.2 ≤ (x : ℝ) := by
        rw [← pow_mul]
        exact_mod_cast hz
      have pos : 0 < ((p q.1 : ℝ)^(f q.1))^q.2 := by positivity
      have xx := log_le_log pos expBound
      rw [log_pow, first q hq] at xx
      exact xx
    have bd' : B.image Prod.snd ⊆ Icc 1 ⌊log (x : ℝ)/l⌋₊ := by
      intro m hm
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
      refine mem_Icc.mpr ⟨(bounds q (mem_filter.mp hq).1).2.1, ?_⟩
      exact Nat.le_floor ((le_div_iff₀ lpos).mpr (powlog q hq))
    have inj' : Set.InjOn Prod.snd (↑B : Set (ι × ℕ)) := by
      intro a ha b hb eq
      exact Prod.ext ((first _ ha).trans (first _ hb).symm) eq
    have bd : B.card ≤ ⌊log (x : ℝ)/l⌋₊ := by
      have hi := card_le_card bd'
      rwa [card_image_of_injOn inj', Nat.card_Icc, Nat.add_sub_cancel] at hi
    have wr : ∑ q ∈ B, w q = B.card * l := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun q hq => by simp only [w, l, first q hq])
    change ∑ q ∈ B, w q ≤ log x
    rw [wr]
    have lx : 0 ≤ log x := log_nonneg (by exact_mod_cast xpos)
    exact (le_div_iff₀ lpos).mp ((by exact_mod_cast bd : (B.card : ℝ) ≤ ⌊log (x : ℝ)/l⌋₊).trans
      (Nat.floor_le (div_nonneg lx lpos.le)))
  change ∑ q ∈ P, w q ≤ _
  rw [← sum_fiberwise_of_maps_to project w]
  calc
    _ ≤ ∑ _ ∈ box, log (x : ℝ) := sum_le_sum (fun s _ => each s)
    _ = (d : ℝ) * (x.sqrt : ℝ) * log x := by
      have cb : box.card = x.sqrt * d := by
        calc
          _ = (Icc 1 x.sqrt).card * (univ : Finset (Fin d)).card := Finset.card_product _ _
          _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel, card_univ, Fintype.card_fin]
      rw [sum_const, nsmul_eq_mul, cb, Nat.cast_mul]
      rw [mul_comm (x.sqrt : ℝ) (d : ℝ)]
    _ ≤ (d : ℝ) * sqrt x * log x := by
      have h : (x.sqrt : ℝ) ≤ sqrt x := le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' x)
      gcongr

end Finite

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)
local notation "d" => Module.finrank ℚ K

theorem dropped_log_mass (P : Finset (HeightOneSpectrum R × ℕ)) {x : ℕ} (xpos : 0 < x)
    (bounds : ∀ q ∈ P, 0 < q.2 ∧ 2 ≤ (ProbePrimeSlots.actualSlots (K := K)).f q.1.asIdeal * q.2 ∧
      Ideal.absNorm q.1.asIdeal ^ q.2 ≤ x) :
    ∑ q ∈ P, log (Ideal.absNorm q.1.asIdeal : ℝ) ≤ (d : ℝ) * sqrt x * log x := by
  let T := ProbePrimeSlots.actualSlots (K := K)
  have prime (v : HeightOneSpectrum R) : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have norm (v : HeightOneSpectrum R) : Ideal.absNorm v.asIdeal = T.p v.asIdeal ^ T.f v.asIdeal :=
    T.normPrime v.asIdeal (prime v)
  have inj (a b : HeightOneSpectrum R) : T.p a.asIdeal = T.p b.asIdeal →
      T.slot a.asIdeal = T.slot b.asIdeal → a = b := by
    intro hp hs
    exact HeightOneSpectrum.ext (T.distinct _ _ (prime a) (prime b) hp hs)
  have step (q : HeightOneSpectrum R × ℕ) (hq : q ∈ P) := bounds q hq
  have h := trimming P (fun v => T.p v.asIdeal) (fun v => T.f v.asIdeal)
    (fun v => T.slot v.asIdeal) inj xpos (by
      intro q hq
      obtain ⟨hm,hf,hp⟩ := step q hq
      rw [norm, ← pow_mul] at hp
      exact ⟨(T.prime _ (prime q.1)).two_le, hm, hf, hp⟩)
  simpa only [norm, Nat.cast_pow] using h

end ProbePrimePowerTrimming

#print axioms ProbePrimePowerTrimming.dropped_log_mass
