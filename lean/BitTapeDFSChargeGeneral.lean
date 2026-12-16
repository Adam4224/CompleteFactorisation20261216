module

public import BitTapeDFSRate

@[expose] public section

/-! A physical node probability bound with schedule-specific success
witnesses. Neither the source of the floor nor its analytic hypotheses
are part of this implication. -/
noncomputable section
namespace BitTape.DFS
open Filter Real IntegerInputScales
open LateAuxiliarySchedule (epsilon)
open FifthOwnRationalPopulation (timeTop)
open BitYCutoff (f)
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

theorem charge_general {B : Node} {q : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (total : ∀ N, 1<N → 0<q N)
    (cost : ∃ d : ℕ, ∀ N : ℕ, 1<N →
      RunsNode B N (ENNReal.ofReal (((N.size:ℝ)+2)^d / q N)))
    (prime : ∀ N, 1<N → NativeLiteralPrimeTest.test N=true → q N=1)
    (lower : ∃ᶠ k : ℕ in atTop, 15≤k ∧ ∀ᶠ N : ℕ in atTop, 1<N →
      NativeLiteralPrimeTest.test N=false → 0<k → k<2^N.size.size →
      ∃ x : ℝ, 0<x ∧ 1/x ≤ Real.exp (epsilon k*H N) ∧
        (1/2:ℝ)^N.size.size * ((1/2:ℝ)^(m*(f k N).size)*x) ≤ q N) :
    Total B ∧ Growth B ((m:ℝ)*(64/9:ℝ)^(1/3:ℝ)) := by
  obtain ⟨d,h⟩ := cost
  refine ⟨fun N large => ⟨_,ENNReal.ofReal_ne_top,h N large⟩,power_growth hm ?_⟩
  apply lower.mono
  intro k hk
  refine ⟨hk.1,d+2,?_⟩
  filter_upwards [hk.2,eventually_gt_atTop (1:ℕ),eventually_ge_atTop (2^k:ℕ),
    timeTop.eventually_ge_atTop 0] with N pass large count hp
  let a := m*(f k N).size
  have r : 1/q N ≤ 2^N.size.size * 2^a * exp (epsilon k * H N) := by
    cases t : NativeLiteralPrimeTest.test N with
    | true =>
      rw [prime N large t,div_one]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
        (one_le_exp (mul_nonneg (BitYCutoff.e_pos k).le hp))
    | false =>
      have fits : k<2^N.size.size := (Nat.lt_size.mpr count).trans (Nat.lt_size_self _)
      obtain ⟨x,xp,le,e⟩ := pass large t (by have := hk.1;omega) fits
      calc
        _ ≤ 1/((1/2:ℝ)^N.size.size * ((1/2:ℝ)^a*x)) := one_div_le_one_div_of_le (by positivity) e
        _ = 2^N.size.size * 2^a * (1/x) := by
          simp only [div_eq_mul_inv,one_mul,mul_inv,inv_pow,inv_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)
  have s : (2:ℝ)^N.size.size ≤ ((N.size:ℝ)+2)^2 := by
    exact_mod_cast (BitYRatio.power_size N.size).trans
      (show 2*(N.size+1)≤(N.size+2)^2 by nlinarith)
  have pos := total N large
  apply (h N large).mono
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((N.size:ℝ)+2)^d*(1/q N) := by ring
    _ ≤ ((N.size:ℝ)+2)^d*(((N.size:ℝ)+2)^2 * 2^a * exp (epsilon k * H N)) :=
      mul_le_mul_of_nonneg_left (r.trans (by gcongr)) (by positivity)
    _ = _ := by rw [pow_add];unfold a;ring

end BitTape.DFS
#print axioms BitTape.DFS.charge_general
