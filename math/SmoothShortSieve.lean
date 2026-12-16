module

public import ShortSieve
public import MarkedSaddle

@[expose] public section

/-! Astra 6.2. Absolute numerator transfer for physical score fibres
using short divided intervals exclusively. -/
namespace SmoothShortSieve
open Finset SmoothIntervals ScalarPopulations SmoothPatternCounts SmoothSieveTransfer
open SaddleFormula SaddleProducts ProgressionSieve ContentProjection
open scoped BigOperators Classical

noncomputable def bits (j p : ℕ) : ℝ := if p∣j then 1 else 0

theorem jointCount (O V : Finset ℕ) (pr : ∀p∈V,p.Prime) :
    (∑ j∈O,∏ p∈V,bits j p)=((O.filter (divisor V∣·)).card:ℝ) := by
  have per j : (∏ p∈V,bits j p)=if divisor V∣j then 1 else 0 := by
    dsimp only [bits]
    rw [indicators]
    by_cases yes : divisor V∣j
    · rw [if_pos yes,if_pos ((productDvd V pr j).mp yes)]
    · rw [if_neg yes,if_neg (fun h => yes ((productDvd V pr j).mpr h))]
  simp_rw [per,ContentProjection.sumInd,one_mul]

theorem missCount (O E : Finset ℕ) :
    (∑ j∈O,∏ p∈E,(1-bits j p))=((O.filter (fun j => ∀p∈E,¬p∣j)).card:ℝ) := by
  have per j : (∏ p∈E,(1-bits j p))=if ∀p∈E,¬p∣j then 1 else 0 := by
    rw [← indicators E (fun p => ¬p∣j)]
    exact prod_congr rfl (fun p _ => by by_cases yes : p∣j <;> simp [bits,yes])
  simp_rw [per,ContentProjection.sumInd,one_mul]

theorem support (y h Q s p : ℕ) (sq : s∣Q) (qs : smooth y Q)
    (pe : p∈forbidden y h Q s) : p.Prime ∧ p≤y := by
  have pp := primes y h Q s p pe
  refine ⟨pp,?_⟩
  rcases mem_union.mp pe with a|b
  · exact (mem_filter.mp a).2
  · exact Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp qs p pp ((Nat.dvd_of_mem_primeFactors b).trans (Nat.div_dvd_of_dvd sq)))

noncomputable def rawError (S T : Finset ℕ) (β ε : ℝ) (k : ℕ) :=
  2*(∑ p∈S,(p:ℝ)^(-β))^k/(k.factorial:ℝ)+ε*positive S (-β)+(2+ε)*(∑ p∈T,(p:ℝ)^(-β))

theorem numeratorShort (y x len h Q s z k : ℕ) (κ ε β : ℝ)
    (hp : 0<h) (qp : 0<Q) (sq : s∣Q) (cs : s.Coprime h) (qs : smooth y Q)
    (zp : 0<z) (bp : 0<β) (kz : 0≤κ) (ez : 0≤ε) :
    let E := forbidden y h Q s
    let S := E.filter (·≤z)
    let F d := ((segment y x len (s*d)).card:ℝ)
    (∀d : ℕ, 0<d → d≤max (z^k) y →
      |F d-κ*(d:ℝ)^(-β)|≤κ*ε*(d:ℝ)^(-β)) →
    |((numerator y x len h Q s).card:ℝ)-κ*signed E β|≤κ*rawError S (E\S) β ε k := by
  intro E S F sampled
  let O := segment y x len s
  let a (p : ℕ) := (p:ℝ)^(-β)
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have allP (p) (pe : p∈E) := support y h Q s p sq qs pe
  have inst (V : Finset ℕ) (vs : V⊆E) : (∑ j∈O,∏ p∈V,bits j p)=F (divisor V) := by
    have pr (p) (ph : p∈V) := (allP p (vs ph)).1
    have sm := smoothProduct V y (fun p ph => Nat.mem_smoothNumbers_of_lt (pr p ph).pos
      (Nat.lt_succ_of_le (allP p (vs ph)).2))
    rw [jointCount O V pr]
    dsimp only [F,O]
    exact_mod_cast divided y x len s (divisor V) sp (prod_pos (fun p ph => (pr p ph).pos)) sm
  have units (p) (ph : p∈E) : 0≤a p ∧ a p≤1 :=
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,(le_of_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (allP p ph).1.one_lt) (neg_lt_zero.mpr bp)))⟩
  have small (V) (vs : V⊆S) (vk : V.card≤k) :
      |(∑ j∈O,∏ p∈V,bits j p)-κ*(∏ p∈V,a p)|≤κ*ε*(∏ p∈V,a p) := by
    have sub : V⊆E := vs.trans (filter_subset _ _)
    have dp : 0<divisor V := prod_pos (fun p ph => (allP p (sub ph)).1.pos)
    have pow : divisor V≤z^V.card := calc
      divisor V ≤ ∏ _p∈V, z := prod_le_prod₀ (fun p _ => Nat.zero_le p)
        (fun p ph => (mem_filter.mp (vs ph)).2)
      _ = z^V.card := prod_const _
    have bound := pow.trans (Nat.pow_le_pow_right zp vk)
    have val := sampled (divisor V) dp (bound.trans (le_max_left _ _))
    rw [inst V sub]
    simpa only [powerProduct,a] using val
  have large (p) (ph : p∈E\S) : (∑ j∈O,bits j p)≤κ*(1+ε)*a p := by
    have pe := (mem_sdiff.mp ph).1
    have supp := allP p pe
    have val := (abs_le.mp (sampled p supp.1.pos (supp.2.trans (le_max_right _ _)))).2
    have eq := inst {p} (singleton_subset_iff.mpr pe)
    simp only [prod_singleton,divisor] at eq
    rw [eq]; dsimp only [a];linarith only [val]
  have cmp := ShortSieve.split E S (filter_subset _ _) O a bits κ ε k kz ez units
    (fun j _ p _ => by by_cases yes : p∣j <;> simp [bits,yes]) small large
  have eq := actual y x len h Q s hp qp sq cs (Nat.mem_smoothNumbers_of_dvd qs sq)
  rw [missCount,← eq] at cmp
  change |((numerator y x len h Q s).card:ℝ)-κ*signed E β|≤_ at cmp
  exact cmp.trans_eq (by dsimp only [rawError,positive,a];ring)

end SmoothShortSieve
#print axioms SmoothShortSieve.jointCount
#print axioms SmoothShortSieve.numeratorShort
