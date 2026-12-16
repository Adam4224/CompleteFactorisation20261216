module

public import KalaiFiniteDraw
public import Mathlib.Data.Nat.Factors

@[expose] public section

/-! Astra 6.2. The probability of a complete ordered transcript of the
uncapped sampler factors into normalized geometric visit-count laws. -/

noncomputable section
namespace KalaiVisitLaw
open scoped Classical

/-- Strictly positive recorded values above one, with self-transitions allowed.
The terminal draw of one is implicit. -/
def valid : ℕ → List ℕ → Prop
  | _, [] => True
  | m, j :: js => (2 ≤ j ∧ j ≤ m) ∧ valid j js

/-- Probability of drawing exactly the given list followed by one, when the
next draw is uniform on `[1,m]`. -/
def transcriptWeight : ℕ → List ℕ → ℝ
  | m, [] => (m : ℝ)⁻¹
  | m, j :: js =>
      if 2 ≤ j ∧ j ≤ m then (m : ℝ)⁻¹ * transcriptWeight j js else 0

theorem valid_weight (m : ℕ) (js : List ℕ) (h : valid m js) :
    transcriptWeight m js = (m : ℝ)⁻¹ * (js.map fun j : ℕ => (j : ℝ)⁻¹).prod := by
  induction js generalizing m with
  | nil => simp [transcriptWeight]
  | cons j js ih =>
    exact by
      rw [transcriptWeight, if_pos h.1, ih j h.2, List.map_cons, List.prod_cons]

private theorem valid_mono {m M : ℕ} (h : m ≤ M) (js : List ℕ) :
    valid m js → valid M js := by
  cases js with
  | nil => exact id
  | cons j js => exact fun hj => ⟨⟨hj.1.1, hj.1.2.trans h⟩, hj.2⟩

private theorem valid_repeat {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (js : List ℕ)
    (hj : valid m js) : valid m (List.replicate k m ++ js) := by
  induction k with
  | zero => exact hj
  | succ k ih => exact ⟨⟨hm, le_rfl⟩, ih⟩

/-- The increasing prefix parameter `n` gives bound `n+1` on the initial
uniform draw. Each count is expanded into its descending block of visits. -/
def descendingVisits (counts : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => List.replicate (counts (n + 2)) (n + 2) ++ descendingVisits counts n

theorem descending_valid (counts : ℕ → ℕ) (n : ℕ) :
    valid (n + 1) (descendingVisits counts n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact valid_repeat (by omega) _ _ (valid_mono (Nat.le_succ (n + 1)) _ ih)

theorem descending_count (counts : ℕ → ℕ) (n j : ℕ) :
    List.count j (descendingVisits counts n) =
      if 2 ≤ j ∧ j ≤ n + 1 then counts j else 0 := by
  induction n with
  | zero => simp [descendingVisits, show ¬(2 ≤ j ∧ j ≤ 0 + 1) by omega]
  | succ n ih =>
    rw [descendingVisits, List.count_append, List.count_replicate, ih]
    by_cases hj : j = n + 2
    · subst j
      simp [show ¬(2 ≤ n + 2 ∧ n + 2 ≤ n + 1) by omega,
        show 2 ≤ n + 2 by omega]
    · have h : (2 ≤ j ∧ j ≤ n + 1 + 1) ↔ (2 ≤ j ∧ j ≤ n + 1) := by omega
      simp [hj, Ne.symm hj, h]

private theorem descending_congr (counts counts' : ℕ → ℕ) (n : ℕ)
    (h : ∀ j, 2 ≤ j → j ≤ n + 1 → counts j = counts' j) :
    descendingVisits counts n = descendingVisits counts' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [descendingVisits, descendingVisits, h (n + 2) (by omega) (by omega)]
    exact congrArg _ (ih fun j hj hjn => h j hj (by omega))

private theorem peel_top (m : ℕ) (js : List ℕ) (h : valid (m + 1) js) :
    ∃ k rest, js = List.replicate k (m + 1) ++ rest ∧ valid m rest := by
  induction js with
  | nil => exact ⟨0, [], rfl, trivial⟩
  | cons j js ih =>
    obtain ⟨⟨hj, hjm⟩, hs⟩ := h
    by_cases he : j = m + 1
    · subst j
      obtain ⟨k, rest, hk, hr⟩ := ih hs
      exact ⟨k + 1, rest, congrArg (List.cons (m + 1)) hk, hr⟩
    · exact ⟨0, j :: js, rfl, ⟨⟨hj, by omega⟩, hs⟩⟩

theorem transcript_represented (n : ℕ) (js : List ℕ) (h : valid (n + 1) js) :
    ∃ counts, descendingVisits counts n = js := by
  induction n generalizing js with
  | zero =>
    cases js with
    | nil => exact ⟨fun _ => 0, rfl⟩
    | cons j js => exact False.elim (by have hj := h.1; omega)
  | succ n ih =>
    obtain ⟨k, rest, hk, hr⟩ := peel_top (n + 1) js h
    obtain ⟨counts, hc⟩ := ih rest hr
    refine ⟨Function.update counts (n + 2) k, ?_⟩
    have hu : descendingVisits (Function.update counts (n + 2) k) n =
        descendingVisits counts n :=
      descending_congr _ _ _ (fun j _ hj => Function.update_of_ne (by omega) _ _)
    rw [descendingVisits, Function.update_self, hu, hc, ← hk]

def geometricMass (j k : ℕ) : ℝ := (1 - (j : ℝ)⁻¹) * ((j : ℝ)⁻¹) ^ k

theorem geometric_normalized (j : ℕ) (hj : 2 ≤ j) :
    HasSum (geometricMass j) 1 := by
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < j := by linarith
  have hq : (j : ℝ)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one hjpos).mpr (by linarith)
  have hsum := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hjpos.le) hq).mul_left
    (1 - (j : ℝ)⁻¹)
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hq.ne')] at hsum
  unfold geometricMass
  exact hsum

def independentWeight (counts : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => geometricMass (n + 2) (counts (n + 2)) * independentWeight counts n

private theorem geometric_telescope (n : ℕ) :
    (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ)⁻¹ =
      ((n + 2 : ℕ) : ℝ)⁻¹ := by
  push_cast
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h₁, h₂]
  ring

theorem independent_transcript (counts : ℕ → ℕ) (n : ℕ) :
    transcriptWeight (n + 1) (descendingVisits counts n) = independentWeight counts n := by
  induction n with
  | zero => simp [transcriptWeight, descendingVisits, independentWeight]
  | succ n ih =>
    rw [valid_weight _ _ (descending_valid counts (n + 1))]
    rw [valid_weight _ _ (descending_valid counts n)] at ih
    rw [independentWeight, ← ih]
    simp only [descendingVisits, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, geometricMass]
    conv_rhs =>
      rw [show ∀ x y z w : ℝ, x * y * (z * w) = (x * z) * (y * w) by intros; ring,
        geometric_telescope]

def appendedPrimes (visits : List ℕ) : List ℕ := visits.filter fun j => decide j.Prime

theorem appended_factorization (visits : List ℕ) :
    List.Perm (appendedPrimes visits) (appendedPrimes visits).prod.primeFactorsList := by
  apply Nat.primeFactorsList_unique rfl
  exact fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2

end KalaiVisitLaw

#print axioms KalaiVisitLaw.geometric_normalized
#print axioms KalaiVisitLaw.descending_count
#print axioms KalaiVisitLaw.transcript_represented
#print axioms KalaiVisitLaw.independent_transcript
#print axioms KalaiVisitLaw.appended_factorization
