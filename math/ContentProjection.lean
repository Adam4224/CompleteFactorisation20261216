module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Conditional projection on the actual finite integer cell in (8). -/
namespace ContentProjection
open Finset
open scoped BigOperators

variable {Ω J : Type*} [DecidableEq J]

noncomputable def mean (s : Finset Ω) (key : Ω → J) (f : Ω → ℝ) (j : J) : ℝ :=
  (∑ x ∈ s.filter (fun x => key x = j), f x) /
    ((s.filter (fun x => key x = j)).card : ℝ)

theorem testMean (s : Finset Ω) (key : Ω → J) (f : Ω → ℝ) (g : J → ℝ) :
    ∑ x ∈ s, mean s key f (key x) * g (key x) =
    ∑ x ∈ s, f x * g (key x) := by
  classical
  have maps : ∀ x ∈ s, key x ∈ s.image key := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to maps (fun x => mean s key f (key x) * g (key x)),
      ← sum_fiberwise_of_maps_to maps (fun x => f x * g (key x))]
  apply sum_congr rfl
  intro j hj
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  let v := s.filter (fun x => key x = key y)
  have hm : y ∈ v := mem_filter.mpr ⟨hy,rfl⟩
  have hp : (v.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨y,hm⟩).ne'
  have hk : ∀ x ∈ v, key x = key y := fun _ h => (mem_filter.mp h).2
  change (∑ x ∈ v, mean s key f (key x) * g (key x)) = ∑ x ∈ v, f x * g (key x)
  calc
    _ = ∑ _x ∈ v, mean s key f (key y) * g (key y) :=
      sum_congr rfl fun x hx => by rw [hk x hx]
    _ = (∑ x ∈ v, f x) * g (key y) := by
      rw [sum_const, nsmul_eq_mul]
      change (v.card : ℝ) * (((∑ x ∈ v, f x) / v.card) * g (key y)) = _
      field_simp
    _ = _ := by rw [sum_mul]; exact sum_congr rfl fun x hx => by rw [hk x hx]

theorem meanSub (s : Finset Ω) (key : Ω → J) (f g : Ω → ℝ) (j : J) :
    mean s key (fun x => f x - g x) j = mean s key f j - mean s key g j := by
  simp [mean, sum_sub_distrib, sub_div]

theorem energyContraction (s : Finset Ω) (key : Ω → J) (f : Ω → ℝ) :
    ∑ x ∈ s, (mean s key f (key x))^2 ≤ ∑ x ∈ s, (f x)^2 := by
  let a := mean s key f
  have h := testMean s key f a
  change ∑ x ∈ s, a (key x) * a (key x) = ∑ x ∈ s, f x * a (key x) at h
  have hz := sum_nonneg (s := s) (fun x _ => sq_nonneg (f x - a (key x)))
  simp_rw [sub_sq] at hz
  simp only [sum_add_distrib, sum_sub_distrib] at hz
  have he : ∑ x ∈ s, 2 * f x * a (key x) = 2 * ∑ x ∈ s, f x * a (key x) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [he, ← h] at hz
  simp only [← sq] at hz
  change ∑ x ∈ s, a (key x)^2 ≤ _
  linarith

/-- The clipped proxy and the two gcd contents are measured on the same actual cell. -/
theorem projection (s : Finset Ω) (S T : Ω → J) (vS vT : J → J)
    (common : ∀ x ∈ s, vS (S x) = vT (T x)) (H : Ω → ℝ) (clip : J → ℝ) :
    let a := mean s T (fun x => H x - clip (S x))
    let e := fun x => mean s S H (S x) - clip (S x)
    ∑ x ∈ s, (a (T x))^2 ≤
    (∑ x ∈ s, (a (T x) - a (vT (T x)))^2) + ∑ x ∈ s, (e x)^2 := by
  classical
  let a := mean s T (fun x => H x - clip (S x))
  let e := fun x => mean s S H (S x) - clip (S x)
  let b := fun x => a (vT (T x))
  have hT : ∑ x ∈ s, a (T x) * b x = ∑ x ∈ s, (H x - clip (S x)) * b x :=
    testMean s T _ (fun t => a (vT t))
  have hS : ∑ x ∈ s, mean s S H (S x) * b x = ∑ x ∈ s, H x * b x := by
    have h := testMean s S H (fun j => a (vS j))
    calc
      _ = ∑ x ∈ s, mean s S H (S x) * a (vS (S x)) :=
        sum_congr rfl fun x hx => by rw [common x hx]
      _ = _ := h
      _ = _ := sum_congr rfl fun x hx => by rw [common x hx]
  have cross : ∑ x ∈ s, a (T x) * b x = ∑ x ∈ s, e x * b x := by
    rw [hT]; dsimp only [e]; simp only [sub_mul, sum_sub_distrib, hS]
  have hz := sum_nonneg (s := s) (fun x _ => sq_nonneg (b x - e x))
  have hdiff : (∑ x ∈ s, (a (T x) - b x)^2) + (∑ x ∈ s, (e x)^2) -
      (∑ x ∈ s, (a (T x))^2) = ∑ x ∈ s, (b x - e x)^2 := by
    simp_rw [sub_sq]
    simp only [sum_add_distrib, sum_sub_distrib]
    simp_rw [mul_assoc (2:ℝ), ← mul_sum, cross, mul_comm (b _) (e _)]
    ring
  change ∑ x ∈ s, (a (T x))^2 ≤ (∑ x ∈ s, (a (T x) - b x)^2) + ∑ x ∈ s, (e x)^2
  linarith

noncomputable def cell (left width h : ℕ) : Finset ℕ :=
  (Ioc left (left + width)).filter (fun n => Nat.Coprime n h)

theorem sharedGcd (n Q K : ℕ) :
    (n.gcd Q).gcd K = (n.gcd K).gcd Q := by
  rw [Nat.gcd_assoc, Nat.gcd_assoc, Nat.gcd_comm Q K]


theorem meanMono (s : Finset Ω) (key : Ω → J) (f g : Ω → ℝ)
    (le : ∀ x ∈ s, f x ≤ g x) (j : J) : mean s key f j ≤ mean s key g j := by
  unfold mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun x hx => le x (mem_filter.mp hx).1

theorem meanZero (s : Finset Ω) (key : Ω → J) (j : J) : mean s key (fun _ => 0) j = 0 := by
  simp [mean]

theorem meanConstLe (s : Finset Ω) (key : Ω → J) (M : ℝ) (hM : 0≤M) (j : J) :
    mean s key (fun _ => M) j ≤ M := by
  simp only [mean,sum_const,nsmul_eq_mul]
  by_cases h : ((s.filter (fun x => key x = j)).card : ℝ) = 0
  · simpa [h] using hM
  · exact le_of_eq (by field_simp)

theorem splitEnergy (s : Finset Ω) (F A B : Ω → ℝ) (split : ∀ x ∈ s, F x = A x + B x) :
    ∑ x ∈ s, (F x)^2 ≤ 2*(∑ x ∈ s,(A x)^2) + 2*(∑ x ∈ s,(B x)^2) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [split x hx]
  nlinarith [sq_nonneg (A x - B x)]

theorem sumInd (s : Finset Ω) (p : Ω → Prop) [DecidablePred p] (C : ℝ) :
    (∑ x ∈ s, if p x then C else 0) = C * (s.filter p).card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Finite version of (8) before replacement of the actual fibre frequencies
by their period frequencies. No sigma-algebra independence or conditional
distribution on a hypothetical random integer is assumed. -/
theorem cellEnergy (left width h Q K U : ℕ) (f : ℕ → ℝ) (M c : ℝ)
    (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hf : ∀ n ∈ cell left width h, 0 ≤ f n ∧ f n ≤ 1)
    (full : ∀ t, mean (cell left width h) (fun n => n.gcd K) f t ≤ M) :
    let s := cell left width h
    let S (n : ℕ) := n.gcd Q
    let T (n : ℕ) := n.gcd K
    let H := fun n => if S n ≤ U then f n else 0
    let d := mean s S H
    let clip := fun j => min (d j) (2*c)
    (∑ n ∈ s, (mean s T (fun n => f n - clip (S n)) (T n))^2) ≤
      8*(M+2*c)^2 * (s.filter (fun n => T n ≠ (T n).gcd Q)).card +
      2*(∑ n ∈ s, (d (S n) - clip (S n))^2) +
      2*(s.filter (fun n => U < S n)).card := by
  classical
  intro s S T H d clip
  let a := mean s T (fun n => H n - clip (S n))
  let b := mean s T (fun n => f n - H n)
  have Hz (n) (hn : n∈s) : 0≤H n ∧ H n≤f n := by
    dsimp only [H]; split <;> simp [(hf n hn).1]
  have nonnegMean (key : ℕ → ℕ) (g : ℕ → ℝ) (h0 : ∀ n ∈ s, 0 ≤ g n) (j) :
      0 ≤ mean s key g j :=
    (meanZero s key j) ▸ meanMono s key _ _ h0 j
  have cz (j) : 0 ≤ clip j := le_min (nonnegMean S _ (fun n hn => (Hz n hn).1) j) (by linarith)
  have az (j) : |a j| ≤ M + 2*c := by
    change |mean s T (fun n => H n - clip (S n)) j| ≤ _
    rw [meanSub, abs_le]
    have upper := (meanMono s T H f (fun n hn => (Hz n hn).2) j).trans (full j)
    have lower := nonnegMean T H (fun n hn => (Hz n hn).1) j
    have c0 := nonnegMean T (fun n => clip (S n)) (fun n _ => cz _) j
    have c1 := (meanMono s T (fun n => clip (S n)) (fun _ => 2*c)
      (fun n _ => min_le_right _ _) j).trans (meanConstLe s T (2*c) (by linarith) j)
    constructor <;> linarith
  have proj := projection s S T (fun j => j.gcd K) (fun j => j.gcd Q)
    (fun n _ => sharedGcd n Q K) H clip
  have rare : (∑ n ∈ s, (a (T n) - a ((T n).gcd Q))^2) ≤
      (4*(M+2*c)^2) * (s.filter (fun n => T n ≠ (T n).gcd Q)).card := by
    rw [← sumInd]
    apply sum_le_sum
    intro n _
    by_cases he : T n = (T n).gcd Q
    · rw [if_neg (not_not_intro he), ← he, sub_self]; norm_num
    · rw [if_pos he]
      have habs := (abs_sub (a (T n)) (a ((T n).gcd Q))).trans
        (add_le_add (az (T n)) (az ((T n).gcd Q)))
      calc
        _ = |a (T n) - a ((T n).gcd Q)|^2 := (sq_abs _).symm
        _ ≤ ((M+2*c)+(M+2*c))^2 := pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = _ := by ring
  have tail : (∑ n ∈ s, (b (T n))^2) ≤ ((s.filter (fun n => U < S n)).card : ℝ) := by
    apply (energyContraction s T (fun n => f n-H n)).trans
    rw [← one_mul ((s.filter (fun n => U < S n)).card : ℝ), ← sumInd]
    apply sum_le_sum
    intro n hn
    dsimp only [H]
    by_cases hu : S n ≤ U
    · simp [hu, Nat.not_lt.mpr hu]
    · simp only [hu, if_false, sub_zero, Nat.lt_of_not_ge hu, if_true]
      simpa only [one_pow] using pow_le_pow_left₀ (hf n hn).1 (hf n hn).2 2
  have sp := splitEnergy s (fun n => mean s T (fun n => f n - clip (S n)) (T n))
    (fun n => a (T n)) (fun n => b (T n)) (fun n _ => by
      dsimp only [a,b]; simp only [meanSub]; ring)
  change (∑ n ∈ s,(a (T n))^2) ≤ (∑ n ∈ s, (a (T n) - a ((T n).gcd Q))^2) + ∑ n ∈ s,(d (S n) - clip (S n))^2 at proj
  linarith

end ContentProjection

#print axioms ContentProjection.testMean
#print axioms ContentProjection.energyContraction
#print axioms ContentProjection.projection
#print axioms ContentProjection.cellEnergy
#print axioms ContentProjection.sharedGcd
