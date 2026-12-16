module

public import BitGenusTwistCounts

@[expose] public section

/-! Uniqueness from Abel counts at successive quadratic extensions.
An error in the putative first trace grows faster than field size under
squaring, whereas both counts stay bounded by a constant times that size. -/
noncomputable section
namespace BitGenusTraceDynamics
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

structure Bounds (q r s : ℝ) : Prop where
  large : 8100 ≤ q
  left : r^2 ≤ 4*q
  right : s^2 ≤ 4*q

def order (q r s : ℝ) := (q+1-r)*(q+1-s)
def next (q r : ℝ) := r^2 - 2*q
def expected (q r s : ℝ) := q+1-r-s

variable {q r s x t y : ℝ}

theorem Bounds.double (h : Bounds q r s) : Bounds (q^2) (next q r) (next q s) := by
  have m (z : ℝ) (b : z^2 ≤ 4*q) : (next q z)^2 ≤ 4*q^2 := by
    unfold next
    nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr b)]
  exact ⟨by nlinarith [h.large],m _ h.left,m _ h.right⟩

theorem small (l : 8100 ≤ q) (b : r^2 ≤ 4*q) : -q/40 ≤ r ∧ r ≤ q/40 := by
  constructor <;> nlinarith

theorem Bounds.size (h : Bounds q r s) :
    9*q^2/10 ≤ order q r s ∧ order q r s ≤ 11*q^2/10 := by
  have l := h.large
  have a := small l h.left
  have b := small l h.right
  unfold order
  have lo := mul_le_mul (show 39*q/40 ≤ q+1-r by linarith)
    (show 39*q/40 ≤ q+1-s by linarith) (by linarith) (by linarith)
  have hi := mul_le_mul (show q+1-r ≤ 26*q/25 by linarith)
    (show q+1-s ≤ 26*q/25 by linarith) (by linarith) (by linarith)
  constructor <;> nlinarith only [lo,hi,sq_nonneg q]

theorem Bounds.negative (h : Bounds q r s) : Bounds q (-r) (-s) :=
  ⟨h.large,by simpa using h.left,by simpa using h.right⟩

theorem Bounds.point (h : Bounds q r s) :
    9*q/10 ≤ expected q r s ∧ expected q r s ≤ 11*q/10 := by
  unfold expected
  have l := h.large
  have a := small l h.left
  have b := small l h.right
  constructor <;> linarith

structure Abel (q r s x t y : ℝ) : Prop where
  x0 : 0 ≤ x
  t0 : 0 ≤ t
  y0 : 0 ≤ y
  plus : x^2 + y + 2 = 2 * order q r s + (x+t)
  minus : t^2 + y + 2 = 2 * order q (-r) (-s) + (t+x)

theorem cap (h : Bounds q r s) (e : Abel q r s x t y) : x ≤ 8*q/5 := by
  have l := h.large
  by_cases ht : t ≤ x
  · by_contra! big
    nlinarith only [l,e.y0,e.plus,h.size.2,ht,big,
      mul_pos (sub_pos.mpr big) (show 0 < x + 8*q/5 - 2 by linarith)]
  · push Not at ht
    by_contra! big
    nlinarith only [l,e.y0,e.minus,h.negative.size.2,ht,big,
      mul_pos (sub_pos.mpr (big.trans ht)) (show 0 < t + 8*q/5 - 2 by linarith)]

theorem grow (h : Bounds q r s) (e : Abel q r s x t y) (cy : y ≤ 8*q^2/5) :
    5/4 * q * |x - expected q r s| ≤ |y - expected (q^2) (next q r) (next q s)| := by
  let X := expected q r s
  let T := expected q (-r) (-s)
  let Y := expected (q^2) (next q r) (next q s)
  have l := h.large
  have up := cap h e
  have lo : 2*q/5 ≤ x := by
    by_contra! b
    nlinarith only [l,e.x0,e.t0,e.plus,h.size.1,cy,
      mul_pos (sub_pos.mpr b) (show 0 < 2*q/5 + x by linarith [e.x0])]
  have xp : 9*q/10 ≤ X := h.point.1
  have xc : X ≤ 11*q/10 := h.point.2
  have tp : 9*q/10 ≤ T := h.negative.point.1
  have plus : X^2 + Y + 2 = 2 * order q r s + (X+T) := by
    unfold X Y T expected next order; ring
  have minus : T^2 + Y + 2 = 2 * order q (-r) (-s) + (T+X) := by
    unfold X Y T expected next order; ring
  have diff : (t-T)*(t+T) = (x-X)*(x+X) := by
    linear_combination e.minus - e.plus - minus + plus
  have ab := congrArg abs diff
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ t+T by linarith [e.t0]),
    abs_of_nonneg (show 0 ≤ x+X by linarith)] at ab
  have dt : |t-T| ≤ 4 * |x-X| := by
    apply le_of_mul_le_mul_right _ (show 0 < t+T by linarith [e.t0])
    rw [ab]
    nlinarith only [mul_le_mul_of_nonneg_left (show x+X ≤ 4*(t+T) by linarith [e.t0]) (abs_nonneg (x-X))]
  have err : (x-X)*(x+X-1) = (t-T) - (y-Y) := by linear_combination e.plus - plus
  have tri := abs_sub (t-T) (y-Y)
  rw [← err,abs_mul,abs_of_nonneg (show 0 ≤ x+X-1 by linarith)] at tri
  change 5/4*q*|x-X| ≤ |y-Y|
  nlinarith only [tri,dt,mul_le_mul_of_nonneg_left
    (show 5/4*q+4 ≤ x+X-1 by linarith) (abs_nonneg (x-X))]

theorem unique (P : ℕ → ℝ → ℝ → ℝ → Prop) (X T : ℕ → ℝ)
    (step : ∀ {n q r s}, P n q r s → P (n+n) (q^2) (next q r) (next q s))
    (size : ∀ {n q r s}, P n q r s → Bounds q r s)
    (counts : ∀ {n q r s}, P n q r s → Abel q r s (X n) (T n) (X (n+n)))
    {n : ℕ} (start : P n q r s) : X n = expected q r s := by
  have bound (k : ℕ) : ∀ {m Q A B}, P m Q A B →
      (5/4:ℝ)^k * |X m - expected Q A B| ≤ 2*Q := by
    induction k with
    | zero =>
      intro m Q A B h
      have l := (size h).large
      have x0 := (counts h).x0
      have ub := cap (size h) (counts h)
      have ab := (size h).point
      rw [pow_zero,one_mul,abs_le]
      constructor <;> linarith
    | succ k ih =>
      intro m Q A B h
      have l := (size h).large
      have g := grow (size h) (counts h) (cap (size (step h)) (counts (step h)))
      have e := (mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ (5/4:ℝ)^k)).trans (ih (step h))
      apply le_of_mul_le_mul_right _ (show 0 < Q by linarith)
      rw [pow_succ]
      convert e using 1 <;> ring
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*q/|X n - expected q r s|) (by norm_num : (1:ℝ) < 5/4)
  exact (not_lt_of_ge (bound k start)) ((div_lt_iff₀ pos).mp hk)

end BitGenusTraceDynamics
set_option linter.hashCommand false in
#print axioms BitGenusTraceDynamics.unique
