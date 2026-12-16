module

public import BitTapeRetry

@[expose] public section

/-! Transfer an affine per-attempt cost to expected physical time. This
only needs the two deadline inequalities and the original attempt law.
The outer machine and its state space may differ from the inner one. -/
noncomputable section
namespace BitTape.Retry
open MeasureTheory BitZFair
open scoped ENNReal
open Watch (ticks)
variable {I Q J R : Type} (M : Machine I Cell Q) (accept : Q → Bool)
    (x : Watch.Inner I Q) (n : ℕ) (D : Machine J Cell R) (z : Watch.Inner J R)
    (a b : ℕ)

structure Affine : Prop where
  win : ∀ w, good M accept x n w → ∀ d, ticks D w z d ≤ a*ticks M w x n+b
  lose : ∀ w, ¬good M accept x n w → ∀ d,
    ticks D w z d ≤ a*ticks M w x n+b+ticks D (nextStream M x n w) z d

variable {M accept x n D z a b}

theorem Affine.pointwise (h : Affine M accept x n D z a b) (d : ℕ) (w : Stream) :
    D.truncated z d w ≤ (a*M.truncated x n w+b) +
      (failure M accept x n).indicator (fun v => D.truncated z d (nextStream M x n v)) w := by
  by_cases e : good M accept x n w
  · rw [Set.indicator_of_notMem (show w∉failure M accept x n from fun ne => ne e),add_zero]
    simpa only [Machine.truncated,Nat.cast_add,Nat.cast_mul] using
      (Nat.cast_le (α:=ℝ≥0∞)).mpr (h.win w e d)
  · rw [Set.indicator_of_mem (show w∈failure M accept x n from e)]
    simpa only [Machine.truncated,Nat.cast_add,Nat.cast_mul] using
      (Nat.cast_le (α:=ℝ≥0∞)).mpr (h.lose w e d)

theorem Affine.deadline (h : Affine M accept x n D z a b) (d : ℕ) :
    D.meanCap z d ≤ a*M.meanCap x n+b+law (failure M accept x n)*D.meanCap z d := by
  have ma := M.truncated_measurable x n
  have mb := D.truncated_measurable z d
  have u := lintegral_mono (μ:=law) (h.pointwise d)
  have fm : Measurable (fun v => a*M.truncated x n v) := measurable_const.mul ma
  have gm : Measurable (fun v => a*M.truncated x n v+b) := fm.add measurable_const
  rw [lintegral_add_left gm,lintegral_add_left fm,lintegral_const_mul _ ma,
    lintegral_const,measure_univ,mul_one,lintegral_indicator (failure_measurable M accept x n),
    fail_charge M accept x n mb] at u
  exact u

theorem Affine.real_deadline (h : Affine M accept x n D z a b) (d : ℕ) :
    success M accept x n * (D.meanCap z d).toReal ≤ a*(M.meanCap x n).toReal+b := by
  have m := M.meanCap_ne_top x n
  have u := D.meanCap_ne_top z d
  have c := measure_ne_top law (failure M accept x n)
  have bound := ENNReal.toReal_mono (by finiteness) (h.deadline d)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_mul,←measureReal_def,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at bound
  have e := split M accept x n
  rw [show success M accept x n = 1-law.real (failure M accept x n) by linarith]
  linarith

theorem Affine.expected_le (h : Affine M accept x n D z a b)
    {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) :
    D.expected z ≤ ENNReal.ofReal ((a*(M.meanCap x n).toReal+b)/q) := by
  rw [Machine.expected_eq]
  apply iSup_le
  intro d
  have le := (mul_le_mul_of_nonneg_right ok ENNReal.toReal_nonneg).trans (h.real_deadline d)
  apply (ENNReal.le_ofReal_iff_toReal_le (D.meanCap_ne_top _ d) (by positivity)).mpr
  exact (le_div_iff₀ pos).mpr (by rw [mul_comm];exact le)

theorem Affine.summary (h : Affine M accept x n D z a b) {q : ℝ}
    (pos : 0<q) (ok : q≤success M accept x n) (p : ℕ) :
    law (D.terminates (z.offset p))=1 ∧ D.expected (z.offset p) ≠ ∞ ∧
      (D.expected (z.offset p)).toReal ≤ (a*(M.meanCap x n).toReal+b)/q := by
  rw [Machine.expected_offset,Machine.terminates_offset]
  have le := h.expected_le pos ok
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top le
  refine ⟨D.terminates_of_expected z finite,finite,?_⟩
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal (by positivity)] at real
  exact real

end BitTape.Retry
#print axioms BitTape.Retry.Affine.summary
