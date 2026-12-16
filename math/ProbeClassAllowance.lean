module

public import ProbeClassCount
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Astra 6.2. Harmonic summation and the strict integer allowance used
for the printed number of supported square classes. -/

noncomputable section
namespace ProbeClassAllowance
open Finset
open scoped BigOperators NumberField

def tupleCount : ℕ → ℕ → ℕ
  | 0, X => if X = 0 then 0 else 1
  | d+1, X => ∑ i ∈ range X, tupleCount d (X / (i+1))

theorem tupleCount_one (X : ℕ) : tupleCount 1 X = X := by
  change (∑ i ∈ range X, if X / (i+1) = 0 then 0 else 1) = X
  calc
    _ = ∑ _ ∈ range X, 1 := by
      apply sum_congr rfl
      intro i hi
      rw [if_neg (Nat.div_pos (mem_range.mp hi) (Nat.succ_pos i)).ne']
    _ = _ := by simp

theorem harmonic_tuple_bound (d X : ℕ) (hX : 0 < X) :
    (tupleCount (d+1) X : ℝ) ≤ X * (1+Real.log X)^d := by
  induction d generalizing X with
  | zero => rw [tupleCount_one, pow_zero, mul_one]
  | succ d ih =>
    have xpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
    have wpos : 0 ≤ (1 + Real.log (X : ℝ)) := by
      have h := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast Nat.succ_le_iff.mpr hX)
      linarith
    have harmonic' : (∑ i ∈ range X, ((i+1 : ℕ) : ℝ)⁻¹) ≤ 1 + Real.log X := by
      simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log X
    have hterm (i) (hi : i ∈ range X) :
        (tupleCount (d+1) (X/(i+1)) : ℝ) ≤
          ((X : ℝ) * (1+Real.log X)^d) * ((i+1 : ℕ) : ℝ)⁻¹ := by
      have hq : 0 < X/(i+1) := Nat.div_pos (mem_range.mp hi) (Nat.succ_pos i)
      have qpos : (0 : ℝ) < ((X/(i+1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq
      have qone : (1 : ℝ) ≤ ((X/(i+1) : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hq
      have qX : ((X/(i+1) : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X (i+1)
      have hlog := Real.log_le_log qpos qX
      calc
        _ ≤ ((X/(i+1) : ℕ) : ℝ) * (1+Real.log ((X/(i+1) : ℕ) : ℝ))^d := ih _ hq
        _ ≤ ((X : ℝ) / ((i+1 : ℕ) : ℝ)) * (1+Real.log X)^d :=
          mul_le_mul Nat.cast_div_le (pow_le_pow_left₀ (by linarith [Real.log_nonneg qone])
            (add_le_add_right hlog 1) d) (by positivity) (by positivity)
        _ = _ := by rw [div_eq_mul_inv]; ring
    rw [tupleCount, Nat.cast_sum]
    calc
      _ ≤ ∑ i ∈ range X, ((X : ℝ) * (1+Real.log X)^d) * ((i+1 : ℕ) : ℝ)⁻¹ :=
        sum_le_sum hterm
      _ ≤ ((X : ℝ) * (1+Real.log X)^d) * (1+Real.log X) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left harmonic' (mul_nonneg xpos.le (pow_nonneg wpos _))
      _ = _ := by rw [pow_succ, mul_assoc]

def bits (X : ℕ) : ℕ := Nat.log 2 X + 1

theorem log_lt_bits (X : ℕ) (hX : 0 < X) : Real.log X < (bits X : ℝ) := by
  have lt : (X : ℝ) < (2 : ℝ) ^ bits X := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have lp := Real.log_lt_log (Nat.cast_pos.mpr hX) lt
  rw [Real.log_pow] at lp
  have l2 := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)
  have pos : 0 < (bits X : ℝ) := by unfold bits; positivity
  exact lp.trans ((mul_lt_mul_of_pos_left (show Real.log 2 < 1 by linarith) pos).trans_le (by simp))

theorem tuple_count_lt_printed (d X : ℕ) (hd : 0 < d) (hX : 0 < X) :
    (tupleCount (d+1) X : ℝ) < X*((1+bits X : ℕ) : ℝ)^d := by
  apply (harmonic_tuple_bound d X hX).trans_lt
  rw [Nat.cast_add, Nat.cast_one]
  have lx := log_lt_bits X hX
  have xone : (1 : ℝ) ≤ X := by exact_mod_cast Nat.succ_le_iff.mpr hX
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (add_lt_add_right lx 1) (by linarith [Real.log_nonneg xone]) hd.ne')
    (Nat.cast_pos.mpr hX)

variable {K : Type*} [Field K] [NumberField K]

/-- The exact remaining numerical input is the count of small integral
ideals by their rational norm-factorization tuples. -/
theorem printed_allowance (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) [Finite S]
    (d D X : ℕ) (hd : 2 ≤ d) (hX : 0 < X)
    (rank : NumberField.Units.rank K+1 ≤ d) (support : 2^Nat.card S ≤ D^d)
    (ideals : NumberField.classNumber K ≤ tupleCount d X) :
    Nat.card (@IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _ S 2) ≤
      2^d * D^d * X * (1+bits X)^(d-1) := by
  have powBound : (2 : ℕ)^Nat.card S * 2^(NumberField.Units.rank K+1) ≤ 2^d * D^d := by
    rw [Nat.mul_comm (2^d) (D^d)]
    exact Nat.mul_le_mul support (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) rank)
  have td : tupleCount d X ≤ X * (1+bits X)^(d-1) := by
    have pos : 0 < d-1 := by omega
    have h := (tuple_count_lt_printed (d-1) X pos hX).le
    have eq : d-1+1 = d := by omega
    rw [eq] at h
    exact_mod_cast h
  calc
    _ ≤ 2^(Nat.card S+NumberField.Units.rank K+1) * NumberField.classNumber K :=
      ProbeClassCount.supported_card_bound S
    _ ≤ (2^d*D^d)*(X*(1+bits X)^(d-1)) := by
      rw [Nat.add_assoc, pow_add]
      exact Nat.mul_le_mul powBound (ideals.trans td)
    _ = _ := by simp only [mul_assoc]

end ProbeClassAllowance

#print axioms ProbeClassAllowance.harmonic_tuple_bound
#print axioms ProbeClassAllowance.printed_allowance
