module

public import BitGenusIdealZeta
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! Astra 6.2. Differentiate the real ideal series on the open ray s > 1. -/
noncomputable section
namespace BitGenusIdealZeta
open scoped NumberField
variable (K : Type*) [Field K] [NumberField K]
local notation "Ideals" => {I : Ideal (𝓞 K) // I ≠ ⊥}
abbrev normR (I : Ideals) : ℝ := Ideal.absNorm I.val

private theorem norm_one_le (I : Ideals) : 1 ≤ normR K I := by
  have h := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property)
  exact_mod_cast h

set_option maxHeartbeats 800000 in
theorem hasDerivAt_value {s : ℝ} (hs : 1 < s) :
    HasDerivAt (value K)
      (∑' I : Ideals, -(Real.log (normR K I)) * normR K I ^ (-s)) s := by
  let ε := (s-1)/3
  have ep : 0 < ε := by dsimp [ε]; linarith
  have a : 1 < s-2*ε := by dsimp [ε]; linarith
  have inside : s ∈ Set.Ioi (s-ε) := by exact sub_lt_self _ ep
  let g (I : Ideals) (y : ℝ) := normR K I ^ (-y)
  let g' (I : Ideals) (y : ℝ) := -(Real.log (normR K I)) * normR K I ^ (-y)
  have diff (I : Ideals) (y : ℝ) : HasDerivAt (g I) (g' I y) y := by
    have pos : 0 < normR K I := zero_lt_one.trans_le (norm_one_le K I)
    have e := (((hasDerivAt_id y).neg).const_mul (Real.log (normR K I))).exp
    simpa [g, g', Real.rpow_def_of_pos pos, mul_comm] using e
  have bound (I : Ideals) (y : ℝ) (hy : y ∈ Set.Ioi (s-ε)) :
      ‖g' I y‖ ≤ normR K I ^ (-(s-2*ε)) / ε := by
    let N := normR K I
    have one : 1 ≤ N := norm_one_le K I
    have pos := zero_lt_one.trans_le one
    have lg := Real.log_nonneg one
    change s-ε < y at hy
    change ‖-(Real.log N)*N^(-y)‖ ≤ N^(-(s-2*ε))/ε
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg lg,
      abs_of_nonneg (Real.rpow_nonneg pos.le _)]
    calc
      _ ≤ (N^ε/ε)*N^(-y) :=
        mul_le_mul_of_nonneg_right (Real.log_le_rpow_div pos.le ep) (Real.rpow_nonneg pos.le _)
      _ = N^(ε + -y)/ε := by rw [Real.rpow_add pos]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one (by linarith)) ep.le
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (t := Set.Ioi (s-ε))
    ((summable K a).div_const ε)
    isOpen_Ioi isPreconnected_Ioi (fun I y _ => diff I y) bound inside (summable K hs) inside

theorem deriv_value_nonpos {s : ℝ} (hs : 1 < s) : deriv (value K) s ≤ 0 := by
  rw [(hasDerivAt_value K hs).deriv]
  apply tsum_nonpos
  intro I
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg (norm_one_le K I)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end BitGenusIdealZeta
set_option linter.hashCommand false in
#print axioms BitGenusIdealZeta.hasDerivAt_value
