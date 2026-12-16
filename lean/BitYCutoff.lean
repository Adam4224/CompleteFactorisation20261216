module

public import LatePrivateCutoffs
public import PrintedScheduleCoefficient
public import LateInternalOverhead

@[expose] public section

/-!
Binary budgets at two distinct rational rates. The draw batch is small
enough to be processed with any fixed polynomial factor inside the
instruction budget. These statements concern integer lengths and hold
for all sufficiently large natural inputs.
-/
noncomputable section
namespace BitYCutoff
open Filter Real IntegerInputScales
open LatePrivateCutoffs (baseQ zetaQ units baseValue zetaValue units_limit)
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

def eQ (k : ℕ) : ℚ := 1/(2^k:ℕ)
def pivotQ (k : ℕ) : ℚ :=
  baseQ k + (baseQ k + eQ k) + 3*zetaQ k + 6*baseQ k*(eQ k)^3

/-- Allowance for body instructions. -/
def f (k N : ℕ) : ℕ := units (pivotQ k + eQ k / 2) N

/-- Separate allowance for the input batch. -/
def g (k N : ℕ) : ℕ := units (pivotQ k + eQ k / 4) N

theorem f_pos (k N : ℕ) : 0 < f k N := Nat.pow_pos (by decide)
theorem g_pos (k N : ℕ) : 0 < g k N := Nat.pow_pos (by decide)

theorem e_pos (k : ℕ) : 0 < epsilon k := by unfold epsilon; positivity

theorem e_value (k : ℕ) : (eQ k:ℝ) = epsilon k := by
  simp only [eQ,epsilon,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]

theorem pivot_value (k : ℕ) : (pivotQ k:ℝ) = pivot k := by
  unfold pivotQ pivot LateAuxiliarySchedule.charge LateAuxiliarySchedule.du
  push_cast
  rw [baseValue,zetaValue,e_value]
  ring

variable {k : ℕ}

theorem pivot_nonneg (late : 15 ≤ k) : 0 ≤ pivot k :=
  (PrintedScheduleCoefficient.upper k (by omega)).1

theorem f_limit (late : 15 ≤ k) :
    Tendsto (fun N => log (f k N:ℝ) / H N) atTop (𝓝 (pivot k + epsilon k/2)) := by
  have val : ((pivotQ k + eQ k / 2:ℚ):ℝ) = pivot k + epsilon k/2 := by
    push_cast
    rw [pivot_value,e_value]
  rw [←val]
  apply units_limit
  rw [val]
  exact add_pos_of_nonneg_of_pos (pivot_nonneg late)
    (half_pos (e_pos k))

theorem g_limit (late : 15 ≤ k) :
    Tendsto (fun N => log (g k N:ℝ) / H N) atTop (𝓝 (pivot k + epsilon k/4)) := by
  have val : ((pivotQ k + eQ k / 4:ℚ):ℝ) = pivot k + epsilon k/4 := by
    push_cast
    rw [pivot_value,e_value]
  rw [←val]
  apply units_limit
  rw [val]
  exact add_pos_of_nonneg_of_pos (pivot_nonneg late)
    (div_pos (e_pos k) (by norm_num))

theorem lower {a : ℕ → ℕ} (pos : ∀ N, 0 < a N) {x y : ℝ}
    (lim : Tendsto (fun N => log (a N:ℝ) / H N) atTop (𝓝 y)) (gap : x < y) :
    ∀ᶠ N : ℕ in atTop, exp (x*H N) ≤ (a N:ℝ) := by
  filter_upwards [lim.eventually (lt_mem_nhds gap), timeTop.eventually_gt_atTop 0]
    with N ha hp
  apply (log_le_log_iff (exp_pos _) (Nat.cast_pos.mpr (pos N))).mp
  rw [log_exp]
  exact ((lt_div_iff₀ hp).mp ha).le

theorem upper {a : ℕ → ℕ} (pos : ∀ N, 0 < a N) {x y : ℝ}
    (lim : Tendsto (fun N => log (a N:ℝ) / H N) atTop (𝓝 x)) (gap : x < y) :
    ∀ᶠ N : ℕ in atTop, (a N:ℝ) ≤ exp (y*H N) := by
  filter_upwards [lim.eventually (gt_mem_nhds gap), timeTop.eventually_gt_atTop 0]
    with N ha hp
  apply (log_le_log_iff (Nat.cast_pos.mpr (pos N)) (exp_pos _)).mp
  rw [log_exp]
  exact ((div_lt_iff₀ hp).mp ha).le

theorem fits (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop, exp ((pivot k + epsilon k/4)*H N) ≤ (f k N:ℝ) :=
  lower (f_pos k) (f_limit late) (by linarith only [e_pos k])

theorem exp_le_input (c : ℝ) : ∀ᶠ N : ℕ in atTop, exp (c*H N) ≤ (N:ℝ) := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp Dtop).eventually_ge_atTop c,
    geometry, timeTop.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)]
    with N hc d hp np
  apply (log_le_log_iff (exp_pos _) (Nat.cast_pos.mpr np)).mp
  rw [log_exp]
  calc
    _ ≤ (D N)^(2/3:ℝ)*H N := mul_le_mul_of_nonneg_right hc hp.le
    _ = log (N:ℝ) := by
      rw [H,←mul_assoc,←Real.rpow_add (zero_lt_one.trans_le d.1),
        show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one,D,
        div_mul_cancel₀ _ (zero_lt_one.trans_le d.2.1).ne']

theorem le_input (late : 15 ≤ k) : ∀ᶠ N : ℕ in atTop, f k N ≤ N := by
  filter_upwards [upper (f_pos k) (f_limit late)
    (show pivot k + epsilon k/2 < pivot k + epsilon k by linarith only [e_pos k]),
    exp_le_input (pivot k + epsilon k)] with N h₁ h₂
  exact Nat.cast_le.mp (h₁.trans h₂)

/-- A fixed polynomial and an added unit can be charged within any
strict increase of the exponent. -/
theorem poly_upper {a : ℕ → ℕ} (pos : ∀ N, 0 < a N) {x y : ℝ}
    (lim : Tendsto (fun N => log (a N:ℝ) / H N) atTop (𝓝 x))
    (gap : x < y) (A m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((A * (1+N.size)^m * (1+a N) : ℕ):ℝ) ≤ exp (y*H N) := by
  let δ := (y-x)/2
  have hp : 0 < δ := half_pos (sub_pos.mpr gap)
  filter_upwards [upper pos lim (lt_add_of_pos_right _ hp),
    LateInternalOverhead.polynomial δ (2*A+1) hp (by positivity) m] with N ha hpoly
  have h1 : (1:ℝ) ≤ a N := Nat.one_le_cast.mpr (pos N)
  push_cast
  calc
    _ ≤ (A:ℝ) * (1+N.size)^m * (2 * exp ((x+δ)*H N)) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha,h1]) (by positivity)
    _ = (2*A) * ((N.size:ℝ)+1)^m * exp ((x+δ)*H N) := by ring
    _ ≤ (2*A+1) * ((N.size:ℝ)+1)^m * exp ((x+δ)*H N) := by gcongr; linarith
    _ ≤ exp (δ*H N) * exp ((x+δ)*H N) := mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; dsimp only [δ]; ring

theorem batch_fits (late : 15 ≤ k) (A m : ℕ) :
    ∀ᶠ N : ℕ in atTop, A * (1+N.size)^m * (1+g k N) ≤ f k N := by
  let c := pivot k + 3*epsilon k/8
  have small : pivot k + epsilon k/4 < c := by dsimp only [c]; linarith only [e_pos k]
  have big : c < pivot k + epsilon k/2 := by dsimp only [c]; linarith only [e_pos k]
  filter_upwards [poly_upper (g_pos k) (g_limit late) small A m,
    lower (f_pos k) (f_limit late) big] with N h₁ h₂
  exact Nat.cast_le.mp (h₁.trans h₂)

theorem f_price (late : 15 ≤ k) (A m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((A * (1+N.size)^m * (1+f k N) : ℕ):ℝ) ≤ exp ((pivot k + epsilon k)*H N) :=
  poly_upper (f_pos k) (f_limit late) (by linarith only [e_pos k]) A m

end BitYCutoff

set_option linter.hashCommand false in
#print axioms BitYCutoff.batch_fits
set_option linter.hashCommand false in
#print axioms BitYCutoff.le_input
