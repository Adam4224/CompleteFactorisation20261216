module

public import NativeJointRoutedBound

@[expose] public section

/-! Astra 6.2. Finite combination with the top-window scalar tolerance. -/
noncomputable section
namespace NativeJointRoutedWide
open Real
open NativeJointRoutedBound (resFail)
open scoped Classical

def bad (c x : ℝ) : ℝ := if c/6 < |x| then 1 else 0

theorem combine {c a W S U R Z : ℝ} (c0 : 0≤c) (a2 : a≤2) (decode : Z=U+R)
    (geometry : |S-W|≤W/256) :
    bad c (Z-c*a) ≤ (if c/20 < |W-c*a| then (1:ℝ) else 0)+
      (if S/32 < |U-S| then (1:ℝ) else 0)+resFail c R := by
  unfold bad resFail
  by_cases observed : c/6 < |Z-c*a|
  · rw [if_pos observed]
    by_cases rational : c/20 < |W-c*a|
    · rw [if_pos rational]
      split <;> split <;> norm_num
    by_cases scalar : S/32 < |U-S|
    · rw [if_neg rational,if_pos scalar]
      split <;> norm_num
    by_cases residue : c/128 < |R|
    · simp only [if_neg rational,if_neg scalar,if_pos residue,zero_add,le_refl]
    exfalso
    have w : W≤(41/20:ℝ)*c := by
      have x := (le_abs_self (W-c*a)).trans (le_of_not_gt rational)
      have y := mul_le_mul_of_nonneg_left a2 c0
      linarith only [x,y]
    have s : S≤(257/256:ℝ)*W := by
      have x := (le_abs_self (S-W)).trans geometry
      linarith only [x]
    have ws := s.trans (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ)≤257/256))
    have tri : |Z-c*a|≤|R|+|U-S|+|S-W|+|W-c*a| := by
      rw [show Z-c*a=((R+(U-S))+(S-W))+(W-c*a) by rw [decode];ring]
      exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    have ss := div_le_div_of_nonneg_right ws (by norm_num : (0:ℝ)≤32)
    have sg := div_le_div_of_nonneg_right w (by norm_num : (0:ℝ)≤256)
    have bound := add_le_add (add_le_add (add_le_add (le_of_not_gt residue)
      ((le_of_not_gt scalar).trans ss)) (geometry.trans sg)) (le_of_not_gt rational)
    have cst : (1/128:ℝ)+(257/256)*(41/20)/32+(41/20)/256+1/20≤1/6 := by norm_num
    have paid : c/128+((257/256:ℝ)*((41/20:ℝ)*c))/32+((41/20:ℝ)*c)/256+c/20 ≤ c/6 := by
      have i := mul_le_mul_of_nonneg_right cst c0
      convert i using 1 <;> ring
    exact False.elim (not_le_of_gt observed (tri.trans (bound.trans paid)))
  · rw [if_neg observed]
    split <;> split <;> split <;> norm_num

end NativeJointRoutedWide
