module

public import DiscStripSource
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Astra 6.2. An absolute numerical lower bound at the centre of every
strip disc follows from the actual character series and the tail at 2. -/
noncomputable section
namespace ArithmeticDiscCentre
open Complex Finset CharacterPhases
open scoped Classical BigOperators LSeries.notation

theorem tail : (∑'n : ℕ, (1:ℝ)/((n+2:ℕ):ℝ)^2) ≤ 3/4 := by
  have eq := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at eq
  norm_num [sum_range_succ] at eq
  have pi2 : Real.pi^2≤(22/7:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le (Real.pi_lt_d4.le.trans (by norm_num)) 2
  norm_num at pi2
  norm_num only [Nat.cast_add,Nat.cast_ofNat,one_div] at *
  linarith only [eq,pi2]

theorem centre {m : ℕ} (mp : 0<m) (χ : Character m) {s : ℂ} (sr : s.re=2) :
    1/4≤‖LSeries ↗χ s‖ := by
  have sp : 1<s.re := by rw [sr];norm_num
  have conv := (χ.LSeriesSummable_iff mp.ne').mpr sp
  let f := LSeries.term ((χ ·) : ℕ→ℂ) s
  have ft (n : ℕ) : ‖f (n+2)‖≤(1:ℝ)/((n+2:ℕ):ℝ)^2 := by
    rw [show ‖f (n+2)‖=_ from LSeries.norm_term_eq _ _ _,if_neg (by omega),sr,Real.rpow_two]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)
  have summableF : Summable f := conv
  have su : Summable (fun n => ‖f (n+2)‖) := (summable_nat_add_iff (f := fun n => ‖f n‖) 2).mpr summableF.norm
  have sumB := su.tsum_le_tsum ft ((summable_nat_add_iff (f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2) 2).mpr hasSum_zeta_two.summable)
  have small := (norm_tsum_le_tsum_norm su).trans (sumB.trans tail)
  have order := summableF.sum_add_tsum_nat_add 2
  have terms : ∑n∈range 2,f n=1 := by simp [f,sum_range_succ]
  rw [terms] at order
  change 1+_=LSeries ↗χ s at order
  have triangle := norm_sub_le (LSeries ↗χ s) (∑'n,f (n+2))
  rw [show LSeries ↗χ s-(∑'n,f (n+2))=1 by rw [←order];ring,norm_one] at triangle
  linarith only [small,triangle]

end ArithmeticDiscCentre
#print axioms ArithmeticDiscCentre.tail
#print axioms ArithmeticDiscCentre.centre
