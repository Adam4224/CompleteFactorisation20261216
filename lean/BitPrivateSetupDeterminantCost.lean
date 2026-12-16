module

public import BitIntegerProbeCursor
public import NativeProbeDeterminantHeight
public import LateAuxiliarySchedule

@[expose] public section

/-! The cached integer determinant uses factorially many arithmetic
blocks at a dimension on the input's field-degree scale. -/
namespace BitPrivateSetupDeterminantCost

open Filter Real IntegerInputScales
open scoped Topology
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

def blocks : ℕ → ℕ
  | 0 => 1
  | j+1 => 1+(j+1)*(7+blocks j)

theorem blocks_le (j : ℕ) : blocks j ≤ 9*(j+1).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    have row := Nat.mul_le_mul_left (j+1) (Nat.add_le_add_left ih 7)
    have f := Nat.self_le_factorial (j+1)
    have room : 1+(j+1)*7 ≤ 9*(j+1).factorial := by omega
    calc
      _ ≤ 1+(j+1)*(7+9*(j+1).factorial) := Nat.add_le_add_left row 1
      _ = (1+(j+1)*7)+(j+1)*(9*(j+1).factorial) := by ring
      _ ≤ 9*(j+1).factorial+(j+1)*(9*(j+1).factorial) := Nat.add_le_add_right room _
      _ = _ := by
        rw [show (j+1+1).factorial = (j+1+1)*(j+1).factorial from Nat.factorial_succ (j+1)]
        ring

theorem child_values {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ B) (rows cols : Fin d → Fin n) :
    (BitIntegerProbeCursor.determinant d (A.submatrix rows cols)).natAbs ≤ d.factorial*B^d := by
  rw [BitIntegerProbeCursor.determinant_value]
  simpa only [Fintype.card_fin] using
    NativeProbeDeterminantHeight.determinant_height (A.submatrix rows cols) B (fun i j => h (rows i) (cols j))

private theorem log_D_le_lam {N : ℕ} (p : 1 ≤ D N) (l : 1 ≤ lam N) : log (D N) ≤ lam N := by
  have lp : 0 < lam N := zero_lt_one.trans_le l
  have ln : 0 < log (N:ℝ) := by
    have eq : log (N:ℝ) = D N*lam N := (div_mul_cancel₀ _ lp.ne').symm
    rw [eq]
    exact mul_pos (zero_lt_one.trans_le p) lp
  rw [D, log_div ln.ne' lp.ne']
  exact sub_le_self _ (log_nonneg l)

theorem factorial_scale (δ : ℝ) (δp : 0 < δ) (δmax : δ ≤ 3/2) :
    ∀ᶠ N : ℕ in atTop,
      (((2*ActualFieldDegree.degree δ N+1).factorial : ℕ):ℝ) ≤ exp ((13/10:ℝ)*H N) := by
  let v := fun N => (D N)^(1/3:ℝ)
  have vTop : Tendsto v atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have small := (ActualFieldDegree.scale δp).1.eventually (gt_mem_nhds (by linarith only [δmax] : δ < 8/5))
  filter_upwards [small,vTop.eventually_ge_atTop 5,geometry,lamTop.eventually_ge_atTop 64]
    with N dlim five geo ln
  let d := ActualFieldDegree.degree δ N
  let r := 2*d+1
  have vpos : 0<v N := by linarith only [five]
  have dup : (d:ℝ) ≤ (8/5:ℝ)*v N := ((div_lt_iff₀ vpos).mp dlim).le
  have rpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by dsimp only [r]; omega)
  have rup : (r:ℝ) ≤ (17/5:ℝ)*v N := by
    dsimp only [r]
    push_cast
    linarith only [dup,five]
  have lgr := log_le_log rpos rup
  have price : log (17/5:ℝ) ≤ lam N/24 := by
    have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17/5)
    linarith only [ln,l]
  have lp : log (r:ℝ) ≤ (3/8:ℝ)*lam N := by
    rw [log_mul (by norm_num) vpos.ne'] at lgr
    dsimp only [v] at lgr
    rw [log_rpow (zero_lt_one.trans_le geo.1)] at lgr
    linarith only [lgr,price,log_D_le_lam geo.1 geo.2.1]
  have fd : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have facpos : 0<(r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  apply (log_le_iff_le_exp facpos).mp
  have cost := log_le_log facpos fd
  rw [log_pow] at cost
  calc
    _ ≤ (r:ℝ)*log (r:ℝ) := cost
    _ ≤ ((17/5:ℝ)*v N)*((3/8:ℝ)*lam N) :=
      mul_le_mul rup lp (log_nonneg (by exact_mod_cast (show 1≤r by dsimp only [r]; omega))) (by positivity)
    _ = (51/40:ℝ)*H N := by simp only [v,H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold H; positivity)

end BitPrivateSetupDeterminantCost

set_option linter.hashCommand false in
#print axioms BitPrivateSetupDeterminantCost.factorial_scale
