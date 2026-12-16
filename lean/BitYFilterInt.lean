module

public import BitYArithmeticIntDiv
public import BitYPrePrimitives

@[expose] public section

/-! Visit prices for the emitted signed comparisons. -/
namespace BitYFilter
open BitXCode BitYCost
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
variable {x y ρ body u v z : T} {m n : ℤ} {i j k : ℕ}

theorem binary_run (a : Within x ρ u i) (b : Within y ρ v j)
    (f : ∀ cap, Within body (PairFrame body cap u v) z k) :
    Within (((binary body).app x).app y) ρ z (i+j+k+13) := by
  obtain ⟨_,ha,h⟩ := a
  obtain ⟨_,hb,l⟩ := b
  exact Within.mono (BitYArithmetic.two_counted f h l) (by omega)

theorem sub (a : Within x ρ (integer m) i) (b : Within y ρ (integer n) j) :
    Within ((intSubCode.app x).app y) ρ (integer (m-n)) (i+j+136*(m.natAbs.size+n.natAbs.size)+168) := by
  obtain ⟨_,ha,h⟩ := a
  obtain ⟨_,hb,l⟩ := b
  exact Within.mono (BitYArithmetic.intSub_counted h l) (by omega)

theorem diff_size (m n : ℤ) : (m-n).natAbs.size ≤ max m.natAbs.size n.natAbs.size + 1 :=
  (Nat.size_le_size (Int.natAbs_sub_le m n)).trans (BitYArithmetic.size_add _ _)

theorem abs_run (a : Within x ρ (integer m) i) :
    Within (absCode.app x) ρ (num m.natAbs) (i+15*m.natAbs.size+15) := by
  obtain ⟨_,ha,h⟩ := a
  exact Within.mono (BitYArithmetic.abs_counted h) (by omega)

theorem neg (a : Within x ρ (integer m) i) :
    Within (intNegCode.app x) ρ (integer (-m)) (i+15*m.natAbs.size+24) := by
  obtain ⟨_,ha,h⟩ := a
  exact Within.mono (BitYArithmetic.intNeg_counted h) (by omega)

theorem sign (a : Within x ρ (integer m) i) :
    Within x.fst ρ (.bit (decide (m<0))) (i+1) := by
  cases m with
  | ofNat n =>
    rw [decide_eq_false (show ¬Int.ofNat n<0 from not_lt_of_ge (Int.natCast_nonneg n))]
    exact a.left
  | negSucc n =>
    rw [decide_eq_true (Int.negSucc_lt_zero n)]
    exact a.left

theorem zero {p : ℕ} (h : Within x ρ (num p) i) :
    Within (zeroCode.app x) ρ (.bit (decide (p=0))) (i+7) := by
  cases p with
  | zero => exact (Within.app .lam h (Within.arg.no .literal)).mono (by omega)
  | succ p =>
    rw [decide_eq_false (Nat.succ_ne_zero p)]
    exact (Within.app .lam h (Within.arg.positive (Nat.succ_pos p) .literal)).mono (by omega)

def cmpFee (m n : ℤ) := 160*(m.natAbs.size+n.natAbs.size)+300

theorem lt_run (a : Within x ρ (integer m) i) (b : Within y ρ (integer n) j) :
    Within ((intLtCode.app x).app y) ρ (.bit (decide (m<n))) (i+j+cmpFee m n+13) := by
  apply binary_run (body:=intLtBody) a b
  intro cap
  have h : Within T.arg (SignedFrame intLtBody cap m n) (.pair (integer m) (integer n)) 2 := .arg
  rw [show decide (m<n)=decide (m-n<0) by apply decide_eq_decide.mpr; omega]
  exact (sign (sub h.left h.right)).mono (by unfold cmpFee; omega)

theorem le_run (a : Within x ρ (integer m) i) (b : Within y ρ (integer n) j) :
    Within ((intLeCode.app x).app y) ρ (.bit (decide (m ≤ n))) (i+j+cmpFee m n+13) := by
  apply binary_run (body:=intLeBody) a b
  intro cap
  have h : Within T.arg (SignedFrame intLeBody cap m n) (.pair (integer m) (integer n)) 2 := .arg
  have c := sign (sub h.right h.left)
  by_cases l : m ≤ n
  · rw [decide_eq_true l]
    rw [decide_eq_false (by omega : ¬n-m<0)] at c
    exact (c.no .literal).mono (by unfold cmpFee; omega)
  · rw [decide_eq_false l]
    rw [decide_eq_true (by omega : n-m<0)] at c
    exact (c.yes .literal).mono (by unfold cmpFee; omega)

theorem eq_run (a : Within x ρ (integer m) i) (b : Within y ρ (integer n) j) :
    Within ((intEqCode.app x).app y) ρ (.bit (decide (m=n))) (i+j+cmpFee m n+13) := by
  apply binary_run (body:=intEqBody) a b
  intro cap
  have h : Within T.arg (SignedFrame intEqBody cap m n) (.pair (integer m) (integer n)) 2 := .arg
  rw [show decide (m=n)=decide ((m-n).natAbs=0) by apply decide_eq_decide.mpr; omega]
  have s := diff_size m n
  exact (zero (abs_run (sub h.left h.right))).mono (by unfold cmpFee; omega)
end BitYFilter
#print axioms BitYFilter.eq_run
