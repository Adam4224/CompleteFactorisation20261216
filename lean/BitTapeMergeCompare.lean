module

public import BitTapeMergeCore

@[expose] public section

/-! The state after inspecting all bits above position d compares
the two quotients by 2^d. This handles width zero without a special
control state. -/
namespace BitTape.Merge
set_option autoImplicit false
set_option maxRecDepth 4096
variable {e x a b o y : List Cell}

def order (i j : ℕ) : Order :=
  if i<j then .lower else if j<i then .higher else .same

theorem quotient (i d : ℕ) :
    i / 2^d = 2 * (i / 2^(d+1)) + (i.testBit d).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq,pow_succ,← Nat.div_div_eq_div_mul]
  by_cases h : i / 2^d % 2 = 1
  · rw [decide_eq_true h]; change _ = _ + 1; omega
  · rw [decide_eq_false h]; change _ = _ + 0; omega

theorem advance_order (i j d : ℕ) :
    advance (order (i / 2^(d+1)) (j / 2^(d+1))) (i.testBit d) (j.testBit d) =
      order (i / 2^d) (j / 2^d) := by
  rw [quotient i d,quotient j d]
  cases i.testBit d <;> cases j.testBit d <;>
    simp only [Bool.toNat_true,Bool.toNat_false,order] <;>
    split_ifs <;> first | rfl | omega

def key (i w : ℕ) := bits (high i w)
def head (i w : ℕ) := .mark :: (key i w ++ [Cell.sep])

theorem key_succ (i d : ℕ) : key i (d+1) = Cell.bit (i.testBit d) :: key i d := by
  simp [key,bits,high_succ]

@[simp] theorem key_length (i w : ℕ) : (key i w).length = w := by
  simp [key,bits,high,low]

@[simp] theorem head_length (i w : ℕ) : (head i w).length = w+2 := by
  simp [head]

theorem scan_run (i j w : ℕ) (e x a b o y : List Cell) :
    Runs rule (.scan (order (i / 2^w) (j / 2^w)))
      (bank (key i w ++ .sep::e) (key j w ++ .sep::x) a b o y)
      (route (order i j))
      (bank e x (.sep :: ((key i w).reverse ++ a)) (.sep :: ((key j w).reverse ++ b)) o y)
      (w+1) := by
  induction w generalizing a b with
  | zero =>
    simp only [pow_zero,Nat.div_one]
    exact .one rfl (by intro c; cases c <;> rfl)
  | succ w ih =>
    rw [key_succ,key_succ]
    have h := ih (.bit (i.testBit w)::a) (.bit (j.testBit w)::b)
    rw [←advance_order] at h
    simp only [List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem compare_run {i j w : ℕ} (hi : i<2^w) (hj : j<2^w) (e x a b o y : List Cell) :
    Runs rule .start (bank (head i w ++ e) (head j w ++ x) a b o y)
      (route (order i j))
      (bank e x ((head i w).reverse ++ a) ((head j w).reverse ++ b) o y)
      (w+2) := by
  have h := scan_run i j w e x (.mark::a) (.mark::b) o y
  rw [Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj] at h
  simp only [head,List.reverse_cons,List.reverse_append,
    List.append_assoc,List.cons_append]
  exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

end BitTape.Merge
#print axioms BitTape.Merge.compare_run
