module

public import BitXCodeJacobiOdd

@[expose] public section

/-! Signed Jacobi symbol, including even, zero and unit moduli. No
prime-factor enumeration. Each denominator-stripping recursion removes
one binary digit. The remaining odd loop has the size decrease proved in
BitXCodeJacobiOdd and uses binary remainders and small-residue tests. -/
namespace BitXCode
set_option autoImplicit false
namespace Jacobi

theorem strip (a : ℤ) {n : ℕ} (pos : 0 < n) (even : n%2=0) :
    jacobiSym a n = if a.natAbs%2=1 then jacobiSym a (n/2) else 0 := by
  have half : n/2 ≠ 0 := by omega
  have eq : jacobiSym a n = jacobiSym a 2 * jacobiSym a (n/2) := by
    rw [← jacobiSym.mul_right' a (by decide) half,show 2 * (n/2) = n by omega]
  rw [eq,jacobiSym.mod_left a 2,Nat.cast_ofNat]
  by_cases odd : a.natAbs % 2 = 1
  · rw [ite_eq_left odd,show a % 2 = 1 by omega,jacobiSym.one_left,one_mul]
  · rw [ite_eq_right odd,show a % 2 = 0 by omega,jacobiSym.zero_left (by decide),zero_mul]

abbrev Input (body ρ : T) (a : ℤ) (n : ℕ) : T :=
  .pair (.pair (integer a) (num n)) (.pair body ρ)

def main : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let one := T.literal (integer 1)
  let recur := T.app .self (.mk x (.snd y))
  let even := T.branch (.fst (.app absCode x)) (.literal (integer 0)) recur
  let rem := T.app (.app intModCode x) (.mk (.literal (.bit false)) y)
  let odd := T.app (.lam loop) (.mk (.app absCode rem) y)
  .branch y one (.branch (.app (.app eqCode y) (.literal (num 1)))
    (.branch (.fst y) even odd) one)

theorem main_eval (ρ : T) (a : ℤ) (n : ℕ) :
    Eval main (Input main ρ a n) (integer (jacobiSym a n)) := by
  have x : Eval (.fst .arg) (Input main ρ a n) (integer a) := Eval.left .arg
  have y : Eval (.snd .arg) (Input main ρ a n) (num n) := Eval.right .arg
  by_cases zero : n = 0
  · subst n
    rw [num_zero] at y
    rw [jacobiSym.zero_right]
    exact .no y .literal
  have pos := Nat.pos_of_ne_zero zero
  have one := eq_eval y (Eval.literal (v := num 1))
  conv => arg 1; unfold main
  apply Eval.positive y pos
  by_cases unit : n = 1
  · rw [decide_eq_true unit] at one
    apply Eval.yes one
    rw [unit,jacobiSym.one_right]
    exact .literal
  rw [decide_eq_false unit] at one
  apply Eval.no one
  by_cases even : n%2=0
  · apply Eval.no (y.even (by omega))
    rw [strip a pos even]
    by_cases odd : a.natAbs%2=1
    · rw [ite_eq_left odd]
      exact .yes ((abs_eval x).odd odd) (.app .self (.mk x y.half) (main_eval ρ a (n/2)))
    · rw [ite_eq_right odd]
      exact .no ((abs_eval x).even odd) .literal
  · have odd : n%2=1 := by omega
    apply Eval.yes (y.odd odd)
    have lt : (a % (n:ℤ)).natAbs < n := by
      have low := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by omega)
      have high := Int.emod_lt_of_pos a (show (0 : ℤ) < n by omega)
      omega
    have eq : jacobiSym a n = jacobiSym ((a % (n:ℤ)).natAbs : ℤ) n := by
      rw [Int.natAbs_of_nonneg (Int.emod_nonneg a (by omega : (n : ℤ) ≠ 0)),
        ← jacobiSym.mod_left]
    rw [eq]
    have z : Eval (.mk (.literal (.bit false)) (.snd .arg)) (Input main ρ a n)
        (integer (n:ℤ)) := .mk .literal y
    exact .app .lam (.mk (abs_eval (intMod_eval x z)) y)
      (loop_eval _ _ n lt odd (by omega))
termination_by n.size
decreasing_by exact half_width pos (by omega)

end Jacobi

theorem jacobi (ρ : T) :
    Realizes (Arrow RI (fun _ => Arrow RN (fun _ => RI))) jacobiSym (binary Jacobi.main) ρ := by
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro n _ rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (Jacobi.main_eval _ a n),rfl⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.jacobi
