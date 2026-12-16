module

public import BitXCodeIntOps
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

/-!
Odd-denominator Jacobi iteration on a reduced nonnegative numerator.
For an even numerator, discard its low digit and use the sign modulo eight.
For odd inputs greater than one, swap using reciprocity and reduce by a
binary remainder. Each recursive edge strictly decreases the sum of the
two operand bit lengths. The evaluator only visits one sign branch.
-/
namespace BitXCode.Jacobi
set_option autoImplicit false

def residue (x : T) (d a : ℕ) : T :=
  .app (.app eqCode (.app (.app modCode x) (.literal (num d)))) (.literal (num a))

theorem residue_eval {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) (d a : ℕ) :
    Eval (residue x d a) ρ (.bit (decide (n % d = a))) :=
  eq_eval (mod_eval h .literal) .literal

def signTwo (y : T) : T :=
  .branch (residue y 8 3) (residue y 8 5) (.literal (.bit true))

def signSwap (x y : T) : T :=
  .branch (residue x 4 3) (.literal (.bit false)) (residue y 4 3)

theorem signTwo_eval {y ρ : T} {n : ℕ} (h : Eval y ρ (num n)) :
    Eval (signTwo y) ρ (.bit (decide (n%8=3 ∨ n%8=5))) := by
  have test := residue_eval h 8 3
  by_cases e : n%8=3
  · rw [decide_eq_true e] at test
    rw [decide_eq_true (Or.inl e : n%8=3 ∨ n%8=5)]
    exact .yes test .literal
  · rw [decide_eq_false e] at test
    rw [show decide (n%8=3 ∨ n%8=5) = decide (n%8=5) by simp [e]]
    exact .no test (residue_eval h 8 5)

theorem signSwap_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (signSwap x y) ρ (.bit (decide (m%4=3 ∧ n%4=3))) := by
  have test := residue_eval a 4 3
  by_cases e : m%4=3
  · rw [decide_eq_true e] at test
    rw [show decide (m%4=3 ∧ n%4=3) = decide (n%4=3) by simp [e]]
    exact .yes test (residue_eval b 4 3)
  · rw [decide_eq_false e] at test
    rw [decide_eq_false (by simp [e] : ¬(m%4=3 ∧ n%4=3))]
    exact .no test .literal

def signed (test x : T) : T := .branch test x (.app intNegCode x)

theorem signed_eval {p : Prop} [Decidable p] {t x ρ : T} {v : ℤ}
    (test : Eval t ρ (.bit (decide p))) (h : Eval x ρ (integer v)) :
    Eval (signed t x) ρ (integer (if p then -v else v)) := by
  by_cases e : p
  · rw [decide_eq_true e] at test
    rw [ite_eq_left e]
    exact .yes test (intNeg_eval h)
  · rw [decide_eq_false e] at test
    rw [ite_eq_right e]
    exact .no test h

theorem half_width {n k : ℕ} (pos : 0 < n) (le : 2*k ≤ n) : k.size < n.size := by
  have pos' := Nat.size_pos.mpr pos
  have pw : 2^n.size = 2^(n.size-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel pos']
  have cap := Nat.lt_size_self n
  rw [pw] at cap
  have : k.size ≤ n.size - 1 := Nat.size_le.mpr (by omega)
  omega

theorem swap_width {m n : ℕ} (pos : 0 < m) (lt : m < n) :
    (n%m).size + m.size < m.size + n.size := by
  have h : 2*(n%m) ≤ n := by
    have r := Nat.mod_lt n pos
    by_cases low : 2*m ≤ n
    · omega
    · have eq : n % m = n - m := by
        rw [Nat.mod_eq_sub_mod lt.le, Nat.mod_eq_of_lt (by omega)]
      omega
  have := half_width (pos.trans lt) h
  omega

def loop : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let half := T.app .self (.mk (.snd x) y)
  let swap := T.app .self (.mk (.app (.app modCode y) x) x)
  .branch x (.literal (integer 0))
    (.branch (.app (.app eqCode x) (.literal (num 1)))
      (.branch (.fst x) (signed (signTwo y) half) (signed (signSwap x y) swap))
      (.literal (integer 1)))

theorem loop_eval (ρ : T) (m n : ℕ) (lt : m < n) (odd : n % 2 = 1) (big : 1 < n) :
    Eval loop (Frame loop ρ m n) (integer (jacobiSym (m : ℤ) n)) := by
  by_cases zero : m = 0
  · subst m
    rw [Nat.cast_zero,jacobiSym.zero_left big]
    have x : Eval (.fst .arg) (Frame loop ρ 0 n) .nil := num_zero ▸ Eval.first
    exact .no x .literal
  have pos : 0 < m := Nat.pos_of_ne_zero zero
  have x := Eval.first (body := loop) (ρ := ρ) (m := m) (n := n)
  have y := Eval.second (body := loop) (ρ := ρ) (m := m) (n := n)
  have one := eq_eval x (Eval.literal (v := num 1))
  conv => arg 1; unfold loop
  apply Eval.positive x pos
  by_cases e : m = 1
  · rw [decide_eq_true e] at one
    apply Eval.yes one
    rw [e,Nat.cast_one,jacobiSym.one_left]
    exact .literal
  rw [decide_eq_false e] at one
  apply Eval.no one
  by_cases even : m%2=0
  · apply Eval.no (x.even (by omega))
    have h := loop_eval ρ (m/2) n (by omega) odd big
    rw [←jacobiSym.even_odd (a := (m : ℤ)) (by omega) odd]
    have r := signed_eval (signTwo_eval y) (Eval.app Eval.self (Eval.mk x.half y) h)
    simpa only [Int.natCast_ediv,Nat.cast_ofNat] using r
  · have odd' : m%2=1 := by omega
    apply Eval.yes (x.odd odd')
    have h := loop_eval ρ (n%m) m (Nat.mod_lt _ pos) odd' (by omega)
    rw [←jacobiSym.quadratic_reciprocity_if odd' odd]
    have r := signed_eval (signSwap_eval x y)
      (Eval.app Eval.self (Eval.mk (mod_eval y x) x) h)
    simpa only [Int.natCast_mod,← jacobiSym.mod_left] using r
termination_by m.size + n.size
decreasing_by
  · have := half_width (k := m/2) pos (by omega)
    omega
  · exact swap_width pos lt

end BitXCode.Jacobi

set_option linter.hashCommand false in
#print axioms BitXCode.Jacobi.loop_eval
