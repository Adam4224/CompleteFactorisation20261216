module

public import BitYPrePrimitives
public import BitYCertifiedPre

@[expose] public section

/-! Visit bounds for the emitted decision wrappers used in the preliminary. -/
noncomputable section
namespace BitYPre

open BitXCode BitXHeap.Tree BitYCost

theorem and_apply {p q ρ : T} {x y : Bool} {i j : ℕ}
    (l : Within p ρ (.bit x) i) (r : Within q ρ (.bit y) j) :
    Within (.app (.app YPrograms.code.Bool.and p) q) ρ (.bit (x && y)) (i+j+28) := by
  let body := T.app (.app (.app boolRecCode (.literal (.bit false))) (index 0)) (index 1)
  let env := T.pair (.bit y) (.pair body (.pair (.bit x) (.pair (.lam body) ρ)))
  have final : Within body env (.bit (x && y)) 22 := by
    have h := bool_rec (ρ := env) (Within.literal (y := .bit false))
      (indexed 0 (show ((fun t : T => t.right.right)^[0] env).left = .bit y from rfl))
      (indexed 1 (show ((fun t : T => t.right.right)^[1] env).left = .bit x from rfl))
    cases x <;> exact h
  change Within (.app (.app (.lam (.lam body)) p) q) ρ _ _
  exact (Within.app (Within.app Within.lam l Within.lam) r final).mono (by omega)

noncomputable def decisionAnd : T :=
  .lam (.lam (.app (.app (.lam (.lam (.fst .outer)))
    (.app (.app YPrograms.code.Bool.and (.app (.lam .arg) (index 1))) (.app (.lam .arg) (index 0)))) (.literal .nil)))

theorem decision_and_apply {p q ρ : T} {x y : Bool} {i j : ℕ}
    (l : Within p ρ (.bit x) i) (r : Within q ρ (.bit y) j) :
    Within (.app (.app decisionAnd p) q) ρ (.bit (x && y)) (i+j+60) := by
  let body := T.app (.app (.lam (.lam (.fst .outer)))
    (.app (.app YPrograms.code.Bool.and (.app (.lam .arg) (index 1))) (.app (.lam .arg) (index 0)))) (.literal .nil)
  let env := T.pair (.bit y) (.pair body (.pair (.bit x) (.pair (.lam body) ρ)))
  have left := Within.app (ρ := env) Within.lam
    (indexed 1 (show ((fun t : T => t.right.right)^[1] env).left = .bit x from rfl)) Within.arg
  have right := Within.app (ρ := env) Within.lam
    (indexed 0 (show ((fun t : T => t.right.right)^[0] env).left = .bit y from rfl)) Within.arg
  have final : Within body env (.bit (x && y)) 54 :=
    (Within.app (Within.app Within.lam (and_apply left right) Within.lam) Within.literal Within.outer.left).mono
      (by decide)
  exact (Within.app (Within.app Within.lam l Within.lam) r final).mono (by omega)

theorem choose_apply {p lo hi ρ l h out : T} {b : Bool} {i j k n : ℕ}
    (test : Within p ρ (.bit b) i) (no : Within lo ρ l j) (yes : Within hi ρ h k)
    (chosen : Call (if b then h else l) .nil out n) :
    Within (.app (.app (.app dchooseCode p) hi) lo) ρ out (i+j+k+n+19) := by
  unfold dchooseCode
  let item := T.fst (.snd (.snd .outer))
  let body := T.branch item (.app .arg (.literal .nil)) (.app (.fst .outer) (.literal .nil))
  let cap := T.pair h (.pair (.lam body) (.pair (.bit b) (.pair (.lam (.lam body)) ρ)))
  have finish : Within body (.pair l (.pair body cap)) out (n+13) := by
    cases b
    · have tail := chosen.run (p := .arg) (q := .literal .nil) (ρ := .pair l (.pair body cap)) Within.arg Within.literal
      exact (Within.no Within.outer.right.right.left tail).mono (by omega)
    · have tail := chosen.run (p := .fst .outer) (q := .literal .nil) (ρ := .pair l (.pair body cap)) Within.outer.left Within.literal
      exact (Within.yes Within.outer.right.right.left tail).mono (by omega)
  exact (Within.app (Within.app (Within.app Within.lam test Within.lam) yes Within.lam) no finish).mono (by omega)

theorem nat_case_zero {p lo hi ρ l h : T} {i j k : ℕ}
    (test : Within p ρ (num 0) i) (no : Within lo ρ l j) (yes : Within hi ρ h k) :
    Within (.app (.app (.app BitYChoices.natCases p) lo) hi) ρ l (i+j+k+17) := by
  unfold BitYChoices.natCases
  let body := T.branch BitYChoices.item (.fst .outer) (.app .arg (.app predCode BitYChoices.item))
  let cap := T.pair l (.pair (.lam body) (.pair (num 0) (.pair (.lam (.lam body)) ρ)))
  have zero : Within BitYChoices.item (.pair h (.pair body cap)) .nil 6 := by
    rw [← num_zero]
    exact Within.outer.right.right.left
  have finish : Within body (.pair h (.pair body cap)) l 11 := Within.no zero Within.outer.left
  exact (Within.app (Within.app (Within.app Within.lam test Within.lam) no Within.lam) yes finish).mono (by omega)

theorem nat_case_succ {p lo hi ρ l h out : T} {n i j k c : ℕ}
    (test : Within p ρ (num (n+1)) i) (no : Within lo ρ l j) (yes : Within hi ρ h k)
    (chosen : Call h (num n) out c) :
    Within (.app (.app (.app BitYChoices.natCases p) lo) hi) ρ out (i+j+k+15*(n+1).size+c+28) := by
  unfold BitYChoices.natCases
  let body := T.branch BitYChoices.item (.fst .outer) (.app .arg (.app predCode BitYChoices.item))
  let cap := T.pair l (.pair (.lam body) (.pair (num (n+1)) (.pair (.lam (.lam body)) ρ)))
  have positive : Counted BitYChoices.item (.pair h (.pair body cap)) (num (n+1)) 6 :=
    .fst (.snd (.snd (.snd (.snd .env))))
  have previous : Within (.app predCode BitYChoices.item) (.pair h (.pair body cap)) (num n) (15*(n+1).size+12) := by
    simpa only [Within,BitYArithmetic.Within,Nat.add_sub_cancel,
      show 6+15*(n+1).size+6 = 15*(n+1).size+12 by omega] using BitYArithmetic.pred_counted positive
  have finish : Within body (.pair h (.pair body cap)) out (15*(n+1).size+c+22) :=
    (Within.positive (exact_cost positive) (Nat.succ_pos n) (chosen.run Within.arg previous)).mono (by omega)
  exact (Within.app (Within.app (Within.app Within.lam test Within.lam) no Within.lam) yes finish).mono (by omega)

end BitYPre
