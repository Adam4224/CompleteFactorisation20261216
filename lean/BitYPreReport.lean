module

public import BitYPreAddGate

@[expose] public section

/-! Validate a reported factor with binary comparisons and the modulus
remainder. All three tests charge in terms of the modulus width. -/
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic

attribute [local instance] BitCantorDenseTrial.properDec

def reportedTree {n : ℕ} : Option (SmallFactorBranch.Divisor n) → T
  | none => .nil
  | some d => .pair (num d.val) .nil

def candidate : T := .fst (.snd .arg)

def reportFactor : T :=
  let a := T.app (.app ltCode (.literal (num 1))) candidate
  let b := T.app (.app ltCode candidate) .outer
  let c := T.app (.app eqCode (.app (.app modCode .outer) candidate)) (.literal (num 0))
  .branch (andTest a (andTest b c)) (.literal .nil) (.mk candidate (.literal .nil))

def reportBody : T := .branch (.fst .arg) (.literal .nil)
  (.branch (.snd (.fst .arg)) reportFactor (.literal .nil))

def reportCost (n : ℕ) : ℕ := n.size*(159*n.size+192)+38*n.size+300

theorem report_counted {A : Type} {n : ℕ} {r : Result A} {rep : Rel A} {v : T}
    (hr : RResult rep r v) :
    Within reportBody (.pair v (.pair reportBody (num n)))
      (reportedTree (BitCantorDenseTrial.reported n r)) (reportCost n) := by
  let env := T.pair v (.pair reportBody (num n))
  have tag : Within (.fst .arg) env v.left 3 := Within.arg.fst
  have afterTag : Within (.snd (.fst .arg)) env v.left.right 4 := tag.snd
  cases r with
  | ok a =>
    have eq : v.left=.nil := hr.1
    rw [eq] at tag
    refine (Within.no tag Within.literal).mono ?_
    unfold reportCost
    omega
  | invalid =>
    have eq : v.left=.tag 2 := hr.1
    rw [eq] at tag afterTag
    refine (Within.yes tag (Within.yes afterTag Within.literal)).mono ?_
    unfold reportCost
    omega
  | factor d =>
    have eq : v.left=.tag 1 := hr.1
    rw [eq] at tag afterTag
    have p : v.right.left=num d := hr.2.1
    have dRep : Within candidate env (num d) 4 := p ▸ Within.arg.snd.fst
    have nRep : Within .outer env (num n) 3 := Within.outer
    have lt₁ := lt_apply (Within.literal (y := num 1)) dRep
    have lt₂ := lt_apply dRep nRep
    have modTest := eq_apply (mod_apply nRep dRep) (Within.literal (y := num 0))
    have all := and_test_counted lt₁ (and_test_counted lt₂ modTest)
    have eq : (decide (1<d) && (decide (d<n) && decide (n%d=0))) = decide (proper n d) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,proper,Nat.dvd_iff_mod_eq_zero]
    rw [eq] at all
    have w₁ : min (1:ℕ).size d.size≤1 := (min_le_left _ _).trans (by decide)
    have w₂ := min_le_right d.size n.size
    have w₃ : min (n%d).size (0:ℕ).size≤0 := (min_le_right _ _).trans (by decide)
    have m : BitYArithmetic.divCost n d ≤ n.size*(159*n.size+192) := by
      unfold BitYArithmetic.divCost
      gcongr
      exact min_le_left _ _
    unfold BitCantorDenseTrial.reported
    dsimp only
    by_cases fit : proper n d
    · rw [dite_eq_left fit]
      rw [decide_eq_true fit] at all
      refine (Within.yes tag (Within.no afterTag (Within.yes all (Within.mk dRep Within.literal)))).mono ?_
      unfold reportCost
      omega
    · rw [dite_eq_right fit]
      rw [decide_eq_false fit] at all
      refine (Within.yes tag (Within.no afterTag (Within.no all Within.literal))).mono ?_
      unfold reportCost
      omega

end BitYPre
