module

public import BitYReconstructTests

@[expose] public section

/-! Polynomial word equality. Both coefficient cursors advance once per
pair. The debit matches the full comparison in the original clock. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (width addTicks)
open BitPublicLiftClock (compareTicks)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def compareFinish : T :=
  let good := T.fst (.fst .arg)
  let headDebit := T.snd (.fst .arg)
  let tail := T.snd .arg
  .mk (.branch good (truth false) (.fst tail)) (plus headDebit (.snd tail))

def compareLoop : T :=
  let p := T.fst .arg
  let q := T.snd .arg
  let a := T.fst p
  let b := T.fst q
  let base (v : T) := T.mk v (suc .outer)
  .branch p (.branch q (base (truth true)) (base (truth false)))
    (.branch q (base (truth false))
      (.app (.lam compareFinish) (.mk (.mk (eqInt a b) (addDebit .outer a b))
        (.app .self (.mk (.snd p) (.snd q))))))

def compareWord (M P Q : T) :=
  T.app (.mk (.literal compareLoop) M) (.mk P Q)

def compareEnv (A : ℕ) (p q : Word) := push (.pair (wordTree p) (wordTree q)) compareLoop (num A)

theorem compare_finish_counted (p q : Word) (a b : ℤ) (d f B : ℕ) (e : T)
    (hd : d.size≤B) (hf : f.size≤B) :
    Within compareFinish
      (push (.pair (.pair (.bit (decide (a=b))) (num d))
        (.pair (.bit (decide (p=q))) (num f))) compareFinish e)
      (.pair (.bit (decide (a::p=b::q))) (num (d+f))) (80*B+45) := by
  let env := push (.pair (.pair (.bit (decide (a=b))) (num d))
      (.pair (.bit (decide (p=q))) (num f))) compareFinish e
  have h : Within (.fst (.fst .arg)) env (.bit (decide (a=b))) 4 := Within.arg.left.left
  have l : Within (.snd (.fst .arg)) env (num d) 4 := Within.arg.left.right
  have r : Within (.snd (.snd .arg)) env (num f) 4 := Within.arg.right.right
  have sum := plus_small l r hd hf
  by_cases hab : a=b
  · have tail : Within (.fst (.snd .arg)) env (.bit (decide (p=q))) 4 := Within.arg.right.left
    rw [decide_eq_true hab] at h
    rw [show decide (a::p=b::q)=decide (p=q) from decide_eq_decide.mpr (by simp [hab])]
    exact (Within.mk (Within.yes (a:=truth false) h tail) sum).mono (by omega)
  · rw [decide_eq_false hab] at h
    rw [decide_eq_false (by simp [hab] : ¬ a::p=b::q)]
    exact (Within.mk (Within.no (b:=.fst (.snd .arg)) h Within.literal) sum).mono (by omega)

theorem compare_loop_counted (A B : ℕ) (p q : Word) (fit : (compareTicks A p q).size≤B) :
    Within compareLoop (compareEnv A p q) (.pair (.bit (decide (p=q))) (num (compareTicks A p q)))
      (wordWork B*compareTicks A p q) := by
  have base : 15*B+30 ≤ wordWork B*(A+1) :=
    (show 15*B+30≤wordWork B by
      unfold wordWork itemWork loopOver
      omega).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ A))
  induction p generalizing q with
  | nil =>
    have small := (Nat.size_le_size (Nat.le_succ A)).trans fit
    let e := compareEnv A [] q
    have m : Within .outer e (num A) 3 := Within.outer
    have P : Within (.fst .arg) e .nil 3 := Within.arg.left
    cases q with
    | nil =>
      exact (Within.no P (Within.no Within.arg.right
        (Within.mk Within.literal (suc_small m small)))).mono (show _≤wordWork B*(A+1) from by omega)
    | cons b q =>
      exact (Within.no P (Within.yes Within.arg.right
        (Within.mk Within.literal (suc_small m small)))).mono (show _≤wordWork B*(A+1) from by omega)
  | cons a p ih =>
    let e := compareEnv A (a::p) q
    have m : Within .outer e (num A) 3 := Within.outer
    have P : Within (.fst .arg) e (wordTree (a::p)) 3 := Within.arg.left
    cases q with
    | nil =>
      have small := (Nat.size_le_size (Nat.le_succ A)).trans fit
      exact (Within.yes P (Within.no Within.arg.right
        (Within.mk Within.literal (suc_small m small)))).mono (show _≤wordWork B*(A+1) from by omega)
    | cons b q =>
      let d := addTicks A a b
      let f := compareTicks A p q
      have hh : (d+f).size≤B := fit
      have hd := (Nat.size_le_size (Nat.le_add_right d f)).trans hh
      have hf := (Nat.size_le_size (Nat.le_add_left f d)).trans hh
      have x : Within (.fst (.fst .arg)) e (integer a) 4 := Within.arg.left.left
      have y : Within (.fst (.snd .arg)) e (integer b) 4 := Within.arg.right.left
      have hP : Within (.snd (.fst .arg)) e (wordTree p) 4 := Within.arg.left.right
      have hQ : Within (.snd (.snd .arg)) e (wordTree q) 4 := Within.arg.right.right
      have debit := add_debit m x y hd
      have same := eq_int x y
      have t : addTicks 0 a b≤d := by unfold d addTicks; gcongr; omega
      have tw := Nat.mul_le_mul_left 12 t
      have w := add_ticks_width A a b
      have pos : 0<d := by unfold d; omega
      have overhead := Nat.le_mul_of_pos_right (feeBook B+80*B+120) pos
      have room : 80*d+(feeBook B+80*B+120)*d≤wordWork B*d := by
        rw [←Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by unfold wordWork itemWork loopOver; omega)
      have child := ih q hf
      change Within _ _ _ (wordWork B*f) at child
      have tail := Within.app Within.self (Within.mk hP hQ) child
      have fin := compare_finish_counted p q a b d f B e hd hf
      have ex := Within.app Within.lam (Within.mk (Within.mk same debit) tail) fin
      have all := Within.yes (a:=.branch (.snd .arg) (.mk (truth true) (suc .outer))
          (.mk (truth false) (suc .outer))) P
        (Within.yes (a:=.mk (truth false) (suc .outer)) Within.arg.right ex)
      refine all.mono ?_
      change _≤wordWork B*(d+f)
      rw [Nat.mul_add (wordWork B) d f]
      change width a+width b+1≤d at w
      omega

theorem compare_word_counted {M P Q ρ : T} {A B i j k : ℕ} {p q : Word}
    (m : Within M ρ (num A) i) (l : Within P ρ (wordTree p) j) (r : Within Q ρ (wordTree q) k)
    (fit : (compareTicks A p q).size≤B) :
    Within (compareWord M P Q) ρ
      (.pair (.bit (decide (p=q))) (num (compareTicks A p q)))
      (i+j+k+wordWork B*compareTicks A p q+5) :=
  (Within.app (Within.mk Within.literal m) (Within.mk l r)
    (compare_loop_counted A B p q fit)).mono (by omega)

end BitYReconstruct
