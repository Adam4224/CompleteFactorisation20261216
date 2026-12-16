module

public import BitYReconstructOrder
public import BitYReconstructWordSupport

@[expose] public section

/-! The convolution visits each recursive suffix once. The scaling
and summing subcalls retain the debit for their own operands. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run addRun scaleRun convolveRun)

set_option maxRecDepth 19000
set_option maxHeartbeats 5600000

def convolveFinish : T :=
  let A := T.snd (.snd .outer)
  let tail := T.fst .arg
  let scaled := T.snd .arg
  let add := addWord A (.fst scaled) (.mk (signed 0) (.fst tail))
  let debit := plus (.snd tail) (.snd scaled)
  .app (.lam billThree) (.mk add (.mk debit (suc A)))

def convolveLoop : T :=
  let p := T.fst .arg
  let q := T.snd .arg
  let recur := T.app .self (.mk (.snd p) q)
  let scaled := scaleCode .outer (.fst p) q
  .branch p (.mk (.literal .nil) (suc .outer))
    (.app (.lam convolveFinish) (.mk recur scaled))

def convolveCode (M P Q : T) := T.app (.mk (.literal convolveLoop) M) (.mk P Q)

def convolveJoin (A : ℕ) (tail scaled : Run Word) : Run Word :=
  let out := addRun A scaled.1 (0::tail.1)
  (out.1,tail.2+scaled.2+out.2+(A+1))

theorem convolve_finish_counted (A B : ℕ) (tail scaled : Run Word) (x body : T)
    (fit : (convolveJoin A tail scaled).2.size≤B) :
    Within convolveFinish
      (push (.pair (runTree wordTree tail) (runTree wordTree scaled)) convolveFinish (push x body (num A)))
      (runTree wordTree (convolveJoin A tail scaled))
      (wordWork B*(addRun A scaled.1 (0::tail.1)).2 + 400*B+250) := by
  let e := push (.pair (runTree wordTree tail) (runTree wordTree scaled))
    convolveFinish (push x body (num A))
  let d := (addRun A scaled.1 (0::tail.1)).2
  have book {v : ℕ} (h : v≤tail.2+scaled.2+d+(A+1)) : v.size≤B := (Nat.size_le_size h).trans fit
  have n : Within (.snd (.snd .outer)) e (num A) 5 := Within.outer.right.right
  have l : Within (.fst (.snd .arg)) e (wordTree scaled.1) 4 := Within.arg.right.left
  have r : Within (.mk (signed 0) (.fst (.fst .arg))) e (wordTree (0::tail.1)) 6 :=
    Within.mk Within.literal Within.arg.left.left
  have b : Within (.snd (.fst .arg)) e (num tail.2) 4 := Within.arg.left.right
  have c : Within (.snd (.snd .arg)) e (num scaled.2) 4 := Within.arg.right.right
  have write := add_counted n l r (B:=B) (book (v:=d) (by omega))
  have pre := plus_small b c (B:=B) (book (by omega)) (book (by omega))
  have base := suc_small n (book (v:=A) (by omega))
  have bill := bill_three (wordTree (addRun A scaled.1 (0::tail.1)).1) e
    (a:=tail.2+scaled.2) (b:=d) (c:=A+1)
    (book (by omega)) (book (by omega)) (book (by omega)) (book (by omega))
  have h := Within.app Within.lam (Within.mk write (Within.mk pre base)) bill
  exact h.mono (by dsimp only [d] at *; omega)

theorem word_book (B : ℕ) : 500*B+450≤wordWork B := by
  unfold wordWork itemWork feeBook loopOver
  nlinarith

def convolveEnv (A : ℕ) (p q : Word) := push (.pair (wordTree p) (wordTree q)) convolveLoop (num A)

theorem convolve_loop (A B : ℕ) (p q : Word) (fit : (convolveRun A p q).2.size≤B) :
    Within convolveLoop (convolveEnv A p q) (runTree wordTree (convolveRun A p q))
      (wordWork B*(convolveRun A p q).2) := by
  induction p with
  | nil =>
    let e := convolveEnv A [] q
    have m : Within .outer e (num A) 3 := Within.outer
    have hA := (Nat.size_le_size (Nat.le_succ A)).trans fit
    have h := suc_small m hA
    have u := word_book B
    have k := Nat.le_mul_of_pos_right (wordWork B) (show 0<A+1 by omega)
    exact (Within.no Within.arg.left (Within.mk Within.literal h)).mono
      (show _≤wordWork B*(A+1) from by omega)
  | cons a p ih =>
    let e := convolveEnv A (a::p) q
    let tail := convolveRun A p q
    let scaled := scaleRun A a q
    let j := (convolveJoin A tail scaled).2
    let result := (addRun A scaled.1 (0::tail.1)).2
    have bill : j.size≤B := fit
    have grow : j=tail.2+scaled.2+result+(A+1) := rfl
    have tailSize : tail.2.size≤B := (Nat.size_le_size (show tail.2≤j by omega)).trans bill
    have sSize : scaled.2.size≤B := (Nat.size_le_size (show scaled.2≤j by omega)).trans bill
    have m : Within .outer e (num A) 3 := Within.outer
    have x : Within (.fst (.fst .arg)) e (integer a) 4 := Within.arg.left.left
    have y : Within (.snd .arg) e (wordTree q) 3 := Within.arg.right
    have p' : Within (.snd (.fst .arg)) e (wordTree p) 4 := Within.arg.left.right
    have call := Within.app Within.self (Within.mk p' y) (ih tailSize)
    have scale := scale_counted m x y sSize
    have finish := convolve_finish_counted A B tail scaled (.pair (wordTree (a::p)) (wordTree q))
      convolveLoop bill
    have run := Within.yes (a:=.mk (.literal .nil) (suc .outer)) Within.arg.left
      (Within.app Within.lam (Within.mk call scale) finish)
    have w := word_book B
    have rem := Nat.le_mul_of_pos_right (wordWork B) (show 0<A+1 by omega)
    refine run.mono ?_
    change _≤wordWork B*j
    rw [grow,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    dsimp only [tail,scaled,result] at *
    omega

theorem convolve_counted {M P Q ρ : T} {A B i j k : ℕ} {p q : Word}
    (m : Within M ρ (num A) i) (x : Within P ρ (wordTree p) j) (y : Within Q ρ (wordTree q) k)
    (fit : (convolveRun A p q).2.size≤B) :
    Within (convolveCode M P Q) ρ (runTree wordTree (convolveRun A p q))
      (i+j+k+wordWork B*(convolveRun A p q).2+5) :=
  (Within.app (Within.mk Within.literal m) (Within.mk x y) (convolve_loop A B p q fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.convolve_counted
