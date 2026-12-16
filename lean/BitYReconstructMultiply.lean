module

public import BitYReconstructReduce

@[expose] public section

/-! The integral order product shares the convolution result with its
reduction and the numerical meter. There is one reduction per pair of
operands. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run convolveRun reduceRun multiplyRun)

set_option maxRecDepth 20000
set_option maxHeartbeats 5200000

def multiplyAfter : T :=
  let A := T.fst (.fst .outer)
  let low := T.fst (.snd (.fst .outer))
  let reduced := reduceCode A low (.fst .arg)
  .app (.lam billThree) (.mk reduced (.mk (.snd .arg) (natural 0)))

def multiplyLoop : T :=
  let A := T.fst .arg
  let p := T.fst (.snd (.snd .arg))
  let q := T.snd (.snd (.snd .arg))
  .app (.lam multiplyAfter) (convolveCode A p q)

def multiplyCode (A L P Q : T) :=
  T.app (.lam multiplyLoop) (.mk A (.mk L (.mk P Q)))

def multiplyEnv (A : ℕ) (low p q : Word) (ρ : T) :=
  push (.pair (num A) (.pair (wordTree low) (.pair (wordTree p) (wordTree q)))) multiplyLoop ρ

def multiplyWork (B : ℕ) := 3*wordWork B

theorem multiply_after_counted (A B : ℕ) (low p q : Word) (ρ : T)
    (fit : (multiplyRun A low p q).2.size≤B) :
    Within multiplyAfter
      (push (runTree wordTree (convolveRun A p q)) multiplyAfter (multiplyEnv A low p q ρ))
      (runTree wordTree (multiplyRun A low p q))
      (reduceWork B*(reduceRun A low (convolveRun A p q).1).2+200*B+200) := by
  let v := convolveRun A p q
  let r := reduceRun A low v.1
  let e := push (runTree wordTree v) multiplyAfter (multiplyEnv A low p q ρ)
  have sm {n : ℕ} (h : n≤v.2+r.2) : n.size≤B := (Nat.size_le_size h).trans fit
  have m : Within (.fst (.fst .outer)) e (num A) 5 := Within.outer.left.left
  have lo : Within (.fst (.snd (.fst .outer))) e (wordTree low) 6 := Within.outer.left.right.left
  have arg : Within (.fst .arg) e (wordTree v.1) 3 := Within.arg.left
  have fee : Within (.snd .arg) e (num v.2) 3 := Within.arg.right
  have work := reduce_counted m lo arg (sm (n:=r.2) (by omega))
  have bill := bill_three (wordTree r.1) e (a:=v.2) (b:=r.2) (c:=0)
    (sm (by omega)) (sm (by omega)) (sm (by omega)) (sm (by omega))
  have run := Within.app Within.lam (Within.mk work (Within.mk fee (Within.literal (y:=num 0)))) bill
  simp only [Nat.add_zero] at run
  exact run.mono (by dsimp only [r,v]; omega)

theorem convolve_debit_pos (A : ℕ) (p q : Word) : 0<(convolveRun A p q).2 := by
  cases p with
  | nil => change 0<A+1; omega
  | cons a p =>
    change 0<(convolveJoin A (convolveRun A p q) (BitPublicOrderClock.scaleRun A a q)).2
    simp only [convolveJoin]
    omega

theorem multiply_loop_counted (A B : ℕ) (low p q : Word) (ρ : T)
    (fit : (multiplyRun A low p q).2.size≤B) :
    Within multiplyLoop (multiplyEnv A low p q ρ) (runTree wordTree (multiplyRun A low p q))
      (multiplyWork B*(multiplyRun A low p q).2) := by
  let e := multiplyEnv A low p q ρ
  let c := (convolveRun A p q).2
  let r := (reduceRun A low (convolveRun A p q).1).2
  have cf : c.size≤B := (Nat.size_le_size (Nat.le_add_right c r)).trans fit
  have m : Within (.fst .arg) e (num A) 3 := Within.arg.left
  have l : Within (.fst (.snd (.snd .arg))) e (wordTree p) 5 := Within.arg.right.right.left
  have rr : Within (.snd (.snd (.snd .arg))) e (wordTree q) 5 := Within.arg.right.right.right
  have first := convolve_counted m l rr cf
  have after := multiply_after_counted A B low p q ρ fit
  have done := Within.app Within.lam first after
  have positive : 0<c := convolve_debit_pos A p q
  have h₁ := Nat.le_mul_of_pos_right (wordWork B) positive
  have h₂ := Nat.mul_le_mul_right r (show reduceWork B≤multiplyWork B by unfold reduceWork multiplyWork; omega)
  have h₃ := word_book B
  refine done.mono ?_
  change _≤multiplyWork B*(c+r)
  rw [Nat.mul_add]
  have mid : wordWork B*c+wordWork B≤multiplyWork B*c := by
    have j : 2*wordWork B*c≤multiplyWork B*c := by
      unfold multiplyWork
      exact Nat.mul_le_mul_right c (by omega)
    rw [two_mul,Nat.add_mul] at j
    omega
  change 1 + (3+5+5+wordWork B*c+5) + (reduceWork B*r+200*B+200) + 1 ≤ _
  omega

theorem multiply_counted {M L P Q ρ : T} {A B i j k l : ℕ} {low p q : Word}
    (m : Within M ρ (num A) i) (lo : Within L ρ (wordTree low) j)
    (x : Within P ρ (wordTree p) k) (y : Within Q ρ (wordTree q) l)
    (fit : (multiplyRun A low p q).2.size≤B) :
    Within (multiplyCode M L P Q) ρ (runTree wordTree (multiplyRun A low p q))
      (i+j+k+l+multiplyWork B*(multiplyRun A low p q).2+5) :=
  (Within.app Within.lam (Within.mk m (Within.mk lo (Within.mk x y)))
    (multiply_loop_counted A B low p q ρ fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.multiply_counted
