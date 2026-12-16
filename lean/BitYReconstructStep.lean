module

public import BitYReconstructStepDebit
public import BitYReconstructConvolve

@[expose] public section

/-! One Horner reduction step. The last coefficient and its prefix are
read once and retained across the scaling and addition calls. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run width stepRun addRun scaleRun)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def stepInputs (low p x : T) := T.mk low (.mk p x)

def stepAfterScale : T :=
  let old := T.snd (.snd .outer)
  let A := T.snd (.snd old)
  let a := T.snd (.snd (.fst old))
  let short := T.fst (.fst .outer)
  let left := T.mk a short
  let ord := T.fst (.fst .arg)
  let out := addWord A left ord
  .app (.lam billThree) (.mk out (.mk (.snd (.fst .arg)) (.snd .arg)))

def stepAfterTrim : T :=
  let A := T.snd (.snd .outer)
  let low := T.fst (.fst .outer)
  let p := T.fst (.snd (.fst .outer))
  let last := T.snd .arg
  let scaled := scaleCode A (negInt last) low
  .app (.lam stepAfterScale) (.mk scaled (stepDebit A p last))

def stepLoop : T :=
  .app (.lam stepAfterTrim) (trimWord (.fst (.snd .arg)))

def stepCode (A L P X : T) :=
  T.app (.mk (.literal stepLoop) A) (stepInputs L P X)

def stepEnv (A : ℕ) (low p : Word) (a : ℤ) :=
  push (.pair (wordTree low) (.pair (wordTree p) (integer a))) stepLoop (num A)

def reduceWork (B : ℕ) := 2*wordWork B

theorem after_scale_counted (A B : ℕ) (low p : Word) (a : ℤ) (scaled : Run Word) (debit : ℕ)
    (fit : (scaled.2+(addRun A (a::p.dropLast) scaled.1).2+debit).size≤B) :
    Within stepAfterScale
      (push (.pair (runTree wordTree scaled) (num debit)) stepAfterScale
        (push (trimResult p) stepAfterTrim (stepEnv A low p a)))
      (runTree wordTree ((addRun A (a::p.dropLast) scaled.1).1,scaled.2+(addRun A (a::p.dropLast) scaled.1).2+debit))
      (wordWork B*(addRun A (a::p.dropLast) scaled.1).2+200*B+200) := by
  let e := push (.pair (runTree wordTree scaled) (num debit)) stepAfterScale
    (push (trimResult p) stepAfterTrim (stepEnv A low p a))
  let src := T.snd (.snd .outer)
  let d := (addRun A (a::p.dropLast) scaled.1).2
  have m : Within (.snd (.snd src)) e (num A) 7 := Within.outer.right.right.right.right
  have av : Within (.snd (.snd (.fst src))) e (integer a) 8 := Within.outer.right.right.left.right.right
  have short : Within (.fst (.fst .outer)) e (wordTree p.dropLast) 5 := Within.outer.left.left
  have l : Within (.mk (.snd (.snd (.fst src))) (.fst (.fst .outer))) e (wordTree (a::p.dropLast)) 14 :=
    Within.mk av short
  have r : Within (.fst (.fst .arg)) e (wordTree scaled.1) 4 := Within.arg.left.left
  have s : Within (.snd (.fst .arg)) e (num scaled.2) 4 := Within.arg.left.right
  have b : Within (.snd .arg) e (num debit) 3 := Within.arg.right
  have small {n : ℕ} (h : n≤scaled.2+d+debit) : n.size≤B := (Nat.size_le_size h).trans fit
  have added := add_counted m l r (small (n:=d) (by omega))
  have bill := bill_three (wordTree (addRun A (a::p.dropLast) scaled.1).1) e
    (a:=scaled.2) (b:=d) (c:=debit)
    (small (by omega)) (small (by omega)) (small (by omega)) (small (by omega))
  exact (Within.app Within.lam (Within.mk added (Within.mk s b)) bill).mono
    (by omega)

theorem after_trim_counted (A B : ℕ) (low p : Word) (a : ℤ)
    (fit : (stepRun A low p a).2.size≤B) :
    let last := p.getLast?.getD 0
    let scaled := scaleRun A (-last) low
    let added := addRun A (a::p.dropLast) scaled.1
    Within stepAfterTrim (push (trimResult p) stepAfterTrim (stepEnv A low p a))
      (runTree wordTree (stepRun A low p a))
      (wordWork B*(scaled.2+added.2)+p.length*(15*B+18)+83*width last+feeBook B+300*B+400) := by
  let e := push (trimResult p) stepAfterTrim (stepEnv A low p a)
  let last := p.getLast?.getD 0
  let scaled := scaleRun A (-last) low
  let added := addRun A (a::p.dropLast) scaled.1
  let charge := stepFee A p last
  have all : (scaled.2+added.2+charge).size≤B := fit
  have small {n : ℕ} (h : n≤scaled.2+added.2+charge) : n.size≤B := (Nat.size_le_size h).trans all
  have m : Within (.snd (.snd .outer)) e (num A) 5 := Within.outer.right.right
  have low' : Within (.fst (.fst .outer)) e (wordTree low) 5 := Within.outer.left.left
  have p' : Within (.fst (.snd (.fst .outer))) e (wordTree p) 6 := Within.outer.left.right.left
  have last' : Within (.snd .arg) e (integer last) 3 := Within.arg.right
  have cost := step_debit_counted m p' last' (small (n:=charge) (by omega))
  have coefficients := scale_counted m (neg_int last') low' (small (n:=scaled.2) (by omega))
  have rest := after_scale_counted A B low p a scaled charge all
  have run := Within.app Within.lam (Within.mk coefficients cost) rest
  refine run.mono ?_
  change 1 + (5 + 5 + (3 + 15 * last.natAbs.size + 24) + 5 +
    wordWork B * scaled.2 +
    (5 + 6 + 3 + p.length * (15*B+18) + 68*width last + feeBook B) +
    1) + (wordWork B * added.2 + 200*B+200) + 1 ≤
    wordWork B * (scaled.2+added.2)+p.length*(15*B+18)+83*width last+feeBook B+300*B+400
  rw [Nat.mul_add (wordWork B) scaled.2 added.2]
  have w : last.natAbs.size≤width last := by exact Nat.le_succ _
  omega

theorem step_book (A B : ℕ) (p : Word) (a : ℤ) :
    p.length*(15*B+48)+83*width a+feeBook B+300*B+430≤reduceWork B*stepFee A p a := by
  let d := stepFee A p a
  have len : p.length≤d := (Nat.le_succ _).trans (step_fee_length A p a)
  have w : width a≤d := (Nat.le_succ _).trans (step_fee_width A p a)
  have pos : 0<d := by unfold d stepFee; positivity
  have x := Nat.mul_le_mul_right (15*B+48) len
  have y := Nat.mul_le_mul_left 83 w
  have z := Nat.le_mul_of_pos_right (feeBook B+300*B+430) pos
  have room : (15*B+48+83+(feeBook B+300*B+430))≤reduceWork B := by
    unfold reduceWork wordWork itemWork loopOver feeBook
    nlinarith
  calc
    _ ≤ (15*B+48)*d+83*d+(feeBook B+300*B+430)*d := by
      rw [Nat.mul_comm (15*B+48) d]
      omega
    _ = (15*B+48+83+(feeBook B+300*B+430))*d := by simp only [Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right d room

theorem step_loop (A B : ℕ) (low p : Word) (a : ℤ)
    (fit : (stepRun A low p a).2.size≤B) :
    Within stepLoop (stepEnv A low p a) (runTree wordTree (stepRun A low p a))
      (reduceWork B*(stepRun A low p a).2) := by
  let e := stepEnv A low p a
  let last := p.getLast?.getD 0
  let sc := (scaleRun A (-last) low).2
  let ad := (addRun A (a::p.dropLast) (scaleRun A (-last) low).1).2
  have x : Within (.fst (.snd .arg)) e (wordTree p) 4 := Within.arg.right.left
  have first := trim_counted x
  have rest := after_trim_counted A B low p a fit
  have run := Within.app Within.lam first rest
  have w := step_book A B p last
  have work : wordWork B*(sc+ad)≤reduceWork B*(sc+ad) :=
    Nat.mul_le_mul_right _ (by unfold reduceWork; omega)
  refine run.mono ?_
  change 1 + (4+30*p.length+10) +
    (wordWork B*(sc+ad)+p.length*(15*B+18)+83*width last+feeBook B+300*B+400) + 1
    ≤ reduceWork B*(sc+ad+stepFee A p last)
  rw [Nat.mul_add (reduceWork B) (sc+ad) (stepFee A p last)]
  have add := Nat.mul_add p.length (15*B+18) 30
  change p.length * (15*B+48) = _ at add
  rw [Nat.mul_comm 30 p.length]
  omega

theorem step_counted {M L P X ρ : T} {A B i j k l : ℕ} {low p : Word} {a : ℤ}
    (m : Within M ρ (num A) i) (lo : Within L ρ (wordTree low) j)
    (q : Within P ρ (wordTree p) k) (x : Within X ρ (integer a) l)
    (fit : (stepRun A low p a).2.size≤B) :
    Within (stepCode M L P X) ρ (runTree wordTree (stepRun A low p a))
      (i+j+k+l+reduceWork B*(stepRun A low p a).2+6) :=
  (Within.app (Within.mk Within.literal m) (Within.mk lo (Within.mk q x))
    (step_loop A B low p a fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.step_counted
