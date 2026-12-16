module

public import BitYReconstructOrder
public import BitYReconstructWordSupport

@[expose] public section

/-! Polynomial subtraction, retaining the one scaling and addition with
their original debit. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitPublicOrderClock (Run addRun scaleRun)
open BitPublicLiftClock (subRun)
open LiteralPublicOrder (Word)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

def subFinish : T :=
  let old := T.fst .outer
  let fee := T.fst old
  let p := T.snd old
  let scaled := T.arg
  let out := addWord fee p (.fst scaled)
  .app (.lam billThree) (.mk out (.mk (.snd scaled) (natural 0)))

def subLoop : T :=
  .app (.lam subFinish) (scaleCode (.fst .arg) (signed (-1)) .outer)

def subCode (M P Q : T) :=
  T.app (.mk (.literal subLoop) Q) (.mk M P)

theorem sub_allowance (B : ℕ) : 180*B+150≤wordWork B := by
  unfold wordWork itemWork loopOver feeBook
  nlinarith

theorem sub_body (A B : ℕ) (p q : Word) (fit : (subRun A p q).2.size≤B) :
    Within subLoop (push (.pair (num A) (wordTree p)) subLoop (wordTree q))
      (runTree wordTree (subRun A p q)) (2*wordWork B*(subRun A p q).2) := by
  let e := push (.pair (num A) (wordTree p)) subLoop (wordTree q)
  let scaled := scaleRun A (-1) q
  let added := addRun A p scaled.1
  have book {t : ℕ} (h : t≤scaled.2+added.2) : t.size≤B := (Nat.size_le_size h).trans fit
  have m : Within (.fst .arg) e (num A) 3 := Within.arg.left
  have r : Within .outer e (wordTree q) 3 := Within.outer
  have s : Within (scaleCode (.fst .arg) (signed (-1)) .outer) e (runTree wordTree scaled)
      (10+wordWork B*scaled.2) :=
    scale_counted m (Within.literal (y:=integer (-1))) r (book (t:=scaled.2) (by omega))
  let e' := push (runTree wordTree scaled) subFinish e
  have a : Within (.fst (.fst .outer)) e' (num A) 5 := Within.outer.left.left
  have l : Within (.snd (.fst .outer)) e' (wordTree p) 5 := Within.outer.left.right
  have r' : Within (.fst .arg) e' (wordTree scaled.1) 3 := Within.arg.left
  have sc : Within (.snd .arg) e' (num scaled.2) 3 := Within.arg.right
  have ad : Within (addWord (.fst (.fst .outer)) (.snd (.fst .outer)) (.fst .arg)) e'
      (runTree wordTree added) (5+5+3+wordWork B*added.2+5) :=
    add_counted a l r' (book (t:=added.2) (by omega))
  have fees := bill_three (wordTree added.1) e' (a:=scaled.2) (b:=added.2) (c:=0)
    (book (by omega)) (book (by omega)) (book (by omega)) (book (by omega))
  simp only [Nat.add_zero] at fees
  have rest := Within.app Within.lam (Within.mk ad (Within.mk sc (Within.literal (y:=num 0)))) fees
  have total := Within.app Within.lam s rest
  have pos : 0 < scaled.2+added.2 := by
    rw [show scaled.2=(scaleRun A (-1) q).2 from rfl,scale_as_map,mapBill_sum]
    omega
  have bill := Nat.le_mul_of_pos_right (wordWork B) pos
  have overhead := (sub_allowance B).trans bill
  refine total.mono ?_
  change _≤2*wordWork B*(scaled.2+added.2)
  rw [show 2*wordWork B=wordWork B+wordWork B by omega,Nat.add_mul]
  rw [Nat.mul_add (wordWork B) scaled.2 added.2] at overhead ⊢
  omega

theorem sub_counted {M P Q ρ : T} {A B i j k : ℕ} {p q : Word}
    (m : Within M ρ (num A) i) (l : Within P ρ (wordTree p) j) (r : Within Q ρ (wordTree q) k)
    (fit : (subRun A p q).2.size≤B) :
    Within (subCode M P Q) ρ (runTree wordTree (subRun A p q))
      (i+j+k+2*wordWork B*(subRun A p q).2+5) :=
  (Within.app (Within.mk Within.literal r) (Within.mk m l) (sub_body A B p q fit)).mono (by omega)

end BitYReconstruct
