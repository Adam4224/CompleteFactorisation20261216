module

public import BitYReconstructStep

@[expose] public section

/-! Horner reduction builds its zero word once and then consumes one
input coefficient per call. The monic modulus is shared by all steps. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run reduceRun stepRun)

set_option maxRecDepth 20000
set_option maxHeartbeats 5600000

def reduceInit : T :=
  let A := T.fst (.snd (.snd .outer))
  .mk (copiesCode .arg (signed 0)) (times (suc A) (suc .arg))

def reduceAfter : T :=
  let A := T.fst (.snd (.snd .outer))
  let low := T.snd (.snd (.snd .outer))
  let a := T.fst (.fst .outer)
  let step := stepCode A low (.fst .arg) a
  .app (.lam billThree) (.mk step (.mk (.snd .arg) (suc A)))

def reduceLoop : T :=
  .branch .arg (.app (.lam reduceInit) (measureWord (.snd .outer)))
    (.app (.lam reduceAfter) (.app .self (.snd .arg)))

def reduceCode (M L P : T) := T.app (.mk (.literal reduceLoop) (.mk M L)) P

def reduceEnv (A : ℕ) (low p : Word) :=
  push (wordTree p) reduceLoop (.pair (num A) (wordTree low))

theorem reduce_init_counted (A B : ℕ) (low : Word)
    (fit : ((A+1)*(low.length+1)).size≤B) :
    Within reduceInit (push (num low.length) reduceInit (reduceEnv A low []))
      (runTree wordTree (reduceRun A low [])) (low.length*(15*B+22)+feeBook B) := by
  let e := push (num low.length) reduceInit (reduceEnv A low [])
  have m : Within (.fst (.snd (.snd .outer))) e (num A) 6 := Within.outer.right.right.left
  have l : Within .arg e (num low.length) 2 := Within.arg
  have w {x : ℕ} (h : x≤(A+1)*(low.length+1)) : x.size≤B := (Nat.size_le_size h).trans fit
  have ha : A+1≤(A+1)*(low.length+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hl : low.length+1≤(A+1)*(low.length+1) := Nat.le_mul_of_pos_left _ (by omega)
  have r := copies_counted integer 0 l Within.literal (w ((Nat.le_succ _).trans hl))
  have times' := times_small (suc_small m (w ((Nat.le_succ _).trans ha)))
    (suc_small l (w ((Nat.le_succ _).trans hl))) (w ha) (w hl)
  exact (Within.mk r times').mono (by unfold feeBook; nlinarith)

theorem reduce_after_counted (A B : ℕ) (low p : Word) (a : ℤ)
    (fit : (reduceRun A low (a::p)).2.size≤B) :
    Within reduceAfter (push (runTree wordTree (reduceRun A low p)) reduceAfter (reduceEnv A low (a::p)))
      (runTree wordTree (reduceRun A low (a::p)))
      (reduceWork B*(stepRun A low (reduceRun A low p).1 a).2+200*B+200) := by
  let v := reduceRun A low p
  let e := push (runTree wordTree v) reduceAfter (reduceEnv A low (a::p))
  let b := (stepRun A low v.1 a).2
  have cut {u : ℕ} (h : u≤v.2+b+(A+1)) : u.size≤B := (Nat.size_le_size h).trans fit
  have m : Within (.fst (.snd (.snd .outer))) e (num A) 6 := Within.outer.right.right.left
  have low' : Within (.snd (.snd (.snd .outer))) e (wordTree low) 6 := Within.outer.right.right.right
  have a' : Within (.fst (.fst .outer)) e (integer a) 5 := Within.outer.left.left
  have prev : Within (.fst .arg) e (wordTree v.1) 3 := Within.arg.left
  have fee : Within (.snd .arg) e (num v.2) 3 := Within.arg.right
  have call := step_counted m low' prev a' (cut (u:=b) (by omega))
  have base := suc_small m (cut (u:=A) (by omega))
  have bill := bill_three (wordTree (stepRun A low v.1 a).1) e (a:=v.2) (b:=b) (c:=A+1)
    (cut (by omega)) (cut (by omega)) (cut (by omega)) (cut (by omega))
  exact (Within.app Within.lam (Within.mk call (Within.mk fee base)) bill).mono (by dsimp only [v,b]; omega)

theorem reduce_loop_counted (A B : ℕ) (low p : Word) (fit : (reduceRun A low p).2.size≤B) :
    Within reduceLoop (reduceEnv A low p) (runTree wordTree (reduceRun A low p))
      (reduceWork B*(reduceRun A low p).2) := by
  induction p with
  | nil =>
    let e := reduceEnv A low []
    have l : Within (.snd .outer) e (wordTree low) 4 := Within.outer.right
    have f : (low.length+1)≤(A+1)*(low.length+1) := Nat.le_mul_of_pos_left _ (by omega)
    have g : low.length≤(A+1)*(low.length+1) := (Nat.le_succ _).trans f
    have h := word_length l ((Nat.size_le_size g).trans fit)
    have init := reduce_init_counted A B low fit
    have work := Within.app Within.lam h init
    let d := (A+1)*(low.length+1)
    have dpos : 0<d := by unfold d; positivity
    change low.length≤d at g
    have t := Nat.mul_le_mul_right (30*B+40) g
    rw [Nat.mul_comm d (30*B+40), Nat.mul_comm low.length (30*B+40)] at t
    have s := Nat.le_mul_of_pos_right (feeBook B+20) dpos
    have big : (30*B+40 + (feeBook B+20))*d≤reduceWork B*d := by
      apply Nat.mul_le_mul_right
      unfold reduceWork wordWork itemWork loopOver
      omega
    refine (Within.no Within.arg work).mono ?_
    change _≤reduceWork B*d
    have eq := Nat.mul_add low.length (15*B+18) (15*B+22)
    rw [show 15*B+18+(15*B+22)=30*B+40 by omega] at eq
    rw [Nat.mul_comm low.length (30*B+40)] at eq
    rw [Nat.add_mul] at big
    omega
  | cons a p ih =>
    let v := reduceRun A low p
    let b := (stepRun A low v.1 a).2
    have f : (v.2+b+(A+1)).size≤B := fit
    have small : v.2.size≤B := (Nat.size_le_size (show v.2≤v.2+b+(A+1) by omega)).trans f
    let e := reduceEnv A low (a::p)
    have t : Within (.snd .arg) e (wordTree p) 3 := Within.arg.right
    have r := Within.app Within.self t (ih small)
    have next := reduce_after_counted A B low p a fit
    have h := Within.yes (a:=.app (.lam reduceInit) (measureWord (.snd .outer))) Within.arg
      (Within.app Within.lam r next)
    have w := word_book B
    have cap := Nat.le_mul_of_pos_right (reduceWork B) (show 0<A+1 by omega)
    refine h.mono ?_
    change _≤reduceWork B*(v.2+b+(A+1))
    rw [Nat.mul_add,Nat.mul_add]
    dsimp only [v,b] at *
    unfold reduceWork at *
    omega

theorem reduce_counted {M L P ρ : T} {A B i j k : ℕ} {low p : Word}
    (m : Within M ρ (num A) i) (lo : Within L ρ (wordTree low) j)
    (q : Within P ρ (wordTree p) k) (fit : (reduceRun A low p).2.size≤B) :
    Within (reduceCode M L P) ρ (runTree wordTree (reduceRun A low p))
      (i+j+k+reduceWork B*(reduceRun A low p).2+5) :=
  (Within.app (Within.mk Within.literal (Within.mk m lo)) q (reduce_loop_counted A B low p fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.reduce_counted
