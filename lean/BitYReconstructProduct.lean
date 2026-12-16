module

public import BitYReconstructMultiply

@[expose] public section

/-! The sequential ordered product moves its accumulator to the next
factor. Each call charges the actual widths of that factor and the
accumulator reaching it. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run productRun multiplyRun)

set_option maxRecDepth 23000
set_option maxHeartbeats 5600000

def productAfter : T :=
  let A := T.fst (.snd (.snd .outer))
  let rest := T.snd (.fst (.fst .outer))
  let mult := T.arg
  let next := T.app (.snd .outer) (.mk rest (.fst mult))
  .app (.lam billThree) (.mk next (.mk (.snd mult) (suc A)))

def productLoop : T :=
  let A := T.fst .outer
  let low := T.snd .outer
  let args := T.fst .arg
  let acc := T.snd .arg
  let mult := multiplyCode A low acc (.fst args)
  .branch args (.mk acc (suc A)) (.app (.lam productAfter) mult)

def productCode (M L P X : T) :=
  T.app (.mk (.literal productLoop) (.mk M L)) (.mk P X)

def productEnv (A : ℕ) (low : Word) (args : List Word) (start : Word) :=
  push (.pair (listTree wordTree args) (wordTree start)) productLoop (.pair (num A) (wordTree low))

theorem product_after_counted (A B : ℕ) (low head : Word) (rest : List Word) (start : Word)
    (next : Within productLoop (productEnv A low rest (multiplyRun A low start head).1)
      (runTree wordTree (productRun A low rest (multiplyRun A low start head).1))
      (multiplyWork B*(productRun A low rest (multiplyRun A low start head).1).2))
    (fit : (productRun A low (head::rest) start).2.size≤B) :
    Within productAfter
      (push (runTree wordTree (multiplyRun A low start head)) productAfter (productEnv A low (head::rest) start))
      (runTree wordTree (productRun A low (head::rest) start))
      (multiplyWork B*(productRun A low rest (multiplyRun A low start head).1).2+200*B+200) := by
  let v := multiplyRun A low start head
  let t := productRun A low rest v.1
  let e := push (runTree wordTree v) productAfter (productEnv A low (head::rest) start)
  have sm {w : ℕ} (h : w≤v.2+t.2+(A+1)) : w.size≤B := (Nat.size_le_size h).trans fit
  have m : Within (.fst (.snd (.snd .outer))) e (num A) 6 := Within.outer.right.right.left
  have old : Within (.snd .outer) e (.pair productLoop (.pair (num A) (wordTree low))) 4 :=
    Within.outer.right
  have rest' : Within (.snd (.fst (.fst .outer))) e (listTree wordTree rest) 6 :=
    Within.outer.left.left.right
  have result : Within (.fst .arg) e (wordTree v.1) 3 := Within.arg.left
  have fee : Within (.snd .arg) e (num v.2) 3 := Within.arg.right
  have child := Within.app old (Within.mk rest' result) next
  have bill := bill_three (wordTree t.1) e (a:=v.2) (b:=t.2) (c:=A+1)
    (sm (by omega)) (sm (by omega)) (sm (by omega)) (sm (by omega))
  have close := Within.app Within.lam
    (Within.mk child (Within.mk fee (suc_small m (sm (w:=A) (by omega))))) bill
  exact close.mono (by omega)

theorem product_loop_counted (A B : ℕ) (low : Word) (args : List Word) (start : Word)
    (fit : (productRun A low args start).2.size≤B) :
    Within productLoop (productEnv A low args start) (runTree wordTree (productRun A low args start))
      (multiplyWork B*(productRun A low args start).2) := by
  induction args generalizing start with
  | nil =>
    let e := productEnv A low [] start
    have left : Within (.fst .arg) e .nil 3 := Within.arg.left
    have right : Within (.snd .arg) e (wordTree start) 3 := Within.arg.right
    have m : Within (.fst .outer) e (num A) 4 := Within.outer.left
    have small := (Nat.size_le_size (Nat.le_succ A)).trans fit
    have bound := word_book B
    have disk := Nat.le_mul_of_pos_right (multiplyWork B) (show 0<A+1 by omega)
    refine (Within.no left (Within.mk right (suc_small m small))).mono ?_
    change _≤multiplyWork B*(A+1)
    unfold multiplyWork at *
    omega
  | cons a args ih =>
    let e := productEnv A low (a::args) start
    let m := multiplyRun A low start a
    let t := productRun A low args m.1
    have b : (m.2+t.2+(A+1)).size≤B := fit
    have wm : m.2.size≤B := (Nat.size_le_size (show m.2≤m.2+t.2+(A+1) by omega)).trans b
    have wt : t.2.size≤B := (Nat.size_le_size (show t.2≤m.2+t.2+(A+1) by omega)).trans b
    have A' : Within (.fst .outer) e (num A) 4 := Within.outer.left
    have l : Within (.snd .outer) e (wordTree low) 4 := Within.outer.right
    have p : Within (.snd .arg) e (wordTree start) 3 := Within.arg.right
    have q : Within (.fst (.fst .arg)) e (wordTree a) 4 := Within.arg.left.left
    have got := multiply_counted A' l p q wm
    have after := product_after_counted A B low a args start (ih m.1 wt) fit
    have all := Within.yes (a:=.mk (.snd .arg) (suc (.fst .outer))) Within.arg.left
      (Within.app Within.lam got after)
    have book := word_book B
    have extra := Nat.le_mul_of_pos_right (multiplyWork B) (show 0<A+1 by omega)
    refine all.mono ?_
    change _≤multiplyWork B*(m.2+t.2+(A+1))
    rw [Nat.mul_add,Nat.mul_add]
    dsimp only [m,t] at *
    unfold multiplyWork at *
    omega

theorem product_counted {M L P X ρ : T} {A B i j k l : ℕ} {low start : Word} {args : List Word}
    (m : Within M ρ (num A) i) (lo : Within L ρ (wordTree low) j)
    (x : Within P ρ (listTree wordTree args) k) (y : Within X ρ (wordTree start) l)
    (fit : (productRun A low args start).2.size≤B) :
    Within (productCode M L P X) ρ (runTree wordTree (productRun A low args start))
      (i+j+k+l+multiplyWork B*(productRun A low args start).2+6) :=
  (Within.app (Within.mk Within.literal (Within.mk m lo)) (Within.mk x y)
    (product_loop_counted A B low args start fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.product_counted
