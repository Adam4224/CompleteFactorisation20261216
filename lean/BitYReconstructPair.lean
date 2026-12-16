module

public import BitYReconstructExpand
public import BitYReconstructProduct

@[expose] public section

noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}

def pairWords (p : Word × Word) := T.pair (wordTree p.1) (wordTree p.2)

def productsFinish : T :=
  let p := T.arg.fst
  let q := T.arg.snd.fst
  let a := T.arg.snd.snd.fst
  let b := T.arg.snd.snd.snd
  .mk (.mk p.fst q.fst) (plus (plus (plus a p.snd) q.snd) b)

def resultTree (p q : Run Word) (a b : ℕ) :=
  T.pair (runTree wordTree p) (.pair (runTree wordTree q) (.pair (num a) (num b)))

theorem finish_pair (p q : Run Word) (a b : ℕ) (ρ : T) (fit : (a+p.2+q.2+b).size≤B) :
    Within productsFinish (push (resultTree p q a b) productsFinish ρ)
      (runTree pairWords ((p.1,q.1),a+p.2+q.2+b)) (240*B+140) := by
  let e := push (resultTree p q a b) productsFinish ρ
  have t : Within .arg e (resultTree p q a b) 2 := .arg
  have w {n : ℕ} (h : n≤a+p.2+q.2+b) : n.size≤B := (Nat.size_le_size h).trans fit
  have n : Within T.arg.snd.snd.fst e (num a) 5 := t.snd.snd.fst
  have l : Within T.arg.fst.snd e (num p.2) 4 := t.fst.snd
  have r : Within T.arg.snd.fst.snd e (num q.2) 5 := t.snd.fst.snd
  have m : Within T.arg.snd.snd.snd e (num b) 5 := t.snd.snd.snd
  have y := plus_small n l (w (by omega)) (w (by omega))
  have z := plus_small y r (w (by omega)) (w (by omega))
  exact (Within.mk (t.fst.fst.mk t.snd.fst.fst) (plus_small z m (w (by omega))
    (w (by omega)))).mono (by omega)

def productsLast : T :=
  let e := T.outer.fst
  let A := e.fst
  let low := e.snd.snd.fst
  let one := T.arg.snd.fst
  let p := productCode A low T.arg.fst.fst one
  let q := productCode A low T.arg.snd.snd.fst one
  .app (.lam productsFinish) (.mk p (.mk q (.mk T.arg.fst.snd T.arg.snd.snd.snd)))

def productData (A : ℕ) (a : ℤ) (low : Word) (n : ℕ) (xs : List Atom) :=
  T.pair (num A) (.pair (integer a) (.pair (wordTree low)
    (.pair (num low.length) (.pair (num n) (listTree coordTree xs)))))

def finalData (first : Run (List Word)) (one : Word) (second : List Word) (fee : ℕ) :=
  T.pair (runTree (listTree wordTree) first) (.pair (wordTree one) (.pair (listTree wordTree second) (num fee)))

def paired (A : ℕ) (low : Word) (first : Run (List Word)) (one : Word) (second : List Word) (fee : ℕ) :=
  let p := productRun A low first.1 one
  let q := productRun A low second one
  ((p.1,q.1),first.2+p.2+q.2+fee)

theorem pair_counted (A n : ℕ) (a : ℤ) (low : Word) (xs : List Atom) (first : Run (List Word))
    (one : Word) (second : List Word) (fee : ℕ) (body ρ : T)
    (fit : (paired A low first one second fee).2.size≤B) :
    Within productsLast (push (finalData first one second fee) productsLast
      (push (productData A a low n xs) body ρ))
      (runTree pairWords (paired A low first one second fee))
      (multiplyWork B*(productRun A low first.1 one).2+
        multiplyWork B*(productRun A low second one).2+240*B+250) := by
  let e := push (finalData first one second fee) productsLast (push (productData A a low n xs) body ρ)
  let p := productRun A low first.1 one
  let q := productRun A low second one
  change (first.2+p.2+q.2+fee).size≤B at fit
  have w {m : ℕ} (h : m≤first.2+p.2+q.2+fee) : m.size≤B := (Nat.size_le_size h).trans fit
  have m : Within T.outer.fst.fst e (num A) 5 := Within.outer.fst.fst
  have l : Within T.outer.fst.snd.snd.fst e (wordTree low) 7 := Within.outer.fst.snd.snd.fst
  have t : Within .arg e (finalData first one second fee) 2 := .arg
  have s : Within T.arg.snd.fst e (wordTree one) 4 := t.snd.fst
  have x := product_counted (args:=first.1) m l t.fst.fst s (w (by change p.2≤_; omega))
  have y := product_counted (args:=second) m l t.snd.snd.fst s (w (by change q.2≤_; omega))
  exact (Within.app .lam (x.mk (y.mk (t.fst.snd.mk t.snd.snd.snd)))
    (finish_pair p q first.2 fee e fit)).mono (by omega)

end BitYReconstruct
#print axioms BitYReconstruct.pair_counted
