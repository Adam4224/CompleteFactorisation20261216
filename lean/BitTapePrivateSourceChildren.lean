module

public import BitTapePrivateSourceHeader
public import BitYPublicChildSlope
public import BitYFlagGateSlope

@[expose] public section

/-! Child requests carry the exact incident slope. A continuation
stores the remaining child labels and the accumulated word. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYPre (pred_visit)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open FifthSourceIncidence (pointSlope)
open BitYPublic.Children (slopeCode slopeFee)
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
variable {N : ℕ}

def appendBody : T := .branch .arg .outer (.mk (.fst .arg) (.app .self (.snd .arg)))
def append (x y : T) := T.app (.mk (.literal appendBody) y) x

theorem append_body (x y : Word) : Call (.pair appendBody (Log.wordTree y)) (Log.wordTree x)
    (Log.wordTree (x++y)) (20*x.length+10) := by
  induction x with
  | nil => exact Call.body ((Within.arg.no Within.outer).mono (by decide))
  | cons a xs ih =>
    apply Call.body
    have e : Within .arg (TreeIO.frame appendBody (Log.wordTree (a::xs)) (Log.wordTree y))
        (.pair (Log.atomTree a) (Log.wordTree xs)) 2 := Within.arg
    refine (e.yes (e.left.mk (ih.run Within.self e.right))).mono ?_
    rw [List.length_cons]
    omega

theorem append_run {p q ρ : T} {i j : ℕ} {x y : Word}
    (a : Within p ρ (Log.wordTree x) i) (b : Within q ρ (Log.wordTree y) j) :
    Within (append p q) ρ (Log.wordTree (x++y)) (i+j+20*x.length+14) :=
  ((append_body x y).run (Within.mk Within.literal b) a).mono (by omega)

def paidEvent (a b : ℕ) (out : T) := T.pair (num a) (.pair (num b) out)
def eventExpr (a b out : T) := T.mk a (.mk b out)
def qualified (out : T) := eventExpr (.literal (num 1)) (.literal (num 1)) out

def tagged (j : ℕ) (p K : T) := T.mk (.literal (.tag j)) (.mk p K)

def childBody : T :=
  let w := T.fst .arg
  let data := w.fst
  let atom := w.snd.fst
  let qs := w.snd.snd.fst
  let rest := w.snd.snd.snd
  let q := qs.fst
  let v := atom.snd.fst
  let K := T.snd .arg
  let next := T.mk data (.mk atom (.mk qs.snd (.mk (.app predCode rest.fst) rest.snd)))
  let key := T.mk data.fst.fst (.mk q (.app (.app slopeCode q) v))
  tagged 0 key (.mk next K)

def childCode := T.pair childBody .nil

theorem child_call (data K : T) (a : Atom) (q m : ℕ) (qs : List ℕ) (acc : Word) (hq : 0<q) :
    Call childCode (.pair (waiting data a (q::qs) (m+1) acc) K)
      (requestState (childRequest data.left.left q (pointSlope q a.point))
        (.pair (waiting data a qs m acc) K)) (slopeFee a.point q+15*(m+1).size+100) := by
  apply Call.body
  let e := TreeIO.frame childBody (.pair (waiting data a (q::qs) (m+1) acc) K) .nil
  have z : Within .arg e (.pair (waiting data a (q::qs) (m+1) acc) K) 2 := Within.arg
  have w := z.left
  have dat := w.left
  have a₀ := w.right.left
  have q₀ := w.right.right.left.left
  have qs₀ := w.right.right.left.right
  have m₀ := w.right.right.right.left
  have acc₀ := w.right.right.right.right
  have prev := pred_visit m₀
  rw [Nat.add_sub_cancel] at prev
  have h := BitYPublic.Children.slope (v:=a.point) hq q₀ a₀.right.left
  have sh := dat.mk (a₀.mk (qs₀.mk (prev.mk acc₀)))
  have key := dat.fst.fst.mk (q₀.mk h)
  exact (Within.mk Within.literal (key.mk (sh.mk z.right))).mono (by omega)

def acceptChildBody : T :=
  let o := T.fst .arg
  let w := T.fst (.snd .arg)
  let data := w.fst
  let node := w.snd.fst
  let labels := w.snd.snd.fst
  let m := w.snd.snd.snd.fst
  let acc := w.snd.snd.snd.snd
  let ks := T.snd (.snd .arg)
  tagged 2 (.mk data (.mk node (.mk labels (.mk m (append acc o.snd))))) ks

def acceptChildCode := T.pair acceptChildBody .nil

theorem child_ok (data K : T) (a : Atom) (m : ℕ) (qs : List ℕ) (acc w : Word) :
    Call acceptChildCode (.pair (outTree (.row w : Outcome N Word)) (.pair (waiting data a qs m acc) K))
      (childrenState (waiting data a qs m (acc++w)) K) (20*acc.length+130) := by
  apply Call.body
  let e := TreeIO.frame acceptChildBody
    (.pair (outTree (.row w : Outcome N Word)) (.pair (waiting data a qs m acc) K)) .nil
  have z : Within .arg e _ 2 := Within.arg
  have q := z.right.left
  have more := q.left.mk (q.right.left.mk (q.right.right.left.mk
    (q.right.right.right.left.mk (append_run q.right.right.right.right z.left.right))))
  exact (Within.mk Within.literal (more.mk z.right.right)).mono (by omega)

end BitTape.Private.Source
