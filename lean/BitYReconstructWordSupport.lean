module

public import BitYReconstructLists
public import BitYScalarProduct

@[expose] public section

/-! List support for the integral order arithmetic. Take the last
coefficient and its preceding word together in one suffix pass. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)

set_option maxRecDepth 18000
set_option maxHeartbeats 3800000

def measureWord (P : T) := T.app (.lam sizeOfListBody) P

theorem word_length {P ρ : T} {p : Word} {i B : ℕ} (h : Within P ρ (wordTree p) i)
    (fit : p.length.size≤B) :
    Within (measureWord P) ρ (num p.length) (i+p.length*(15*B+18)+6) := by
  have r := list_repr (R:=RI) (enc:=integer) (fun _ => rfl) p
  exact (Within.app Within.lam h (BitYScalar.length_counted r fit ρ)).mono (by omega)

def trimJoin : T := .mk (.mk (.fst (.fst .outer)) (.fst .arg)) (.snd .arg)

def trimLoop : T :=
  .branch .arg (.literal (.pair .nil (integer 0)))
    (.branch (.snd .arg)
      (.mk (.literal .nil) (.fst .arg))
      (.app (.lam trimJoin) (.app .self (.snd .arg))))

def trimResult (p : Word) := T.pair (wordTree p.dropLast) (integer (p.getLast?.getD 0))
def trimWord (p : T) := T.app (.lam trimLoop) p

theorem trim_loop (p : Word) (ρ : T) :
    Within trimLoop (push (wordTree p) trimLoop ρ) (trimResult p) (30*p.length+8) := by
  induction p with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons a p ih =>
    cases p with
    | nil =>
      exact (Within.yes Within.arg (Within.no Within.arg.right (Within.mk Within.literal Within.arg.left))).mono
        (by simp)
    | cons b p =>
      let e := push (wordTree (a::b::p)) trimLoop ρ
      have t : Within (.snd .arg) e (wordTree (b::p)) 3 := Within.arg.right
      have r := Within.app Within.self t ih
      let e' := push (trimResult (b::p)) trimJoin e
      have hd : Within (.fst (.fst .outer)) e' (integer a) 5 := Within.outer.left.left
      have short : Within (.fst .arg) e' (wordTree (b::p).dropLast) 3 := Within.arg.left
      have last : Within (.snd .arg) e' (integer ((b::p).getLast?.getD 0)) 3 := Within.arg.right
      have join : Within trimJoin e' (trimResult (a::b::p)) 13 := by
        simp only [trimJoin,trimResult,List.dropLast_cons_cons,List.getLast?_cons_cons,listTree_cons]
        exact Within.mk (Within.mk hd short) last
      refine (Within.yes Within.arg (Within.yes t (Within.app Within.lam r join))).mono ?_
      simp only [List.length_cons,Nat.mul_add]
      omega

theorem trim_counted {P ρ : T} {p : Word} {i : ℕ} (h : Within P ρ (wordTree p) i) :
    Within (trimWord P) ρ (trimResult p) (i+30*p.length+10) :=
  (Within.app Within.lam h (trim_loop p ρ)).mono (by omega)

def pred (n : T) := T.app predCode n

theorem pred_apply {P ρ : T} {n i : ℕ} (h : Within P ρ (num n) i) :
    Within (pred P) ρ (num (n-1)) (i+15*n.size+6) := by
  obtain ⟨r,hr,e⟩ := h
  exact Within.mono (BitYArithmetic.pred_counted e) (by omega)

def copiesLoop : T :=
  .branch .arg (.literal .nil) (.mk .outer (.app .self (pred .arg)))

def copiesCode (n v : T) := T.app (.mk (.literal copiesLoop) v) n

theorem copies_loop {X : Type*} (enc : X → T) (a : X) (n B : ℕ) (small : n.size≤B) :
    Within copiesLoop (push (num n) copiesLoop (enc a))
      (listTree enc (List.replicate n a)) (n*(15*B+22)+4) := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul,zero_add,List.replicate_zero,listTree_nil,num_zero,copiesLoop]
    exact Within.no Within.arg Within.literal
  | succ n ih =>
    let e := push (num (n+1)) copiesLoop (enc a)
    have q : Within .arg e (num (n+1)) 2 := Within.arg
    have next : Within (pred .arg) e (num n) (2+15*(n+1).size+6) := by
      simpa only [Nat.add_sub_cancel] using pred_apply q
    have w : n.size≤B := (Nat.size_le_size (Nat.le_succ n)).trans small
    have tail := Within.app Within.self next (ih w)
    refine (Within.positive (a:=.literal .nil) q (Nat.succ_pos n)
      (Within.mk Within.outer tail)).mono ?_
    simp only [Nat.add_mul,one_mul]
    omega

theorem copies_counted {X : Type*} (enc : X → T) (a : X)
    {M V ρ : T} {n B i j : ℕ} (m : Within M ρ (num n) i) (v : Within V ρ (enc a) j)
    (small : n.size≤B) :
    Within (copiesCode M V) ρ (listTree enc (List.replicate n a)) (i+j+n*(15*B+22)+7) :=
  (Within.app (Within.mk Within.literal v) m (copies_loop enc a n B small)).mono (by omega)

def billThree : T :=
  .mk (.fst (.fst .arg))
    (plus (plus (.fst (.snd .arg)) (.snd (.fst .arg))) (.snd (.snd .arg)))

theorem bill_three (x ρ : T) {a b c B : ℕ}
    (ha : a.size≤B) (hb : b.size≤B) (hc : c.size≤B) (hab : (a+b).size≤B) :
    Within billThree (push (.pair (.pair x (num b)) (.pair (num a) (num c))) billThree ρ)
      (.pair x (num (a+b+c))) (160*B+80) := by
  let e := push (.pair (.pair x (num b)) (.pair (num a) (num c))) billThree ρ
  have aa : Within (.fst (.snd .arg)) e (num a) 4 := Within.arg.right.left
  have bb : Within (.snd (.fst .arg)) e (num b) 4 := Within.arg.left.right
  have cc : Within (.snd (.snd .arg)) e (num c) 4 := Within.arg.right.right
  have h := plus_small (plus_small aa bb ha hb) cc hab hc
  exact (Within.mk Within.arg.left.left h).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.trim_counted
#print axioms BitYReconstruct.copies_counted
