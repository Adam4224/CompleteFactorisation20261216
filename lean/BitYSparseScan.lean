module

public import BitYSparseInverse

@[expose] public section

/-! Clocked recovery on coefficient lists. A common visit allowance per
source work unit covers a word operation, bounded binary counters and
tree control. It is independent of the tape length except for bit sizes. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
abbrev TapeRep (w : ℕ) := RL (RPacked w)
def unitTime (w B : ℕ) :=
  4096*(tick B+packCost w+productCost w+inverseCost w+zeroCost w+1)
variable {a b : Tape w}

open BitSparsePaidScan (take append)
def copyTail : T := receipt (.mk (.fst (.snd (index 1))) (.fst .arg)) (plus (fee .arg) (lit 3))
def copyBody : T := .branch (.fst .arg) (receipt (lit 0) (lit 1))
  (.branch (.snd .arg) (receipt (lit 0) (lit 1))
    (.app (.lam copyTail)
      (.app .self (.mk (.app predCode (.fst .arg)) (.snd (.snd .arg))))))

theorem copy_body (ha : TapeRep w a x) (hn : n≤B) (ok : (take n a).work≤B) (ρ : T) :
    ∃ u,Within copyBody (push (.pair (num n) x) copyBody ρ) (paid u (take n a).work)
      ((take n a).work*unitTime w B) ∧ TapeRep w (take n a).value u := by
  induction n generalizing a x with
  | zero =>
    rw [num_zero]
    refine ⟨.nil,(Within.arg.left.no (paid_eval .literal .literal)).mono ?_,rfl⟩
    change _ ≤ 1*unitTime w B
    unfold unitTime
    omega
  | succ n ih =>
    cases a with
    | nil =>
      change x=.nil at ha
      subst x
      refine ⟨.nil,(Within.arg.left.positive (Nat.succ_pos n)
        (Within.arg.right.no (paid_eval .literal .literal))).mono ?_,rfl⟩
      change _ ≤ 1*unitTime w B
      unfold unitTime
      omega
    | cons d a =>
      obtain ⟨u,x,rfl,hu,hx⟩ := ha
      change (take n a).work+3≤B at ok
      obtain ⟨v,ev,hv⟩ := ih hx (by omega) (by omega)
      let args := T.pair (num (n+1)) (.pair u x)
      let env := push args copyBody ρ
      let out := push (paid v (take n a).work) copyTail env
      have pair := idx 1 args (env:=out) rfl
      have recd := (Within.self (x:=args)).app
        ((predB Within.arg.left hn).mk Within.arg.right.right) ev
      have ret := paid_eval (pair.right.left.mk Within.arg.left)
        (plusB Within.arg.right.left .literal ok)
      refine ⟨_,(Within.arg.left.positive (Nat.succ_pos n) (Within.arg.right.yes
        (Within.lam.app recd ret))).mono ?_,_,_,rfl,hu,hv⟩
      change _ ≤ ((take n a).work+3)*unitTime w B
      rw [Nat.add_mul]
      unfold unitTime
      omega

def appendTail : T := receipt (.mk (.fst (.fst (index 1))) (.fst .arg)) (plus (fee .arg) (lit 3))
def appendBody : T := .branch (.fst .arg) (receipt (.snd .arg) (lit 1))
  (.app (.lam appendTail) (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))

theorem append_body (ha : TapeRep w a x) (hb : TapeRep w b y)
    (ok : (append a b).work≤B) (ρ : T) :
    ∃ u,Within appendBody (push (.pair x y) appendBody ρ) (paid u (append a b).work)
      ((append a b).work*unitTime w B) ∧ TapeRep w (append a b).value u := by
  induction a generalizing x with
  | nil =>
    change x=.nil at ha
    subst x
    refine ⟨y,(Within.arg.left.no (paid_eval Within.arg.right .literal)).mono ?_,hb⟩
    change _ ≤ 1*unitTime w B
    unfold unitTime
    omega
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    change (append a b).work+3≤B at ok
    obtain ⟨v,ev,hv⟩ := ih hx (by omega)
    let args := T.pair (.pair u x) y
    let env := push args appendBody ρ
    let out := push (paid v (append a b).work) appendTail env
    have pair := idx 1 args (env:=out) rfl
    have recd := (Within.self (x:=args)).app (Within.arg.left.right.mk Within.arg.right) ev
    have ret := paid_eval (pair.left.left.mk Within.arg.left)
      (plusB Within.arg.right.left .literal ok)
    refine ⟨_,(Within.arg.left.yes (Within.lam.app recd ret)).mono ?_,_,_,rfl,hu,hv⟩
    change _ ≤ ((append a b).work+3)*unitTime w B
    rw [Nat.add_mul]
    unfold unitTime
    omega

def listItem (n : ℕ) (a : Tape w) := BitSparsePaidScan.get n a (BitSparseCorePrice.pack 0)
def itemTail : T := receipt (.fst .arg) (plus (fee .arg) (lit 2))
def itemBody : T :=
  .branch (.snd .arg) (receipt (zeroPacked (.fst (.fst .arg))) (lit 1))
    (.branch (.snd (.fst .arg)) (receipt (.fst (.snd .arg)) (lit 2))
      (.app (.lam itemTail) (.app .self
        (.mk (.mk (.fst (.fst .arg)) (.app predCode (.snd (.fst .arg)))) (.snd (.snd .arg))))))

theorem item_body (ha : TapeRep w a x) (hn : n≤B) (ok : (listItem n a).work≤B) (ρ : T) :
    ∃ u,Within itemBody (push (.pair (.pair (num w) (num n)) x) itemBody ρ)
      (paid u (listItem n a).work) ((listItem n a).work*unitTime w B) ∧
      RPacked w (listItem n a).value u := by
  induction a generalizing n x with
  | nil =>
    change x=.nil at ha
    subst x
    let env := push (.pair (.pair (num w) (num n)) .nil) itemBody ρ
    have width : Within (.fst (.fst .arg)) env (num w) 4 := Within.arg.left.left
    obtain ⟨r,er,hr⟩ := zero_packed width
    simp only [listItem,BitSparsePaidScan.get,BitSparsePaidFold.widen,charge]
    refine ⟨_,(Within.arg.right.no (paid_eval er .literal)).mono ?_,hr⟩
    unfold unitTime
    omega
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    cases n with
    | zero =>
      rw [num_zero]
      refine ⟨u,(Within.arg.right.yes (Within.arg.left.right.no
        (paid_eval Within.arg.right.left .literal))).mono ?_,hu⟩
      change _ ≤ 2*unitTime w B
      unfold unitTime
      omega
    | succ n =>
      change (listItem n a).work+2≤B at ok
      obtain ⟨v,ev,hv⟩ := ih hx (n:=n) (by omega) (by omega)
      let args := T.pair (.pair (num w) (num (n+1))) (.pair u x)
      have recd := (Within.self (x:=args)).app ((Within.arg.left.left.mk
        (predB Within.arg.left.right hn)).mk Within.arg.right.right) ev
      refine ⟨_,(Within.arg.right.yes (Within.arg.left.right.positive (Nat.succ_pos n)
        (Within.lam.app recd (paid_eval Within.arg.left
          (plusB Within.arg.right.left .literal ok))))).mono ?_,hv⟩
      change _ ≤ ((listItem n a).work+2)*unitTime w B
      rw [Nat.add_mul]
      unfold unitTime
      omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.item_body
