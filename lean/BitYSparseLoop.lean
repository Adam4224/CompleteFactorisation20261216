module

public import BitYSparseEliminate

@[expose] public section

/-! Count every reached cancellation and quotient append. -/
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
variable {a b : Tape w} {W : ℕ}
variable {z' : Packed w}
open BitSparsePaidDivision (shift eliminate loop)
open BitSparsePaidScan (take append)

def loopDone : T := receipt (.mk (lit 0) (.fst .arg)) (plus (fee .arg) (lit 2))
def loopOut : T :=
  receipt (.mk (.fst .arg) (.snd (.fst (index 1))))
    (plus (plus (plus (fee (index 2)) (fee (index 1))) (fee .arg)) (lit 6))
def loopAppend : T := .app (.lam loopOut)
  (walk appendBody (.fst (.fst .arg)) (.mk (.fst (.fst (index 1))) (lit 0)))
def decPair (p : T) : T :=
  .mk (.fst (.fst p)) (.mk (argW p) (.app predCode (argA p)))
def loopTail : T := .app (.lam loopAppend) (.app (.snd .outer)
  (.mk (decPair (index 1)) (.mk (argB (index 1)) (.snd (.fst .arg)))))
def loopBody : T :=
  .branch (argA .arg)
    (.app (.lam loopDone) (walk copyBody (argW .arg) (argV .arg)))
    (.app (.lam loopTail) (walk elimBody (decPair .arg) (.snd .arg)))

theorem loop_body {u : T} {d : ℕ} (hf : f.length≤w+1) (h : RW f x)
    (ha : TapeRep w a y) (hb : TapeRep w b z) (hi : RPacked w z' u)
    (sb : b.length≤d+1) (sa : a.length≤W) (room : d+j≤W) (le : W≤B)
    (ok : (loop f hf d b z' sb j a sa room).work≤B) (ρ : T) :
    let out := loop f hf d b z' sb j a sa room
    ∃ r s,Within loopBody (push
      (.pair (.pair (.pair (num w) x) (.pair (num d) (num j))) (.pair (.pair z u) y))
      loopBody ρ) (paid (.pair r s) out.work) (out.work*unitTime w B) ∧
      TapeRep w out.value.1 r ∧ TapeRep w out.value.2 s := by

  let wf := T.pair (num w) x
  let bi := T.pair z u
  induction j generalizing a y with
  | zero =>
    change (take d a).work+2≤B at ok
    rw [num_zero]
    let args := T.pair (.pair wf (.pair (num d) .nil)) (.pair bi y)
    let env := push args loopBody ρ
    have cap : Within .arg env args 2 := Within.arg
    obtain ⟨v,ev,hv⟩ := copy_body ha (show d≤B by omega) (by omega) env
    have cp := Within.lam.app (cap.left.right.left.mk cap.right.right) ev
    refine ⟨.nil,v,(Within.arg.left.right.right.no (Within.lam.app cp
      (paid_eval (Within.literal.mk Within.arg.left)
        (plusB Within.arg.right.left .literal ok)))).mono ?_,rfl,hv⟩
    change _ ≤ ((take d a).work+2)*unitTime w B
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold unitTime
    omega
  | succ j ih =>
    let P := eliminate f hf d j b z' a sa (by omega) (by omega)
    have width : P.value.2.length≤W := by
      rw [P.agrees]
      exact BitSparseCorePrice.Recovery.eliminate_width f b z' a sa sb (by omega)
    let R := loop f hf d b z' sb j P.value.2 width (by omega)
    let Q := append R.value.1 [P.value.1]
    change P.work+R.work+Q.work+6≤B at ok
    let args := T.pair (.pair wf (.pair (num d) (num (j+1)))) (.pair bi y)
    let env := push args loopBody ρ
    have cap : Within .arg env args 2 := Within.arg
    obtain ⟨p0,p1,ep,h0,h1⟩ := eliminate_body hf h ha hb hi sa (show b.length≤W by omega)
      (show j≤W by omega) (show d+j≤B by omega) (show P.work≤B by omega) env
    have small : j+1≤B := by omega
    have prev := cap.left.left.mk (cap.left.right.left.mk (predB cap.left.right.right small))
    have elim := Within.lam.app (prev.mk cap.right) ep
    let cell := paid (.pair p0 p1) P.work
    let sub := push cell loopTail env
    have arg := idx 1 args (env:=sub) rfl
    have prev' := arg.left.left.mk (arg.left.right.left.mk (predB arg.left.right.right small))
    obtain ⟨r0,r1,er,hr0,hr1⟩ := ih h1 width (by omega) (show R.work≤B by omega)
    have self : Within (.snd .outer) sub (.pair loopBody ρ) 4 := Within.outer.right
    have recd := self.app (prev'.mk (arg.right.left.mk Within.arg.left.right)) er
    let rc := paid (.pair r0 r1) R.work
    let inner := push rc loopAppend sub
    have term := (idx 1 cell (env:=inner) rfl).left.left
    have single : TapeRep w [P.value.1] (.pair p0 .nil) := ⟨_,_,rfl,h0,rfl⟩
    obtain ⟨q,eq,hq⟩ := append_body hr0 single (show Q.work≤B by omega) inner
    have ap := Within.lam.app (Within.arg.left.left.mk (term.mk Within.literal)) eq
    let out := push (paid q Q.work) loopOut inner
    have r := idx 1 rc (env:=out) rfl
    have pr := plusB (idx 2 cell (env:=out) rfl).right.left r.right.left (show P.work+R.work≤B by omega)
    have bill := plusB (plusB pr Within.arg.right.left
      (show P.work+R.work+Q.work≤B by omega)) .literal ok
    have ret := paid_eval (Within.arg.left.mk r.left.right) bill
    refine ⟨_,_,(Within.arg.left.right.right.positive (Nat.succ_pos j) (Within.lam.app elim
      (Within.lam.app recd (Within.lam.app ap ret)))).mono ?_,hq,hr1⟩
    change _ ≤ (P.work+R.work+Q.work+6)*unitTime w B
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold Q R P unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.loop_body
