module

public import BitYSparseLast

@[expose] public section

/-! The post-recovery dispatcher includes negative and malformed
polynomial exits. In particular the length bound is only imposed on
an actual recovered polynomial. -/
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

variable {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
    {d v : Vector m w} {e : Vector c w}
open BitSparsePaidKrylov (observe replay dot combine step)
variable {u : Vector m w} {B : ℕ}
open BitSparsePaidScan (zero trim)
open BitSparseCorePrice.Recovery (shape Tape)
open BitSparsePaidRecover (recover Good)
open BitSparsePaidTrial (trial budget)
open BitSparsePaidCheck (check)
variable {i : Fin m} {a : Tape w}

def afterBody : T :=
  .branch (argB .arg) (receipt (lit 0) (plus (argV .arg) (lit 3)))
    (.branch (shapeCode (argW (params .arg)) (.fst (argB .arg)))
      (receipt (lit 0) (plus (argV .arg) (tailFee (argW (params .arg)))))
      (walk lastBody (.fst .arg) (.mk (.fst (argB .arg)) (argV .arg))))

def afterCost (m c w S L B : ℕ) :=
  lastCost m c w S L B+shapeCost w+5*tick B+120

theorem after_body {r : Option (Tape w)} (hf : f.length≤w+1) (h : Ready f fw bw d e x)
    (hv : RVector m w v y) (hr : RO (TapeRep w) r z) (short : ∀ a,r=some a→a.length≤2*m+1)
    (ok : (afterTrial hf fw bw i d e v r n).2≤B) (ρ : T) :
    n≤B ∧ Checked afterBody
      (push (.pair (.pair x (.pair (num i.val) y)) (.pair z (num n))) afterBody ρ)
      (afterTrial hf fw bw i d e v r n)
      (afterCost m c w (edges fw.get).length (edges bw.get).length B) := by
  cases r with
  | none =>
    change z=.nil at hr
    subst z
    change n+3≤B at ok
    exact ⟨by omega,.nil,(Within.arg.right.left.no (paid_eval .literal
      (plusB Within.arg.right.right .literal ok))).mono (by unfold afterCost; omega),rfl⟩
  | some a =>
    obtain ⟨t,rfl,ht⟩ := hr
    let args := T.pair (.pair x (.pair (num i.val) y)) (.pair (.pair t .nil) (num n))
    let env := push args afterBody ρ
    have arg : Within .arg env args 2 := Within.arg
    have width := h.ew arg.left.left
    have test := shape_counted ht width arg.right.left.left
    rw [afterTrial] at ok ⊢
    cases e' : shape a with
    | false =>
      rw [e'] at test ok
      simp only [Bool.false_eq_true,ite_false] at ok ⊢
      have price := tail_fee width (show 20*(w+1)≤B by omega)
      have ret := paid_eval (Within.literal (y:=.nil)) (plusB arg.right.right price ok)
      exact ⟨by omega,.nil,(arg.right.left.yes (test.no ret)).mono (by unfold afterCost; omega),rfl⟩
    | true =>
      rw [e'] at test ok
      simp only [ite_true] at ok ⊢
      obtain ⟨le,u,eu,hu⟩ := last_body hf h hv ht (short a rfl) ok env
      have ret := Within.lam.app (arg.left.mk (arg.right.left.left.mk arg.right.right)) eu
      exact ⟨le,u,(arg.right.left.yes (test.yes ret)).mono (by unfold afterCost; omega),hu⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.after_body
