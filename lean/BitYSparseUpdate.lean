module

public import BitYSparseCofactor

@[expose] public section

/-! One Euclidean update executes a single division and shares its
quotient between the numerator and denominator cofactors. -/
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
open BitSparsePaidScan (take)
open BitSparsePaidQuotient (divide)
open BitSparsePaidFold (inv)
open BitSparsePaidCofactor (cofactor)
open BitSparsePaidUpdate (update Fits)
open BitSparseCorePrice.Recovery (Row)
variable {u v : Row w}

structure RowRep (v : Row w) (x : T) : Prop where
  rem : TapeRep w v.rem x.left
  top : TapeRep w v.num x.right.left
  bot : TapeRep w v.den x.right.right

def updateOut : T :=
  receipt (.mk (.fst (index 2)) (.mk (.fst (index 1)) (.fst .arg)))
    (plus (plus (plus (plus (fee (index 3)) (fee (index 2))) (fee (index 1))) (fee .arg)) (lit 8))
def updateDen : T := .app (.lam updateOut)
  (walk cofBody (.mk (.fst (index 3)) (.fst (.fst (index 2))))
    (.mk (.snd (.snd (argB (index 3)))) (.snd (.snd (argV (index 3))))))
def updateNum : T := .app (.lam updateDen)
  (walk cofBody (.mk (.fst (index 2)) (.fst (.fst (index 1))))
    (.mk (.fst (.snd (argB (index 2)))) (.fst (.snd (argV (index 2))))))
def updateRem : T := .app (.lam updateNum)
  (walk trimBody (.fst (.fst (index 1))) (.snd (.fst .arg)))
def updateBody : T := .app (.lam updateRem)
  (walk divBody (.fst .arg) (.mk (.fst (argB .arg)) (.fst (argV .arg))))

theorem update_body (wp : 0<w) (hf : f.length≤w+1) (h : RW f x)
    (hu : RowRep u y) (hv : RowRep v z) (su : Fits W u) (sv : Fits W v) (le : W≤B)
    (ok : (update f wp hf u v su sv).work≤B) (ρ : T) :
    let out := update f wp hf u v su sv
    ∃ r,Within updateBody (push (.pair (.pair (num w) x) (.pair y z)) updateBody ρ)
      (paid r out.work) (out.work*unitTime w B) ∧ RowRep out.value r := by
  let Q := divide f wp hf u.rem v.rem su.1 sv.1
  have small : Q.value.1.length≤W := by
    rw [Q.agrees]
    exact (BitSparseCorePrice.Recovery.divide_quotient_le f _ _).trans
      ((BitSparsePaidUpdate.steps_le _ _).trans su.1)
  let R := trim Q.value.2
  let N := cofactor f hf Q.value.1 u.num v.num su.2.1 sv.2.1 small
  let D := cofactor f hf Q.value.1 u.den v.den su.2.2 sv.2.2 small
  change Q.work+R.work+N.work+D.work+8≤B at ok
  let args := T.pair (.pair (num w) x) (.pair y z)
  let env := push args updateBody ρ
  have s : Within .arg env args 2 := Within.arg
  obtain ⟨p0,p1,e0,h0,h1⟩ := divide_body wp hf h hu.rem hv.rem su.1 sv.1 le
    (show Q.work≤B by omega) env
  have qr := Within.lam.app (s.left.mk (s.right.left.fst.mk s.right.right.fst)) e0
  let tq := paid (.pair p0 p1) Q.work
  let s1 := push tq updateRem env
  have c1 := idx 1 args (env:=s1) rfl
  obtain ⟨r,e1,hr⟩ := trim_body h1 (show R.work≤B by omega) s1
  have rr := Within.lam.app (c1.left.left.mk Within.arg.left.right) e1
  let tr := paid r R.work
  let s2 := push tr updateNum s1
  have c2 := idx 2 args (env:=s2) rfl
  obtain ⟨n,e2,hn⟩ := cof_body hf h h0 hu.top hv.top su.2.1 sv.2.1 small
    (show N.work≤B by omega) s2
  have nr := Within.lam.app ((c2.left.mk (idx 1 tq (env:=s2) rfl).left.left).mk
    (c2.right.left.snd.fst.mk c2.right.right.snd.fst)) e2
  let tn := paid n N.work
  let s3 := push tn updateDen s2
  have c3 := idx 3 args (env:=s3) rfl
  obtain ⟨d,e3,hd⟩ := cof_body hf h h0 hu.bot hv.bot su.2.2 sv.2.2 small
    (show D.work≤B by omega) s3
  have dr := Within.lam.app ((c3.left.mk (idx 2 tq (env:=s3) rfl).left.left).mk
    (c3.right.left.snd.snd.mk c3.right.right.snd.snd)) e3
  let out := push (paid d D.work) updateOut s3
  have rem := idx 2 tr (env:=out) rfl
  have num := idx 1 tn (env:=out) rfl
  have b1 := plusB (idx 3 tq (env:=out) rfl).right.left rem.right.left
    (show Q.work+R.work≤B by omega)
  have b2 := plusB b1 num.right.left (show Q.work+R.work+N.work≤B by omega)
  have bill := plusB (plusB b2 Within.arg.right.left
    (show Q.work+R.work+N.work+D.work≤B by omega)) .literal ok
  have ret := paid_eval (rem.left.mk (num.left.mk Within.arg.left)) bill
  refine ⟨_,(Within.lam.app qr (Within.lam.app rr
    (Within.lam.app nr (Within.lam.app dr ret)))).mono ?_,hr,hn,hd⟩
  change _ ≤ (Q.work+R.work+N.work+D.work+8)*unitTime w B
  simp only [Nat.add_mul _ _ (unitTime w B),one_mul]
  unfold D N R Q unitTime
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.update_body
