module

public import BitYSparseTimes
public import BitSparsePaidTrial

@[expose] public section

/-! Actual charged polynomial shift and cancellation. -/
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

def shiftOut : T :=
  receipt (.mk (zeroPacked (.fst (index 1))) (.fst .arg))
    (plus (plus (fee .arg) (.fst (index 1))) (lit 4))
def tapeShift : T :=
  .branch (.fst (.snd .arg)) (receipt (.snd (.snd .arg)) (lit 1))
    (.app (.lam shiftOut) (.app .self (.mk (.fst .arg)
      (.mk (.app predCode (.fst (.snd .arg))) (.snd (.snd .arg))))))

theorem tape_shift (ha : TapeRep w a x) (hn : n≤B) (ok : (shift n a).work≤B) (ρ : T) :
    ∃ t,Within tapeShift (push (.pair (num w) (.pair (num n) x)) tapeShift ρ)
      (paid t (shift n a).work) ((shift n a).work*unitTime w B) ∧ TapeRep w (shift n a).value t := by
  induction n with
  | zero =>
    rw [num_zero]
    refine ⟨_,(Within.arg.right.left.no (paid_eval Within.arg.right.right .literal)).mono ?_,ha⟩
    change _ ≤ 1*unitTime w B
    unfold unitTime
    omega
  | succ n ih =>
    change (shift n a).work+w+4≤B at ok
    obtain ⟨r,er,hr⟩ := ih (by omega) (by omega)
    let args := T.pair (num w) (.pair (num (n+1)) x)
    let env := push args tapeShift ρ
    let sub := push (paid r (shift n a).work) shiftOut env
    have width := (idx 1 args (env:=sub) rfl).left
    have recd := (Within.self (x:=args)).app (Within.arg.left.mk
      ((predB Within.arg.right.left hn).mk Within.arg.right.right)) er
    obtain ⟨u,eu,hu⟩ := zero_packed width
    have bill := plusB (plusB Within.arg.right.left width
      (show (shift n a).work+w≤B by omega)) .literal ok
    refine ⟨_,(Within.arg.right.left.positive (Nat.succ_pos n) (Within.lam.app recd
      (paid_eval (eu.mk Within.arg.left) bill))).mono ?_,_,_,rfl,hu,hr⟩
    change _ ≤ ((shift n a).work+w+4)*unitTime w B
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold unitTime
    omega

def elimOut : T :=
  receipt (.mk (.fst (index 3)) (.fst .arg))
    (plus (plus (plus (plus (plus (plus (fee (index 4)) (fee (index 3)))
      (fee (index 2))) (fee (index 1))) (fee .arg)) (argM (index 5))) (lit 12))
def elimAdd : T := .app (.lam elimOut)
  (walk polyAddBody (argM (index 4)) (.mk (argV (index 4)) (.fst .arg)))
def elimShift : T := .app (.lam elimAdd)
  (walk tapeShift (argM (index 3)) (.mk (argA (index 3)) (.fst .arg)))
def elimScale : T := .app (.lam elimShift)
  (walk polyScale (.fst (.fst (index 2))) (.mk (.fst .arg) (.fst (argB (index 2)))))
def elimMul : T := .app (.lam elimScale)
  (productCode (argM (index 1)) (argC (index 1)) (.fst .arg) (.snd (argB (index 1))))
def elimBody : T := .app (.lam elimMul)
  (walk itemBody (.mk (argM .arg) (plus (argW .arg) (argA .arg))) (argV .arg))

theorem eliminate_body {u : T} {d : ℕ} (hf : f.length≤w+1) (h : RW f x)
    (ha : TapeRep w a y) (hb : TapeRep w b z) (hi : RPacked w z' u)
    (sa : a.length≤W) (sb : b.length≤W) (sj : j≤W) (le : d+j≤B)
    (ok : (eliminate f hf d j b z' a sa sb sj).work≤B) (ρ : T) :
    let out := eliminate f hf d j b z' a sa sb sj
    ∃ r s,Within elimBody (push
      (.pair (.pair (.pair (num w) x) (.pair (num d) (num j))) (.pair (.pair z u) y))
      elimBody ρ) (paid (.pair r s) out.work) (out.work*unitTime w B) ∧
      RPacked w out.value.1 r ∧ TapeRep w out.value.2 s := by
  let E := listItem (d+j) a
  let C := BitSparsePaidFold.mul f hf E.value z'
  let S := BitSparsePaidPoly.scale f hf C.value b
  let T' := shift j S.value
  let A := polyPlus a T'.value
  change E.work+C.work+S.work+T'.work+A.work+w+12≤B at ok
  let args := T.pair (.pair (.pair (num w) x) (.pair (num d) (num j))) (.pair (.pair z u) y)
  let env := push args elimBody ρ
  have cap : Within .arg env args 2 := Within.arg
  have dj := plusB cap.left.right.left cap.left.right.right le
  obtain ⟨t0,e0,h0⟩ := item_body ha le (show E.work≤B by omega) env
  have r0 := Within.lam.app ((cap.left.left.left.mk dj).mk cap.right.right) e0
  let s1 := push (paid t0 E.work) elimMul env
  have c1 := idx 1 args (env:=s1) rfl
  obtain ⟨t1,r1,h1⟩ := product_counted hf h h0 hi c1.left.left.left c1.left.left.right
    Within.arg.left c1.right.left.right
  rw [←(BitSparsePaidFold.mul f hf E.value z').agrees] at h1
  let s2 := push (paid t1 C.work) elimScale s1
  have c2 := idx 2 args (env:=s2) rfl
  obtain ⟨t2,e2,h2⟩ := poly_scale hf h h1 hb (show S.work≤B by omega) s2
  have r2 := Within.lam.app (c2.left.left.mk (Within.arg.left.mk c2.right.left.left)) e2
  let s3 := push (paid t2 S.work) elimShift s2
  have c3 := idx 3 args (env:=s3) rfl
  obtain ⟨t3,e3,h3⟩ := tape_shift h2 (show j≤B by omega) (show T'.work≤B by omega) s3
  have r3 := Within.lam.app (c3.left.left.left.mk (c3.left.right.right.mk Within.arg.left)) e3
  let s4 := push (paid t3 T'.work) elimAdd s3
  have c4 := idx 4 args (env:=s4) rfl
  obtain ⟨t4,e4,h4⟩ := poly_add ha h3 (show A.work≤B by omega) s4
  have r4 := Within.lam.app (c4.left.left.left.mk (c4.right.right.mk Within.arg.left)) e4
  let out := push (paid t4 A.work) elimOut s4
  have coef := idx 3 (paid t1 C.work) (env:=out) rfl
  have b1 := plusB (idx 4 (paid t0 E.work) (env:=out) rfl).right.left coef.right.left
    (show E.work+C.work≤B by omega)
  have b2 := plusB b1 (idx 2 (paid t2 S.work) (env:=out) rfl).right.left
    (show E.work+C.work+S.work≤B by omega)
  have b3 := plusB b2 (idx 1 (paid t3 T'.work) (env:=out) rfl).right.left
    (show E.work+C.work+S.work+T'.work≤B by omega)
  have b4 := plusB b3 Within.arg.right.left
    (show E.work+C.work+S.work+T'.work+A.work≤B by omega)
  have b5 := plusB b4 (idx 5 args (env:=out) rfl).left.left.left
    (show E.work+C.work+S.work+T'.work+A.work+w≤B by omega)
  have ret := paid_eval (coef.left.mk Within.arg.left) (plusB b5 .literal ok)
  refine ⟨_,_,(Within.lam.app r0 (Within.lam.app r1 (Within.lam.app r2
    (Within.lam.app r3 (Within.lam.app r4 ret))))).mono ?_,h1,h4⟩
  change _ ≤ (E.work+C.work+S.work+T'.work+A.work+w+12)*unitTime w B
  simp only [Nat.add_mul _ _ (unitTime w B)]
  unfold A T' S C E unitTime
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.eliminate_body
