module

public import BitYSparseQuotient

@[expose] public section

/-! Counted division, including one inverse and the full while-loop on
quotient positions. -/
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

def degVal (p : T) : T := .fst (.fst p)
def divOut : T := receipt (.fst .arg)
  (plus (plus (plus (plus (plus (plus (plus (fee (index 5)) (fee (index 4)))
    (fee (index 3))) (fee (index 2))) (fee (index 1))) (fee .arg)) (.fst (.fst (index 6)))) (lit 12))
def divLoop : T := .app (.lam divOut)
  (walk loopBody
    (.mk (.fst (index 5)) (.mk (degVal (index 4))
      (countCode (.fst (index 3)) (degVal (index 4)))))
    (.mk (.mk (.fst (index 2)) (.fst .arg)) (.fst (.snd (index 5)))))
def divInv : T := .app (.lam divLoop)
  (inverseCode (.fst (.fst (index 4))) (.snd (.fst (index 4))) (.fst .arg))
def divGet : T := .app (.lam divInv)
  (walk itemBody (.mk (.fst (.fst (index 3))) (degVal (index 2))) (.fst .arg))
def divTrim : T := .app (.lam divGet)
  (walk copyBody (inc (degVal (index 1))) (.snd (.snd (index 2))))
def divBranch : T := .branch (.fst .arg)
  (receipt (.mk (lit 0) (.fst (.snd (index 1)))) (plus (fee .arg) (lit 2)))
  (.app (.lam divTrim) (walk degBody (.fst (.fst (index 1))) (.fst (.snd (index 1)))))
def divBody : T := .app (.lam divBranch) (walk degBody (.fst (.fst .arg)) (.snd (.snd .arg)))

theorem divide_body (wp : 0<w) (hf : f.length≤w+1) (h : RW f x)
    (ha : TapeRep w a y) (hb : TapeRep w b z)
    (sa : a.length≤W) (sb : b.length≤W) (le : W≤B)
    (ok : (divide f wp hf a b sa sb).work≤B) (ρ : T) :
    let out := divide f wp hf a b sa sb
    ∃ r s,Within divBody (push (.pair (.pair (num w) x) (.pair y z)) divBody ρ)
      (paid (.pair r s) out.work) (out.work*unitTime w B) ∧
      TapeRep w out.value.1 r ∧ TapeRep w out.value.2 s := by
  let args := T.pair (.pair (num w) x) (.pair y z)
  let env := push args divBody ρ
  have cap : Within .arg env args 2 := Within.arg
  cases e : (degree b).value with
  | none =>
    obtain ⟨eq,work⟩ := divide_empty wp hf sa sb e
    rw [work] at ok
    have db := deg_body hb (show (degree b).work≤B by omega) env
    rw [e] at db
    have run := Within.lam.app (cap.left.left.mk cap.right.right) db
    let sub := push (paid .nil (degree b).work) divBranch env
    have arg := idx 1 args (env:=sub) rfl
    have ret := paid_eval ((Within.literal (y:=.nil)).mk arg.right.left)
      (plusB Within.arg.right.left .literal ok)
    dsimp only
    rw [eq,work]
    refine ⟨_,_,(Within.lam.app run (Within.arg.left.no ret)).mono ?_,rfl,ha⟩
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold unitTime
    omega
  | some d =>
    let D := degree b
    let A := degree a
    let T' := take (d+1) b
    let L := listItem d T'.value
    let I := inv f wp hf L.value
    let R := loop f hf d T'.value I.value (divisor_len d b) (countShifts a d) a sa (shifts_le e sa sb).1
    obtain ⟨eq,work⟩ := divide_full wp hf sa sb e
    rw [work] at ok
    change D.work+A.work+T'.work+L.work+I.work+R.work+w+12≤B at ok

    have dl := (shifts_le e sa sb).2.trans le
    have db := deg_body hb (show D.work≤B by omega) env
    rw [e] at db
    have run := Within.lam.app (cap.left.left.mk cap.right.right) db
    let ud := paid (.pair (num d) .nil) D.work
    let s1 := push ud divBranch env
    have c1 := idx 1 args (env:=s1) rfl
    have al : A.work≤B := by omega
    have da := deg_body ha al s1
    have r1 := Within.lam.app (c1.left.left.mk c1.right.left) da
    let ua := paid (ordinal A.value) A.work
    let s2 := push ua divTrim s1
    have c2 := idx 2 args (env:=s2) rfl
    have cnt := inc_eval (idx 1 ud (env:=s2) rfl).left.left dl
    obtain ⟨u2,e2,h2⟩ := copy_body hb dl (show T'.work≤B by omega) s2
    have r2 := Within.lam.app (cnt.mk c2.right.right) e2
    let ut := paid u2 T'.work
    let s3 := push ut divGet s2
    have c3 := idx 3 args (env:=s3) rfl
    obtain ⟨u3,e3,h3⟩ := item_body h2 (show d≤B by omega) (show L.work≤B by omega) s3
    have r3 := Within.lam.app ((c3.left.left.mk
      (idx 2 ud (env:=s3) rfl).left.left).mk Within.arg.left) e3
    let ul := paid u3 L.work
    let s4 := push ul divInv s3
    have c4 := idx 4 args (env:=s4) rfl
    obtain ⟨u4,r4,h4⟩ := inverse_counted wp hf h h3 c4.left.left c4.left.right Within.arg.left
    let ui := paid u4 I.work
    let s5 := push ui divLoop s4
    have c5 := idx 5 args (env:=s5) rfl
    have d5 := (idx 4 ud (env:=s5) rfl).left.left
    have count := count_eval (a:=a) (idx 3 ua (env:=s5) rfl).left d5 al (by omega)
    have fst := c5.left.mk (d5.mk count)
    have snd := ((idx 2 ut (env:=s5) rfl).left.mk Within.arg.left).mk c5.right.left
    obtain ⟨p0,p1,e5,h50,h51⟩ := loop_body hf h ha h2 h4 (divisor_len d b) sa
      (shifts_le e sa sb).1 le (show R.work≤B by omega) s5
    have r5 := Within.lam.app (fst.mk snd) e5
    let out := push (paid (.pair p0 p1) R.work) divOut s5
    have b1 := plusB (idx 5 ud (env:=out) rfl).right.left (idx 4 ua (env:=out) rfl).right.left
      (show D.work+A.work≤B by omega)
    have b2 := plusB b1 (idx 3 ut (env:=out) rfl).right.left
      (show D.work+A.work+T'.work≤B by omega)
    have b3 := plusB b2 (idx 2 ul (env:=out) rfl).right.left
      (show D.work+A.work+T'.work+L.work≤B by omega)
    have b4 := plusB b3 (idx 1 ui (env:=out) rfl).right.left
      (show D.work+A.work+T'.work+L.work+I.work≤B by omega)
    have b5 := plusB b4 Within.arg.right.left
      (show D.work+A.work+T'.work+L.work+I.work+R.work≤B by omega)
    have b6 := plusB b5 (idx 6 args (env:=out) rfl).left.left
      (show D.work+A.work+T'.work+L.work+I.work+R.work+w≤B by omega)
    have ret := paid_eval Within.arg.left (plusB b6 .literal ok)
    dsimp only
    rw [work,eq]
    refine ⟨_,_,(Within.lam.app run (Within.arg.left.yes (Within.lam.app r1
      (Within.lam.app r2 (Within.lam.app r3 (Within.lam.app r4
        (Within.lam.app r5 ret))))))).mono ?_,h50,h51⟩
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.divide_body
