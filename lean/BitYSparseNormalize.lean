module

public import BitYSparseEuclid

@[expose] public section

/-! Normalize the returned denominator using its computed leading
coefficient and the actual packed inverse. -/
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
open BitSparsePaidEuclid (run first_mem second_mem)
open BitSparseCorePrice.Recovery (reached natDegree)
open BitSparsePaidRecover (norm recover Good)
open BitSparseCorePrice.Recovery (first second)

def normOut : T := receipt (.fst .arg)
  (plus (plus (plus (plus (plus (fee (index 3)) (fee (index 2)))
    (fee (index 1))) (fee .arg)) (.fst (.fst (index 4)))) (lit 6))
def normScale : T := .app (.lam normOut)
  (walk polyScale (.fst (index 3)) (.mk (.fst .arg) (.snd (index 3))))
def normInv : T := .app (.lam normScale)
  (inverseCode (.fst (.fst (index 2))) (.snd (.fst (index 2))) (.fst .arg))
def normGet : T := .app (.lam normInv)
  (walk itemBody (.mk (.fst (.fst (index 1))) (degVal .arg)) (.snd (index 1)))
def normBody : T := .app (.lam normGet) (walk degBody (.fst (.fst .arg)) (.snd .arg))

theorem norm_body (wp : 0<w) (hf : f.length≤w+1) (h : RW f x)
    (ha : TapeRep w a y) (sa : a.length≤W)
    (ok : (norm f wp hf a sa).work≤B) (ρ : T) :
    let out := norm f wp hf a sa
    ∃ r,Within normBody (push (.pair (.pair (num w) x) y) normBody ρ)
      (paid r out.work) (out.work*unitTime w B) ∧ TapeRep w out.value r := by
  let D := degree a
  let L := listItem (effective a) a
  let I := inv f wp hf L.value
  let S := BitSparsePaidPoly.scale f hf I.value a
  change D.work+L.work+I.work+S.work+w+6≤B at ok
  let args := T.pair (.pair (num w) x) y
  let env := push args normBody ρ
  have cap : Within .arg env args 2 := Within.arg
  have dl : D.work≤B := by omega
  have rd := Within.lam.app (cap.left.left.mk cap.right) (deg_body ha dl env)
  let td := paid (ordinal D.value) D.work
  let s1 := push td normGet env
  have c1 := idx 1 args (env:=s1) rfl
  obtain ⟨u1,e1,h1⟩ := item_body ha ((effective_small a).trans dl) (show L.work≤B by omega) s1
  have r1 := Within.lam.app ((c1.left.left.mk (effective_eval a Within.arg.left)).mk c1.right) e1
  let tl := paid u1 L.work
  let s2 := push tl normInv s1
  have c2 := idx 2 args (env:=s2) rfl
  obtain ⟨u2,r2,h2⟩ := inverse_counted wp hf h h1 c2.left.left c2.left.right Within.arg.left
  let ti := paid u2 I.work
  let s3 := push ti normScale s2
  have c3 := idx 3 args (env:=s3) rfl
  obtain ⟨u3,e3,h3⟩ := poly_scale hf h h2 ha (show S.work≤B by omega) s3
  have r3 := Within.lam.app (c3.left.mk (Within.arg.left.mk c3.right)) e3
  let out := push (paid u3 S.work) normOut s3
  have b1 := plusB (idx 3 td (env:=out) rfl).right.left (idx 2 tl (env:=out) rfl).right.left
    (show D.work+L.work≤B by omega)
  have b2 := plusB b1 (idx 1 ti (env:=out) rfl).right.left (show D.work+L.work+I.work≤B by omega)
  have b3 := plusB b2 Within.arg.right.left (show D.work+L.work+I.work+S.work≤B by omega)
  have b4 := plusB b3 (idx 4 args (env:=out) rfl).left.left
    (show D.work+L.work+I.work+S.work+w≤B by omega)
  have ret := paid_eval Within.arg.left (plusB b4 .literal ok)
  refine ⟨_,(Within.lam.app rd (Within.lam.app r1
    (Within.lam.app r2 (Within.lam.app r3 ret)))).mono ?_,h3⟩
  change _ ≤ (D.work+L.work+I.work+S.work+w+6)*unitTime w B
  simp only [Nat.add_mul _ _ (unitTime w B)]
  unfold S I L D unitTime
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.norm_body
