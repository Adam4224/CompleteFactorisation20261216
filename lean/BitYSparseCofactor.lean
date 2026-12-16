module

public import BitYSparseDivide

@[expose] public section

/-! Both Euclidean cofactors use the same multiply, add and trim
kernel. The dimension bound occurs only in the proof. -/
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

def cofOut : T :=
  receipt (.fst .arg) (plus (plus (plus (fee (index 2)) (fee (index 1))) (fee .arg)) (lit 4))
def cofTrim : T := .app (.lam cofOut)
  (walk trimBody (argM (index 2)) (.fst .arg))
def cofAdd : T := .app (.lam cofTrim)
  (walk polyAddBody (argM (index 1)) (.mk (.fst (.snd (index 1))) (.fst .arg)))
def cofBody : T := .app (.lam cofAdd)
  (walk timesBody (.fst (.fst .arg)) (.mk (.snd (.fst .arg)) (.snd (.snd .arg))))

theorem cof_body {u : T} {q : Tape w} (hf : f.length≤w+1) (h : RW f x)
    (hq : TapeRep w q u) (ha : TapeRep w a y) (hb : TapeRep w b z)
    (sa : a.length≤W) (sb : b.length≤W) (sq : q.length≤W)
    (ok : (cofactor f hf q a b sa sb sq).work≤B) (ρ : T) :
    let out := cofactor f hf q a b sa sb sq
    ∃ r,Within cofBody (push (.pair (.pair (.pair (num w) x) u) (.pair y z)) cofBody ρ)
      (paid r out.work) (out.work*unitTime w B) ∧ TapeRep w out.value r := by
  let P := polyTimes f hf q b
  let A := polyPlus a P.value
  let R := trim A.value
  change P.work+A.work+R.work+4≤B at ok
  let args := T.pair (.pair (.pair (num w) x) u) (.pair y z)
  let env := push args cofBody ρ
  have cap : Within .arg env args 2 := Within.arg
  obtain ⟨u0,e0,h0⟩ := poly_times hf h hq hb (show P.work≤B by omega) env
  have r0 := Within.lam.app (cap.left.left.mk (cap.left.right.mk cap.right.right)) e0
  let p := paid u0 P.work
  let sub := push p cofAdd env
  have c1 := idx 1 args (env:=sub) rfl
  obtain ⟨u1,e1,h1⟩ := poly_add ha h0 (show A.work≤B by omega) sub
  have r1 := Within.lam.app (c1.left.left.left.mk (c1.right.left.mk Within.arg.left)) e1
  let l := paid u1 A.work
  let stage := push l cofTrim sub
  have c2 := idx 2 args (env:=stage) rfl
  obtain ⟨u2,e2,h2⟩ := trim_body h1 (show R.work≤B by omega) stage
  have r2 := Within.lam.app (c2.left.left.left.mk Within.arg.left) e2
  let out := push (paid u2 R.work) cofOut stage
  have sub := plusB (idx 2 p (env:=out) rfl).right.left (idx 1 l (env:=out) rfl).right.left
    (show P.work+A.work≤B by omega)
  have bill := plusB (plusB sub Within.arg.right.left
    (show P.work+A.work+R.work≤B by omega)) .literal ok
  refine ⟨_,(Within.lam.app r0 (Within.lam.app r1
    (Within.lam.app r2 (paid_eval Within.arg.left bill)))).mono ?_,h2⟩
  change _ ≤ (P.work+A.work+R.work+4)*unitTime w B
  simp only [Nat.add_mul _ _ (unitTime w B),one_mul]
  unfold R A P unitTime
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.cof_body
