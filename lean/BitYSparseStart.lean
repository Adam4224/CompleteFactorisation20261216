module

public import BitYSparseRecoveryCases
public import BitYSparseInitial

@[expose] public section

/-! Charge the first buffers, reverse reads and the entire observed
Euclidean path under the recovery budget. -/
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
open BitSparseCorePrice (pack)
open SparseRecoveryCodec (oneCode)

def twice (p : T) := plus p p

theorem twice_eval (h : Within p ρ (num n) i) (le : 2*n≤B) :
    Within (twice p) ρ (num (2*n)) (i+i+tick B) := by
  rw [two_mul] at le ⊢
  exact plusB h h le

def initRows : T :=
  walk euclidBody
    (.mk (.fst (index 1)) (.mk (argB (index 1)) (twice (argB (index 1)))))
    (.mk
      (.mk (walk padBody (twice (argB (index 1))) (.mk (.fst (.fst (index 1))) .arg))
        (.mk (.mk .arg (lit 0)) (lit 0)))
      (.mk (walk revBody (argV (index 1)) (lit 0)) (.mk (lit 0) (.mk .arg (lit 0)))))
def initBody : T := .app (.lam initRows) (make (.fst (.fst .arg)) oneDigit)

theorem initial_body (valid : Good w f) (wp : 0<w) (mp : 0<m) (len : a.length=2*m)
    (h : RW f x) (ha : TapeRep w a y) (le : 2*m+1≤B)
    (ok : (recoveryLoop valid wp mp len).work≤B) (ρ : T) :
    let out := recoveryLoop valid wp mp len
    ∃ r,Within initBody (push (.pair (.pair (num w) x) (.pair (num m) y)) initBody ρ)
      (paid r out.work) ((out.work+2*(2*m+1))*unitTime w B) ∧ RO (@RowRep w) out.value r := by
  let args := T.pair (.pair (num w) x) (.pair (num m) y)
  let env := push args initBody ρ
  have cap : Within .arg env args 2 := Within.arg
  obtain ⟨u,eu,hu⟩ := one_packed cap.left.left
  let sub := push u initRows env
  have p := idx 1 args (env:=sub) rfl
  have two := twice_eval p.right.left (show 2*m≤B by omega)
  obtain ⟨r,er,hr⟩ := pad_body hu (show 2*m≤B by omega) sub
  have pad := Within.lam.app (two.mk (p.left.left.mk Within.arg)) er
  obtain ⟨v,ev,hv⟩ := rev_body ha (b:=[]) (y:=.nil) rfl sub
  rw [List.append_nil] at hv
  conv at ev => arg 4; rw [len]
  have rev := Within.lam.app (p.right.right.mk Within.literal) ev
  have one := (Within.arg (x:=u) (f:=.pair initRows env)).mk (Within.literal (y:=.nil))
  have empty : Within (lit 0) sub .nil 1 := Within.literal
  have rows := (pad.mk (one.mk empty)).mk (rev.mk (empty.mk one))
  have left : RowRep (first w m) (.pair r (.pair (.pair u .nil) .nil)) :=
    ⟨hr,⟨_,_,rfl,hu,rfl⟩,rfl⟩
  have right : RowRep (second a.reverse) (.pair v (.pair .nil (.pair u .nil))) :=
    ⟨hv,rfl,⟨_,_,rfl,hu,rfl⟩⟩
  obtain ⟨t,et,ht⟩ := euclid_body wp (good_length valid) h left right
    (recover_frames valid wp mp len) le (by omega) (by omega) ok sub
  have args' := (p.left.mk (p.right.left.mk two)).mk rows
  refine ⟨_,(Within.lam.app eu (Within.lam.app args' et)).mono ?_,ht⟩
  have enough := Nat.mul_le_mul_left (2*m+1) (show 2048≤unitTime w B by unfold unitTime; omega)
  dsimp only [recoveryLoop]
  have extra := Nat.mul_le_mul_left (2*m+1) (show 128*(tick B+packCost w+1)≤unitTime w B by unfold unitTime; omega)
  have side : 128*(tick B+packCost w+1)≤(2*m+1)*unitTime w B := by
    exact (Nat.le_mul_of_pos_left _ (show 0<2*m+1 by omega)).trans extra
  conv => rhs; rw [Nat.add_mul _ _ (unitTime w B),Nat.mul_assoc 2 (2*m+1) (unitTime w B)]
  unfold unitTime at enough side ⊢
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.initial_body
