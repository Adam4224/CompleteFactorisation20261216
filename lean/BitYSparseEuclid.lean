module

public import BitYSparseEuclidCases

@[expose] public section

/-! The Euclidean loop is charged to its actual reached advances.
The static frame predicate is absent from the executable state. -/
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

def euclidOut : T :=
  receipt (.fst .arg) (plus (plus (plus (fee (index 2)) (fee (index 1))) (fee .arg)) (lit 5))
def euclidNext : T := .app (.lam euclidOut)
  (.app (.snd (.snd (.snd .outer)))
    (.mk (decPair (index 2)) (.mk (argV (index 2)) (.fst .arg))))
def euclidTest : T :=
  .branch (minus (argW (index 1)) (degVal .arg))
    (.branch (argA (index 1))
      (receipt (lit 0) (plus (fee .arg) (lit 4)))
      (.app (.lam euclidNext) (walk updateBody (.fst (.fst (index 1))) (.snd (index 1)))))
    (receipt (.mk (argV (index 1)) (lit 0)) (plus (fee .arg) (lit 4)))
def euclidBody : T :=
  .app (.lam euclidTest) (walk degBody (argM .arg) (.fst (argV .arg)))

def euclidArgs (w m n : ℕ) (x y z : T) :=
  T.pair (.pair (.pair (num w) x) (.pair (num m) (num n))) (.pair y z)

theorem euclid_body (wp : 0<w) (hf : f.length≤w+1) (h : RW f x)
    (hu : RowRep u y) (hv : RowRep v z) (good : Frames W f m n u v)
    (le : W≤B) (hm : m≤B) (hn : n≤B) (ok : (run f wp hf m n u v good).work≤B) (ρ : T) :
    let out := run f wp hf m n u v good
    ∃ r,Within euclidBody (push (euclidArgs w m n x y z) euclidBody ρ)
      (paid r out.work) (out.work*unitTime w B) ∧ RO (@RowRep w) out.value r := by
  induction n using Nat.strong_induction_on generalizing u v y z with
  | ind n ih =>
  let args := euclidArgs w m n x y z
  let env := push args euclidBody ρ
  let P := degree v.rem
  let pc := paid (ordinal P.value) P.work
  let test := push pc euclidTest env
  have cap : Within .arg env args 2 := Within.arg
  have arg := idx 1 args (env:=test) rfl
  have read (le : P.work≤B) :=
    Within.lam.app (cap.left.left.left.mk cap.right.right.fst) (deg_body hv.rem le env)
  have cmp (le : P.work≤B) := minusB arg.left.right.left
    (effective_eval v.rem Within.arg.left) hm ((effective_small _).trans le)
  dsimp only
  by_cases stop : effective v.rem<m
  · obtain ⟨eq,work⟩ := run_done wp hf good stop
    rw [work] at ok
    rw [eq,work]
    have small : P.work≤B := by unfold P; omega
    have ret := paid_eval (arg.right.right.mk (Within.literal (y:=.nil)))
      (plusB Within.arg.right.left .literal ok)
    refine ⟨_,(Within.lam.app (read small)
      ((cmp small).positive (Nat.sub_pos_of_lt stop) ret)).mono ?_,_,rfl,hv⟩
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold unitTime
    omega

  cases n with
  | zero =>
    have work : (run f wp hf m 0 u v good).work=P.work+4 := rfl
    have eq : (run f wp hf m 0 u v good).value=none := ite_eq_right stop
    rw [work] at ok
    rw [eq,work]
    have small : P.work≤B := by omega
    have test := cmp small
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt stop),num_zero] at test
    refine ⟨.nil,(Within.lam.app (read small) (test.no (arg.left.right.right.no
      (paid_eval .literal (plusB Within.arg.right.left .literal ok))))).mono ?_,rfl⟩
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold P unitTime
    omega
  | succ n =>
    obtain ⟨eq,work⟩ := run_next wp hf good stop
    rw [work] at ok
    rw [eq,work]
    let Q := nextRow wp hf good
    let R := run f wp hf m n v Q.value (tail_frames wp hf good stop)
    change P.work+Q.work+R.work+5≤B at ok
    have small : P.work≤B := by omega
    have check := cmp small
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt stop),num_zero] at check
    obtain ⟨u1,e1,h1⟩ := update_body wp hf h hu hv (good u (first_mem _ _ _ _ _))
      (good v (second_mem _ _ _ _ _)) le (show Q.work≤B by omega) test
    have update := Within.lam.app (arg.left.left.mk arg.right) e1
    let qc := paid u1 Q.work
    let sub := push qc euclidNext test
    have prev := idx 2 args (env:=sub) rfl
    have self : Within (.snd (.snd (.snd .outer))) sub (.pair euclidBody ρ) 6 :=
      Within.outer.right.right.right
    have left := prev.left.left.mk (prev.left.right.left.mk (predB prev.left.right.right hn))
    obtain ⟨u2,e2,h2⟩ := ih n (Nat.lt_succ_self _) hv h1 (tail_frames wp hf good stop)
      (by omega) (show R.work≤B by omega)
    have recd := self.app (left.mk (prev.right.right.mk Within.arg.left)) e2
    let out := push (paid u2 R.work) euclidOut sub
    have b1 := plusB (idx 2 pc (env:=out) rfl).right.left
      (idx 1 qc (env:=out) rfl).right.left (show P.work+Q.work≤B by omega)
    have bill := plusB (plusB b1 Within.arg.right.left
      (show P.work+Q.work+R.work≤B by omega)) .literal ok
    have ret := paid_eval Within.arg.left bill
    refine ⟨_,(Within.lam.app (read small) (check.no
      (arg.left.right.right.positive (Nat.succ_pos n) (Within.lam.app update
        (Within.lam.app recd ret))))).mono ?_,h2⟩
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold nextRow unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.euclid_body
