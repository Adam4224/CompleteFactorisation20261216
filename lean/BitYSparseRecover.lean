module

public import BitYSparseStart

@[expose] public section

/-! Recovery returns exactly the source tape and its work field. The
upper bound multiplies the recovery budget by one common visit factor. -/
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

def setupBill (m w : T) :=
  times (lit 8) (inc (plus (inc (twice m)) w))
theorem setup_bill (em : Within p ρ (num m) i) (ew : Within q ρ (num w) j)
    (ok : 8*(2*m+1+w+1)≤B) :
    Within (setupBill p q) ρ (num (8*(2*m+1+w+1))) (i+i+j+6*tick B) := by
  have n := inc_eval (twice_eval em (show 2*m≤B by omega)) (show 2*m+1≤B by omega)
  have b := inc_eval (plusB n ew (show 2*m+1+w≤B by omega)) (show 2*m+1+w+1≤B by omega)
  have := Nat.size_le_size (show 2*m+1+w+1≤B by omega)
  apply (times_eval (Within.literal (y:=num 8)) b).mono
  rw [show Nat.size 8=4 by decide]
  unfold tick
  omega

def recoverOut : T :=
  receipt (.mk (.fst .arg) (lit 0)) (plus (plus (fee (index 1)) (fee .arg))
    (setupBill (argB (index 2)) (.fst (.fst (index 2)))))
def recoverChoice : T :=
  .branch (.fst .arg)
    (receipt (lit 0) (plus (fee .arg) (setupBill (argB (index 1)) (.fst (.fst (index 1))))))
    (.app (.lam recoverOut)
      (walk normBody (.fst (index 1)) (.snd (.snd (degVal .arg)))))
def recoverBody : T := .app (.lam recoverChoice) (.app (.lam initBody) .arg)

abbrev recoveryQuote (m w : ℕ) := (8*m+6)*(100*BitSparsePaidDivision.frame (2*m+1) w)
def recoveryCost (m w : ℕ) := recoveryQuote m w*unitTime w (recoveryQuote m w)

theorem recover_counted (valid : Good w f) (wp : 0<w) (mp : 0<m) (len : a.length=2*m)
    (h : RW f x) (ha : TapeRep w a y) (ρ : T) :
    let out := recover f valid wp m mp a len
    ∃ r,Within recoverBody (push (.pair (.pair (num w) x) (.pair (num m) y)) recoverBody ρ)
      (paid r out.work) (recoveryCost m w) ∧ RO (TapeRep w) out.value r := by
  let B := recoveryQuote m w
  let L := recoveryLoop valid wp mp len
  let args := T.pair (.pair (num w) x) (.pair (num m) y)
  let env := push args recoverBody ρ
  have cap : Within .arg env args 2 := Within.arg
  have ok : (recover f valid wp m mp a len).work≤B := (recover f valid wp m mp a len).fits
  have init (ll : L.work≤B) (le : 2*m+1≤B) := initial_body valid wp mp len h ha le ll env
  dsimp only
  cases eq : (recoveryLoop valid wp mp len).value with
  | none =>
    obtain ⟨val,work⟩ := recovery_none valid wp mp len eq
    rw [work] at ok
    rw [val,work]
    change L.work+8*(2*m+1+w+1)≤B at ok
    obtain ⟨u,eu,hu⟩ := init (by omega) (by omega)
    rw [eq] at hu
    change u=.nil at hu
    subst u
    have run := Within.lam.app cap eu
    let sub := push (paid .nil L.work) recoverChoice env
    have arg := idx 1 args (env:=sub) rfl
    have fee := setup_bill arg.right.left arg.left.left (show 8*(2*m+1+w+1)≤B by omega)
    have bill := plusB Within.arg.right.left fee ok
    refine ⟨.nil,(Within.lam.app run (Within.arg.left.no (paid_eval .literal bill))).mono ?_,rfl⟩
    apply le_trans _ (Nat.mul_le_mul_right (unitTime w B)
      (show L.work+2*(2*m+1)+1≤B by omega))
    conv => rhs; rw [Nat.add_mul _ 1,one_mul]
    unfold L unitTime
    omega
  | some v =>
    obtain ⟨val,work⟩ := recovery_some valid wp mp len eq
    rw [work] at ok
    rw [val,work]
    let P := norm f wp (good_length valid) v.den (norm_length valid wp mp len eq)
    change L.work+P.work+8*(2*m+1+w+1)≤B at ok
    obtain ⟨u,eu,hu⟩ := init (by omega) (by omega)
    rw [eq] at hu
    obtain ⟨r,rfl,hr⟩ := hu
    have run := Within.lam.app cap eu
    let lc := paid (.pair r .nil) L.work
    let sub := push lc recoverChoice env
    have arg := idx 1 args (env:=sub) rfl
    obtain ⟨q,eq',hq⟩ := norm_body wp (good_length valid) h hr.bot (norm_length valid wp mp len eq)
      (show P.work≤B by omega) sub
    have normal := Within.lam.app (arg.left.mk Within.arg.left.left.snd.snd) eq'
    let out := push (paid q P.work) recoverOut sub
    have a' := idx 2 args (env:=out) rfl
    have fee := setup_bill a'.right.left a'.left.left (show 8*(2*m+1+w+1)≤B by omega)
    have total := plusB (idx 1 lc (env:=out) rfl).right.left Within.arg.right.left
      (show L.work+P.work≤B by omega)
    have ret := paid_eval (Within.arg.left.mk (Within.literal (y:=.nil))) (plusB total fee ok)
    refine ⟨_,(Within.lam.app run (Within.arg.left.yes (Within.lam.app normal ret))).mono ?_,
      _,rfl,hq⟩
    apply le_trans _ (Nat.mul_le_mul_right (unitTime w B)
      (show L.work+2*(2*m+1)+P.work+1≤B by omega))
    conv => rhs; rw [Nat.add_mul _ 1,one_mul,Nat.add_mul _ P.work]
    unfold L P unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.recover_counted
