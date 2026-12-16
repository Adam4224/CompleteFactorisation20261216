module

public import BitYSparseDegree

@[expose] public section

/-! The trimming receipt pays for its true degree scan and visited
prefix. One additional unit covers binding the two calls. -/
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

open BitSparsePaidScan (take)
theorem trim_nil (a : Tape w) (e : (degree a).value=none) :
    (trim a).value=[] ∧ (trim a).work=(degree a).work+1 := by
  unfold trim
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · rename_i h
    rw [e] at h
    contradiction

theorem trim_some (a : Tape w) (e : (degree a).value=some n) :
    (trim a).value=(take (n+1) a).value ∧ (trim a).work=(degree a).work+(take (n+1) a).work := by
  unfold trim
  dsimp only
  split
  · rename_i h
    rw [e] at h
    contradiction
  · rename_i h
    rw [e] at h
    cases h
    exact ⟨rfl,rfl⟩

def trimOut : T := receipt (.fst .arg) (plus (fee (index 1)) (fee .arg))
def trimTest : T :=
  .branch (.fst .arg) (receipt (lit 0) (inc (fee .arg)))
    (.app (.lam trimOut) (walk copyBody (inc (.fst (.fst .arg))) (.snd (index 1))))
def trimBody : T := .app (.lam trimTest) (walk degBody (.fst .arg) (.snd .arg))

theorem trim_body (ha : TapeRep w a x) (ok : (trim a).work≤B) (ρ : T) :
    ∃ t,Within trimBody (push (.pair (num w) x) trimBody ρ)
      (paid t (trim a).work) (((trim a).work+1)*unitTime w B) ∧
      TapeRep w (trim a).value t := by
  let args := T.pair (num w) x
  let env := push args trimBody ρ
  have width : Within (.fst .arg) env (num w) 3 := Within.arg.left
  cases eq : (degree a).value with
  | none =>
    rw [(trim_nil a eq).2] at ok ⊢
    rw [(trim_nil a eq).1]
    have e := deg_body ha (show (degree a).work≤B by omega) env
    rw [eq] at e
    have step := Within.lam.app (width.mk Within.arg.right) e
    refine ⟨.nil,(Within.lam.app step (Within.arg.left.no (paid_eval .literal
      (inc_eval Within.arg.right.left ok)))).mono ?_,rfl⟩
    simp only [Nat.add_mul _ _ (unitTime w B),one_mul]
    unfold unitTime
    omega
  | some n =>
    rw [(trim_some a eq).2] at ok ⊢
    rw [(trim_some a eq).1]
    have h : (degree a).work≤B := by omega
    have e := deg_body ha h env
    rw [eq] at e
    have step := Within.lam.app (width.mk Within.arg.right) e
    let u := paid (.pair (num n) .nil) (degree a).work
    let sub := push u trimTest env
    have le := (degree_le a eq).trans h
    obtain ⟨t,et,ht⟩ := copy_body ha le (show (take (n+1) a).work≤B by omega) sub
    have xs := (idx 1 args (env:=sub) rfl).right
    have copy := Within.lam.app ((inc_eval Within.arg.left.left le).mk xs) et
    let out := push (paid t (take (n+1) a).work) trimOut sub
    have bill := plusB (idx 1 u (env:=out) rfl).right.left Within.arg.right.left ok
    refine ⟨_,(Within.lam.app step (Within.arg.left.yes
      (Within.lam.app copy (paid_eval Within.arg.left bill)))).mono ?_,ht⟩
    simp only [Nat.add_mul _ _ (unitTime w B),one_mul]
    unfold unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.trim_body
