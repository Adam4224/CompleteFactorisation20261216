module

public import BitYSparseCheck

@[expose] public section

/-! Counted binary-field powering, including the observed word products. -/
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
open BitSparseScalarSlotTrace (powerRun mulModRun inverseRun isZeroRun gather)
open BitSparsePaidFold (inv)

def powOut : T :=
  .mk (.fst .arg) (plus (plus (.snd (index 2)) (.snd (index 1))) (.snd .arg))
def powSecond : T := .app (.lam powOut)
  (modCode (.fst (.fst (index 2))) (.snd (.fst (index 2)))
    (.fst .arg) (.fst (.snd (index 2))))
def powFirst : T := .app (.lam powSecond)
  (modCode (.fst (.fst (index 1))) (.snd (.fst (index 1))) (.fst .arg) (.fst .arg))
def powBody : T := .branch (.snd (.snd .arg)) (.mk (.mk (lit 1) (lit 0)) (lit 1))
  (.app (.lam powFirst)
    (.app .self (.mk (.fst .arg) (.mk (.fst (.snd .arg)) (.app predCode (.snd (.snd .arg)))))))
def powStep (B : ℕ) := 2*modSteps B B+4*tick B

theorem pow_body {a : Word} (hf : RW f x) (ha : RW a y) (hw : w≤B) (hn : n≤B)
    (ok : (powerRun f w a n).2≤B) (ρ : T) :
    Priced RW powBody (push (.pair (.pair x (num w)) (.pair y (num n))) powBody ρ)
      (powerRun f w a n) ((n+1)*powStep B) := by
  induction n with
  | zero =>
    rw [num_zero,powerRun,zero_add,one_mul]
    exact ⟨.pair (num 1) .nil,(Within.arg.right.right.no
      ((Within.literal.mk .literal).mk .literal)).mono (by unfold powStep tick; omega),
      _,_,rfl,rfl,rfl⟩
  | succ n ih =>
    let u := powerRun f w a n
    let v := mulModRun f w u.1 u.1
    let z := mulModRun f w v.1 a
    change u.2+v.2+z.2≤B at ok
    let args := T.pair (.pair x (num w)) (.pair y (num (n+1)))
    let env := push args powBody ρ
    obtain ⟨t,et,ht⟩ := ih (by omega) (show u.2≤B by omega)
    have recd := (Within.self (x:=args)).app (Within.arg.left.mk
      (Within.arg.right.left.mk (predB Within.arg.right.right hn))) et
    let ut := T.pair t (num u.2)
    let first := push ut powFirst env
    have c1 := idx 1 args (env:=first) rfl
    have vle : v.2≤B := by omega
    obtain ⟨l,el,hl⟩ := mod_word hf ht ht hw vle c1.left.left c1.left.right
      Within.arg.left Within.arg.left
    let vt := T.pair l (num v.2)
    let second := push vt powSecond first
    have c2 := idx 2 args (env:=second) rfl
    have zle : z.2≤B := by omega
    obtain ⟨o,eo,ho⟩ := mod_word hf hl ha hw zle c2.left.left c2.left.right
      Within.arg.left c2.right.left
    let out := push (.pair o (num z.2)) powOut second
    have sub := plusB (idx 2 ut (env:=out) rfl).right (idx 1 vt (env:=out) rfl).right
      (show u.2+v.2≤B by omega)
    have ret := Within.arg.left.mk (plusB sub Within.arg.right ok)
    refine ⟨o,(Within.arg.right.right.positive (Nat.succ_pos n) (Within.lam.app recd
      (Within.lam.app el (Within.lam.app eo ret)))).mono ?_,ho⟩
    have b : modSteps B v.2≤modSteps B B := Nat.mul_le_mul_right _ (Nat.succ_le_succ vle)
    have c : modSteps B z.2≤modSteps B B := Nat.mul_le_mul_right _ (Nat.succ_le_succ zle)
    rw [Nat.succ_mul (n+1) (powStep B)]
    unfold z v u at c
    unfold v u at b
    unfold powStep tick
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.pow_body
