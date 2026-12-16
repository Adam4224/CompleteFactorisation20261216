module

public import BitYSparsePower

@[expose] public section

/-! Count both branches of inversion, including the zero shortcut. -/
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

def invOut := powOut
def invPow : T :=
  .app (.lam invOut) (walk powBody (.fst (index 2))
    (.mk (.fst .arg) (minus (.snd (.fst (index 2))) (lit 1))))
def invStep : T :=
  .branch (.fst .arg)
    (.app (.lam invPow) (modCode (.fst (.fst (index 1))) (.snd (.fst (index 1)))
      (.snd (index 1)) (.snd (index 1))))
    (.mk (lit 0) (.snd .arg))
def invBody : T := .app (.lam invStep) (.app (.lam zeroBody) (.snd .arg))
def invWordCost (w B : ℕ) :=
  steps B B+modSteps B B+(w+1)*powStep B+4*tick B

theorem inv_word {a : Word} (hf : RW f x) (ha : RW a y) (wp : 0<w) (hw : w≤B)
    (ok : (inverseRun f w a).2≤B) (ρ : T) :
    Priced RW invBody (push (.pair (.pair x (num w)) y) invBody ρ) (inverseRun f w a)
      (invWordCost w B) := by
  let args := T.pair (.pair x (num w)) y
  let env := push args invBody ρ
  let d := isZeroRun a
  let v := mulModRun f w a a
  let u := powerRun f w v.1 (w-1)
  have le : d.2≤B := by
    unfold inverseRun at ok
    dsimp only at ok
    split at ok
    · exact ok
    · change d.2+v.2+u.2≤B at ok
      omega
  have ey : Within (.snd .arg) env y 3 := Within.arg.right
  have test := Within.lam.app ey (zero_body ha le env)
  have small : steps B (isZeroRun a).2≤steps B B := Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
  unfold inverseRun at ok ⊢
  simp only at ok ⊢
  cases he : (isZeroRun a).1 with
  | true =>
    rw [he] at test
    simp only [ite_true]
    exact ⟨.nil,(Within.lam.app test (Within.arg.left.yes
      (Within.literal.mk Within.arg.right))).mono (by unfold invWordCost tick; omega),rfl⟩
  | false =>
    rw [he] at test ok
    simp only [Bool.false_eq_true,ite_false] at ok ⊢
    change d.2+v.2+u.2≤B at ok
    let dt := T.pair (.bit false) (num d.2)
    let sub := push dt invStep env
    have cap := idx 1 args (env:=sub) rfl
    have vle : v.2≤B := by omega
    obtain ⟨l,el,hl⟩ := mod_word hf ha ha hw vle cap.left.left cap.left.right cap.right cap.right
    let vt := T.pair l (num v.2)
    let pw := push vt invPow sub
    have c2 := idx 2 args (env:=pw) rfl
    have cnt := minusB c2.left.right .literal hw (show 1≤B by omega)
    obtain ⟨t,et,ht⟩ := pow_body hf hl hw (show w-1≤B by omega) (show u.2≤B by omega) pw
    have next := Within.lam.app (c2.left.mk (Within.arg.left.mk cnt)) et
    let out := push (.pair t (num u.2)) invOut pw
    have part := plusB (idx 2 dt (env:=out) rfl).right (idx 1 vt (env:=out) rfl).right
      (show d.2+v.2≤B by omega)
    have ret := Within.arg.left.mk (plusB part Within.arg.right ok)
    refine ⟨t,(Within.lam.app test (Within.arg.left.no
      (Within.lam.app el (Within.lam.app next ret)))).mono ?_,ht⟩
    have b : modSteps B (mulModRun f w a a).2≤modSteps B B :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ vle)
    have c := Nat.mul_le_mul_right (powStep B) (show w-1+1≤w+1 by omega)
    unfold invWordCost tick
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.inv_word
