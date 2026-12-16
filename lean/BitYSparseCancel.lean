module

public import BitYSparseWordMul

@[expose] public section

/-! Each cancellation combines a coefficient lookup, multiplication by
one bit, a shift and a word addition. Prices are the returned run counts. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}


def cancelOut : T :=
  .mk (.fst .arg)
    (plus (plus (plus (plus (lit 1) (.snd (index 3))) (.snd (index 2))) (.snd (index 1)))
      (.snd .arg))
def cancelShift : T :=
  .app (.lam cancelOut) (walk addBody (.snd (.snd (index 3))) (.fst .arg))
def cancelScale : T :=
  .app (.lam cancelShift) (walk shiftBody (.fst (.snd (index 2))) (.fst .arg))
def cancelRead : T :=
  .app (.lam cancelScale) (walk scaleBody (.fst .arg) (.fst (.fst (index 1))))
def cancelBody : T :=
  .app (.lam cancelRead)
    (walk lookupBody (plus (.snd (.fst .arg)) (.fst (.snd .arg))) (.snd (.snd .arg)))
def cancelCode (f w n a : T) : T :=
  .app (.lam cancelBody) (.mk (.mk f w) (.mk n a))

theorem cancel_word {u : T} {l : ℕ} (hf : RW f x) (ha : RW a y) (hw : w+n≤B)
    (ok : (cancelRun f w n a).2≤B) (ef : Within p ρ x i) (ew : Within q ρ (num w) j)
    (en : Within r ρ (num n) k) (ea : Within u ρ y l) :
    Priced RW (cancelCode p q r u) ρ (cancelRun f w n a)
      (i+j+k+l+scaleSteps B (cancelRun f w n a).2) := by
  let d := getRun (w+n) a
  let s := scaleRun d.1 f
  let t := shiftRun s.1 n
  let o := addRun a t.1
  change 1+d.2+s.2+t.2+o.2≤B at ok
  let args := T.pair (.pair x (num w)) (.pair (num n) y)
  let env := push args cancelBody ρ
  have wp : Within (.snd (.fst .arg)) env (num w) 4 := Within.arg.left.right
  have sum := plusB wp Within.arg.right.left hw
  obtain ⟨ud,ed,hd⟩ := lookup_word ha hw (show d.2≤B by omega) sum Within.arg.right.right
  let vd := T.pair ud (num d.2)
  let rd := push vd cancelRead env
  have ff := idx 1 args (env:=rd) rfl
  obtain ⟨us,es,hs⟩ := scale_word hd hf (show s.2≤B by omega) Within.arg.left ff.left.left
  let vs := T.pair us (num s.2)
  let rs := push vs cancelScale rd
  have nn := idx 2 args (env:=rs) rfl
  obtain ⟨ut,et,ht⟩ := shift_word hs (show n≤B by omega) (show t.2≤B by omega)
    nn.right.left Within.arg.left
  let vt := T.pair ut (num t.2)
  let rt := push vt cancelShift rs
  have aa := idx 3 args (env:=rt) rfl
  obtain ⟨uo,eo,ho⟩ := add_word ha ht (show o.2≤B by omega) aa.right.right Within.arg.left
  let ro := push (.pair uo (num o.2)) cancelOut rt
  have step := plusB .literal (idx 3 vd (env:=ro) rfl).right (show 1+d.2≤B by omega)
  have cs := plusB step (idx 2 vs (env:=ro) rfl).right (show 1+d.2+s.2≤B by omega)
  have ct := plusB cs (idx 1 vt (env:=ro) rfl).right (show 1+d.2+s.2+t.2≤B by omega)
  have out := Within.arg.left.mk (plusB ct Within.arg.right ok)
  have run := Within.lam.app ((ef.mk ew).mk (en.mk ea)) (Within.lam.app ed
    (Within.lam.app es (Within.lam.app et (Within.lam.app eo out))))
  refine ⟨_,run.mono ?_,ho⟩
  change _ ≤ i+j+k+l+scaleSteps B (1+d.2+s.2+t.2+o.2)
  simp only [steps,scaleSteps,Nat.add_mul,one_mul,mul_left_comm _ 3 (tick _),
    mul_left_comm _ 16 (tick _)]
  unfold o t s d tick
  omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.cancel_word
