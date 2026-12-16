module

public import BitYSparseGather

@[expose] public section

/-! A counted evaluator for the actual packed-product receipt, including
its work field. The gather callback already charges four slots per digit.
The adjustment below supplies the rest of the exact source overhead. -/
namespace BitYSparseCode
open BitXCode BitYCost BitSparseScalarSlotTrace
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {B n m i j k w : ℕ} {x y z t p q r ρ : T} {a b f : Word}

open BitSparseCorePrice (Packed unpack product)
open BitSparsePaidFold (mul)

def productOut : T :=
  receipt (.fst .arg)
    (plus (plus (.snd (index 1)) (.fst (.snd .arg)))
      (plus (times (lit 4) (.fst (.fst (index 2)))) (lit 8)))
def productSave : T :=
  .app (.lam productOut) (gatherCode (.fst (.fst (index 1))) (.fst .arg))
def productBody : T :=
  .app (.lam productSave)
    (modCode (.snd (.fst .arg)) (.fst (.fst .arg))
      (unpackCode (.fst (.fst .arg)) (.fst (.snd .arg)))
      (unpackCode (.fst (.fst .arg)) (.snd (.snd .arg))))
def productCode (w f a b : T) : T := .app (.lam productBody) (.mk (.mk w f) (.mk a b))
def productCost (w : ℕ) :=
  let B := 50*(w+1)^2
  2*unpackCost w+modSteps B B+gatherCost w B+5*tick B

theorem product_counted {u : T} {l : ℕ} {a b : Packed w} (hf : f.length≤w+1)
    (h : RW f x) (ha : RPacked w a y) (hb : RPacked w b z)
    (ew : Within p ρ (num w) i) (ef : Within q ρ x j)
    (ea : Within r ρ y k) (eb : Within u ρ z l) :
    ∃ t,Within (productCode p q r u) ρ (paid t (mul f hf a b).work)
      (i+j+k+l+productCost w) ∧ RPacked w (product f a b) t := by
  let B := 50*(w+1)^2
  let d := mulModRun f w (SparseBitField.ofBlock (unpack a)) (SparseBitField.ofBlock (unpack b))
  let s := gather w d.1
  have ok : d.2+s.2+8*(w+1)≤B := (mul f hf a b).fits
  have hw : w≤B := by omega
  have hd : d.2≤B := by omega
  let args := T.pair (.pair (num w) x) (.pair y z)
  let env := push args productBody ρ
  have width : Within (.fst (.fst .arg)) env (num w) 4 := Within.arg.left.left
  obtain ⟨a',e1,h1⟩ := unpack_eval ha width Within.arg.right.left
  obtain ⟨b',e2,h2⟩ := unpack_eval hb width Within.arg.right.right
  obtain ⟨v,ev,hv⟩ := mod_word h h1 h2 hw hd Within.arg.left.right width e1 e2
  let vt := T.pair v (num d.2)
  let le := push vt productSave env
  have cap := idx 1 args (env:=le) rfl
  obtain ⟨r,er,hr⟩ := gather_eval hv hw (show s.2+4*w≤B by omega) cap.left.left Within.arg.left
  let out := push (paid r (s.2+4*w)) productOut le
  have cost := idx 1 vt (env:=out) rfl
  have subtotal := plusB cost.right Within.arg.right.left (show d.2+(s.2+4*w)≤B by omega)
  have four := times_eval (Within.literal (y:=num 4)) (idx 2 args (env:=out) rfl).left.left
  have adj := plusB four .literal (show 4*w+8≤B by omega)
  have bill := plusB subtotal adj (show d.2+(s.2+4*w)+(4*w+8)≤B by omega)
  rw [show d.2+(s.2+4*w)+(4*w+8)=(mul f hf a b).work by
    change _=d.2+s.2+8*(w+1)
    omega] at bill
  have run := Within.lam.app ((ew.mk ef).mk (ea.mk eb)) (Within.lam.app ev
    (Within.lam.app er (paid_eval Within.arg.left bill)))
  refine ⟨r,run.mono ?_,?_⟩
  · have bound : modSteps B d.2≤modSteps B B := Nat.mul_le_mul_right _ (Nat.succ_le_succ hd)
    have := Nat.size_le_size hw
    rw [show Nat.size 4=3 by decide]
    change _ ≤ i+j+k+l+(2*unpackCost w+modSteps B B+gatherCost w B+5*tick B)
    unfold d at bound
    unfold tick
    omega
  · rw [←(packed_product f a b hf).1]
    exact hr

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.product_counted
