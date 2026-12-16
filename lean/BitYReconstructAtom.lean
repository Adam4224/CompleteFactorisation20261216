module

public import BitYReconstructExpand
public import BitYReconstructProduct

@[expose] public section

noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}

def negativeFee (A : ℕ) (a : ℤ) := 16*(A+1)*(width a+1)
def negativeCode (m v : T) := times (times (natural 16) (suc m)) (suc (signedWidth v))

theorem negative_counted {a : ℤ} (h : Within x ρ (num A) i) (v : Within y ρ (integer a) j)
    (fit : (negativeFee A a).size≤B) :
    Within (negativeCode x y) ρ (num (negativeFee A a))
      (i+j+68*width a+feeBook B) := by
  have sm {b : ℕ} (hb : b≤negativeFee A a) : b.size≤B := (Nat.size_le_size hb).trans fit
  have z : 16*(A+1)≤negativeFee A a := Nat.le_mul_of_pos_right _ (by omega)
  have a₀ : 16≤16*(A+1) := Nat.le_mul_of_pos_right _ (by omega)
  have a₁ : A+1≤16*(A+1) := Nat.le_mul_of_pos_left _ (by decide)
  have w : width a+1≤negativeFee A a := Nat.le_mul_of_pos_left _ (by positivity)
  have cap := times_small (Within.literal (y:=num 16)) (suc_small h (sm (by omega))) (sm (by omega))
    (sm (by omega))
  have out := times_small cap (suc_small (width_int v) (sm (by omega))) (sm z) (sm w)
  exact out.mono (by unfold feeBook; nlinarith)

def asInt (p : T) := T.mk (.literal .nil) p
def atomHead : T :=
  let m := T.outer.fst
  let a := T.outer.snd
  let p := asInt T.arg.fst
  let q := asInt T.arg.snd
  let word := T.mk (mulInt a p) (.mk (negInt q) (.literal .nil))
  .app (.lam billThree) (.mk (scaleCode m a word) (.mk (mulDebit m a p) (negativeCode m q)))

def atomRun (A : ℕ) (a : ℤ) (v : Atom) : Run Word :=
  let w := scaleRun A a (atomWord a v)
  (w.1,mulTicks A a (v.point.1:ℤ)+w.2+negativeFee A (v.point.2:ℤ))

def atomWork (B : ℕ) := wordWork B+2*feeBook B+160*B+550

theorem atom_counted (A B : ℕ) (a : ℤ) (v : Atom) (fit : (atomRun A a v).2.size≤B) :
    Call (.pair atomHead (.pair (num A) (integer a))) (coordTree v)
      (runTree wordTree (atomRun A a v)) (atomWork B*(atomRun A a v).2) := by
  let p : ℤ := v.point.1
  let q : ℤ := v.point.2
  let w := scaleRun A a (atomWord a v)
  let e := push (coordTree v) atomHead (.pair (num A) (integer a))
  have m : Within T.outer.fst e (num A) 4 := Within.outer.fst
  have lead : Within T.outer.snd e (integer a) 4 := Within.outer.snd
  have x : Within (asInt T.arg.fst) e (integer p) 5 := .mk .literal Within.arg.fst
  have y : Within (asInt T.arg.snd) e (integer q) 5 := .mk .literal Within.arg.snd
  have small {n : ℕ} (le : n≤mulTicks A a p+w.2+negativeFee A q) : n.size≤B :=
    (Nat.size_le_size le).trans fit
  have cp := mul_debit m lead x (small (by omega))
  have cq := negative_counted m y (small (by omega))
  have word := (mul_int lead x).mk ((neg_int y).mk (Within.literal (y:=T.nil)))
  have sc := scale_counted (p:=atomWord a v) m lead word (small (by change w.2≤_; omega))
  have done := bill_three (wordTree w.1) e (a:=mulTicks A a p) (b:=w.2) (c:=negativeFee A q)
    (small (by omega)) (small (by omega)) (small (by omega)) (small (by omega))
  apply Call.body
  refine (Within.app .lam (sc.mk (cp.mk cq)) done).mono ?_
  have pa := int_mul_fee A a p
  have pb := mul_ticks_width A a p
  have pc : width q+1 ≤ negativeFee A q := Nat.le_mul_of_pos_left _ (by positivity)
  have pos : 0<mulTicks A a p+w.2+negativeFee A q := by omega
  have costs := Nat.le_mul_of_pos_right (2*feeBook B+160*B+450) pos
  have hw := Nat.mul_le_mul_left (wordWork B) (show w.2≤mulTicks A a p+w.2+negativeFee A q by omega)
  change _ ≤ atomWork B*(mulTicks A a p+w.2+negativeFee A q)
  rw [show atomWork B=wordWork B+(2*feeBook B+160*B+450)+100 by unfold atomWork; omega,
    Nat.add_mul (wordWork B+(2*feeBook B+160*B+450)) 100 _,Nat.add_mul (wordWork B) _ _]
  have pq : q.natAbs.size ≤ width q := Nat.le_succ _
  unfold w at *
  omega
end BitYReconstruct
#print axioms BitYReconstruct.atom_counted
