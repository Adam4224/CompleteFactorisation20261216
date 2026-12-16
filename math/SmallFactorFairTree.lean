module

public import SmallFactorFairBlocks
public import Mathlib.Data.Nat.Size
public import SmallFactorLiteralPrepare
public import SmallFactorTreeGuarantee

@[expose] public section

/-! Astra 6.2. A genus-two branch draws the packet for the current
cofactor from the unused word. A split runs its left child and then
its right child on successive bits. The bit bound holds on every path. -/
noncomputable section
namespace SmallFactorFairTree
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw SmallFactorFairBlocks
open SmallFactorPreparation SmallFactorBranch SmallFactorDispatcher SmallFactorTreePrice
open SmallFactorTreeGuarantee GuardedCantorRecognition

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L : ℕ)

def after {a : ℕ} (children : (v : ℕ)→0<v→Reader (SmallPart.Tree v)) :
    Outcome a→Reader (SmallPart.Tree a)
  | .one eq=>.done (eq ▸ SmallPart.Tree.one)
  | .prime prime=>.done (.prime a (checkedPrime prime))
  | .exhausted big=>.done (.exhausted a big)
  | .divide d=>
    let f:=divideFacts d
    (children d.val (by have :=d.property.1;omega)).bind fun l=>
      mapped (children (a/d.val) (by omega)) (joined d l)
  | .compress w=>mapped (children w.base (by have :=w.base_ge;omega)) (powered w)

def walk : (h a : ℕ)→0<a→Reader (SmallPart.Tree a)
  | 0,a,p=>.done (leaf a p)
  | h+1,a,p=>
    if one : a=1 then .done (one ▸ SmallPart.Tree.one) else
    (block a y L).bind (fun packet=>after (walk h) (SmallFactorLiteralPrepare.next rh grh a y L p packet))

def bitsPerNode (B y L : ℕ) := SmallPart.trials (cutoffBits y) L*(8*B.size)

theorem depth (B : ℕ) : ∀ h a (p : 0<a),a≤B →
    (walk rh grh y L h a p).depth≤charge a*bitsPerNode B y L := by
  intro h
  induction h with
  | zero=>intro a _ _;exact Nat.zero_le _
  | succ h ih=>
    intro a p le
    rw [walk]
    split
    · exact Nat.zero_le _
    · rename_i notOne
      let b:=bitsPerNode B y L
      have first : (block a y L).depth≤b := (depth_block a y L).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.size_le_size le)))
      have live:=chargePositive (show 1<a by omega)
      have eq : b+(charge a-1)*b=charge a*b := by
        rw [Nat.add_comm,←Nat.succ_mul]
        exact congrArg (fun i=>i*b) (show (charge a-1).succ=charge a by omega)
      apply le_trans (depth_bind _ _ ((charge a-1)*b) ?_)
        ((Nat.add_le_add_right first _).trans eq.le)
      intro packet
      cases SmallFactorLiteralPrepare.next rh grh a y L p packet with
      | one e=>exact Nat.zero_le _
      | prime hp=>exact Nat.zero_le _
      | exhausted gt=>exact Nat.zero_le _
      | divide d=>
        have f:=divideFacts d
        have left:=ih d.val (by have :=d.property.1;omega) (d.property.2.1.le.trans le)
        have right:=ih (a/d.val) (by omega) (f.2.1.le.trans le)
        have split:=Nat.mul_le_mul_right b (chargeOfSplit d)
        rw [Nat.add_mul] at split
        exact (depth_bind _ _ (charge (a/d.val)*b) (fun _=>(depth_map _ _).trans right)).trans
          ((Nat.add_le_add_right left _).trans split)
      | compress w=>
        have hs:=ih w.base (by have :=w.base_ge;omega) (w.base_lt.le.trans le)
        exact ((depth_map _ _).trans hs).trans (Nat.mul_le_mul_right b (chargeOfPower w))

end SmallFactorFairTree
set_option linter.hashCommand false in
#print axioms SmallFactorFairTree.depth
