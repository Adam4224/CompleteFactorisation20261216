module

public import BitYFlagPaidAfter
public import BitYFlagPaidBill
import all BitCantorPaidTreeBound

@[expose] public section

/-! The charged walker runs precisely the same genus node on each reached
cofactor. The unary height never becomes a unary loop on absent children. -/
noncomputable section
namespace BitYFlagPaid
open BitXCode BitYCost BitYPre BitYPrivate
open BitCantorPaidTree (Receipt Kids after consume walk atNode)
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open private split_room power_room positive node_mono after_bound from BitCantorPaidTreeBound
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option autoImplicit false

open BitCantorPaidTreeBound (allowance walk_bound)

def reserve (A y L : ℕ) := (allowance A y L A).size

theorem reserve_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {a A : ℕ}
    (y L h : ℕ) (ha : a≤A) (pos : 0<a) (w : List Bool) :
    (walk rh grh y L h a pos w).paid.size≤reserve A y L := by
  have mono : potential a≤potential A := max_le_max le_rfl
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.log_mono_right ha)) _)
  exact Nat.size_le_size ((walk_bound rh grh y L h a A pos ha w).trans (Nat.mul_le_mul_right _ mono))

def addPay : T := .mk (.app (.app addCode .outer) (.fst .arg)) (.snd .arg)

def prepend {a : ℕ} (n : ℕ) (r : Result a) : Result a := ⟨n+r.paid,r.out⟩

theorem prepend_counted {a : ℕ} (n : ℕ) (r : Result a) :
    Within addPay (.pair (encode r) (.pair addPay (num n))) (encode (prepend n r))
      (15*n.size+64*r.paid.size+40) := by
  let env := T.pair (encode r) (.pair addPay (num n))
  have u : Within .outer env (num n) 3 := Within.outer
  have v : Within (.fst .arg) env (num r.paid) 3 := Within.arg.left
  exact (Within.mk (add_apply u v) Within.arg.right).mono (by omega)

def kernel : T :=
  let h := T.fst .arg
  let a := T.fst (.snd .arg)
  let w := T.snd (.snd .arg)
  let z := T.fst .outer
  let d := T.snd .outer
  let quiet := T.mk (.literal (num 0)) (walkPack (.literal .nil) w)
  let exhausted := T.mk (.literal (num 0)) (walkPack (.mk (.literal (.tag 1)) a) w)
  let same := T.app (.app eqCode a) (.literal (num 1))
  let next := T.app (.literal (.pair nodeCode .nil)) (.mk a (.mk z (.mk d w)))
  let pay := T.app (.lam billCode) (.mk a .outer)
  let step := T.app (.mk (.literal addPay) pay) (.app (.lam afterPay) next)
  .branch same (.branch h exhausted step) quiet

def frame (h a z d : ℕ) (w : List Bool) := T.pair (walkState h a w) (.pair kernel (treeParams z d))

def node (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L a : ℕ) (pos : 0<a) :=
  BitScreenArithmeticGenusPrefix.node rh grh BitCantorBudgetedTrial.execute a y L pos

private theorem consume_eq {a : ℕ} (n : ℕ) (o : Option (Outcome a × List Bool)) (kid : Kids) :
    consume ⟨n,o⟩ (after kid) = prepend n (reply kid o) := by
  cases o with
  | none => rfl
  | some x => cases x; rfl

theorem equation (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a : ℕ) (pos : 0<a)
    (one : a≠1) (w : List Bool) :
    walk rh grh y L (h+1) a pos w =
      prepend (BitCantorPaidNode.allowance a y L)
        (reply (walk rh grh y L h) (node rh grh y L a pos w)) := by
  rw [walk,dite_eq_right one]
  unfold atNode BitCantorPaidNode.run
  rw [ite_eq_left le_rfl]
  exact consume_eq (BitCantorPaidNode.allowance a y L) (node rh grh y L a pos w)
    (walk rh grh y L h)

def cost (a y L H A : ℕ) :=
  let z := cutoff y
  let d := SmallPart.trials (cutoffBits y) L
  nodePrice a z d+bill a z d+walkWork a H+158*reserve A y L+800

theorem walk_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {F A H : ℕ} (y L : ℕ) (fee : ∀ b≤A, cost b y L H A≤F)
    (h a : ℕ) (hh : h≤H) (ha : a≤A) (pos : 0<a) (w : List Bool) :
    Within kernel (frame h a (cutoff y) (SmallPart.trials (cutoffBits y) L) w)
      (encode (walk rh grh y L h a pos w)) (potential a*F) := by
  let z := cutoff y
  let d := SmallPart.trials (cutoffBits y) L
  induction h generalizing a w with
  | zero =>
    let env := frame 0 a z d w
    have aRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have ready : Within (.fst .arg) env .nil 3 := num_zero ▸ Within.arg.left
    have same := eq_apply aRep (Within.literal (y := num 1))
    have oneWidth : min a.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
    have allowed := fee a ha
    change nodePrice a z d+bill a z d+walkWork a H+158*reserve A y L+800≤F at allowed
    have enough := Nat.mul_le_mul_right F (positive a)
    rw [Nat.one_mul] at enough
    rw [walk,SmallFactorDispatcher.leaf]
    by_cases one : a=1
    · rw [dite_eq_left one]
      rw [decide_eq_true one] at same
      change Within kernel env (.pair (num 0) (.pair (.pair
        (smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)) (.bits w)) .nil)) _
      rw [smallTree_cast]
      refine (Within.yes same (Within.mk Within.literal
        (walkPack_counted (Within.literal (y := .nil)) tape))).mono ?_
      omega
    · rw [dite_eq_right one]
      rw [decide_eq_false one] at same
      have exhausted := walkPack_counted (Within.mk (Within.literal (y := .tag 1)) aRep) tape
      refine (Within.no same (Within.no ready (Within.mk Within.literal exhausted))).mono ?_
      omega
  | succ h ih =>
    let env := frame (h+1) a z d w
    have aRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have ready : Within (.fst .arg) env (num (h+1)) 3 := Within.arg.left
    have same := eq_apply aRep (Within.literal (y := num 1))
    have oneWidth : min a.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
    have allowed := fee a ha
    change nodePrice a z d+bill a z d+walkWork a H+158*reserve A y L+800≤F at allowed
    by_cases one : a=1
    · rw [walk,dite_eq_left one]
      rw [decide_eq_true one] at same
      change Within kernel env (.pair (num 0) (.pair (.pair
        (smallTree (one ▸ SmallPart.Tree.one : SmallPart.Tree a)) (.bits w)) .nil)) _
      rw [smallTree_cast]
      refine (Within.yes same (Within.mk Within.literal
        (walkPack_counted (Within.literal (y := .nil)) tape))).mono ?_
      have enough := Nat.mul_le_mul_right F (positive a)
      rw [Nat.one_mul] at enough
      omega
    · let r := reply (walk rh grh y L h) (node rh grh y L a pos w)
      have bound := reserve_bound rh grh y L (h+1) ha pos w
      rw [equation rh grh y L h a pos one] at bound ⊢
      change (BitCantorPaidNode.allowance a y L+r.paid).size≤reserve A y L at bound
      have bs := (Nat.size_le_size (Nat.le_add_right _ _)).trans bound
      have rs := (Nat.size_le_size (Nat.le_add_left _ _)).trans bound
      rw [decide_eq_false one] at same
      have calls (b : ℕ) (p : 0<b) (lt : b<a) (t : List Bool) :
          Call (.pair kernel (treeParams z d)) (walkState h b t)
            (encode (walk rh grh y L h b p t)) (potential b*F) :=
        ⟨kernel,treeParams z d,rfl,ih b (by omega) (lt.le.trans ha) p t⟩
      have widths (b : ℕ) (p : 0<b) (lt : b<a) (t : List Bool) :=
        reserve_bound rh grh y L h (lt.le.trans ha) p t
      have zv : Within (.fst .outer) env (num z) 4 := Within.outer.left
      have dv : Within (.snd .outer) env (num d) 4 := Within.outer.right
      have reached := Within.app (Within.literal (y:=.pair nodeCode .nil))
        (Within.mk aRep (Within.mk zv (Within.mk dv tape)))
        (node_counted rh grh y L pos w (.pair nodeCode .nil))
      have paid := Within.app Within.lam (Within.mk aRep Within.outer)
        (charge a y L (.pair billCode env))
      have next := after_counted calls widths w (node rh grh y L a pos w)
      have step := Within.app (Within.mk (Within.literal (y:=addPay)) paid)
        (Within.app Within.lam reached next) (prepend_counted (BitCantorPaidNode.allowance a y L) r)
      have fuel : walkWork a (h+1) ≤ walkWork a H := by
        have hsize := Nat.size_le_size hh
        unfold walkWork
        omega
      have keep : potential a*F=(potential a-1)*F+F := by
        conv_lhs => rw [show potential a=potential a-1+1 by have := positive a; omega]
        rw [Nat.add_mul,Nat.one_mul]
      rw [keep]
      refine (Within.no same (Within.positive ready (Nat.succ_pos h) step)).mono ?_
      dsimp only [z,d] at *
      omega

end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.walk_counted
