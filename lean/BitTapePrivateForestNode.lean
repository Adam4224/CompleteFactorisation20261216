module

public import BitTapePrivateForestReturn
public import Batteries.Tactic.OpenPrivate
import all BitYPreWalkCost

@[expose] public section

/-! Translate one exact cofactor outcome into the next local DFS command. -/
namespace BitTape.Private.Forest
open BitXCode (T num predCode divCode)
open BitYCost (Within Call)
open BitYPre (outcomeTree pred_visit)
open SmallFactorDispatcher (Outcome)
open private div_runtime from BitYPreWalkCost
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

def nodeArg (cfg : T) (h a : ℕ) (o K : T) :=
  T.pair cfg (.pair (job h a) (.pair o K))

def nextNode : T :=
  let cfg := T.fst .arg
  let j := T.fst (.snd .arg)
  let h := T.app predCode (.fst j)
  let a := T.snd j
  let o := T.fst (.snd (.snd .arg))
  let K := T.snd (.snd (.snd .arg))
  let tag := T.fst o
  let v := T.fst (.snd o)
  let step := T.app (.app divCode a) v
  let right := T.mk (.literal (.tag 0)) (.mk h (.mk v step))
  let powerFrame := T.mk (.literal (.tag 2)) (.mk (.fst v) (.app predCode (.fst (.snd v))))
  let one := retM cfg (.literal .nil) K
  let prime := retM cfg (.mk (.literal (.tag 0)) a) K
  let blocked := retM cfg (.mk (.literal (.tag 1)) a) K
  let divided := askM cfg h v (.mk right K)
  let compressed := askM cfg h (.fst v) (.mk powerFrame K)
  .branch tag (reportM one true)
    (.branch (.snd tag) (reportM prime true)
      (.branch (.snd (.snd tag)) (reportM divided true)
        (.branch (.snd (.snd (.snd tag))) (reportM compressed true) (reportM blocked true))))

def nextState (cfg : T) (h a : ℕ) (K : T) (o : Outcome a) : T :=
  match o with
  | .one _ => retState cfg .nil K
  | .prime _ => retState cfg (.pair (.tag 0) (num a)) K
  | .exhausted _ => retState cfg (.pair (.tag 1) (num a)) K
  | .divide d => askState cfg h d.val (.pair (wantRight h d.val (a/d.val)) K)
  | .compress w => askState cfg h w.base (.pair (wantPower w.base (w.exponent-1)) K)

theorem exponent_width {a : ℕ} (p : SmallFactorPreparation.Power a) : p.exponent.size≤a.size := by
  apply Nat.size_le_size
  exact (Nat.lt_two_pow_self (n:=p.exponent)).le.trans
    ((Nat.pow_le_pow_left p.base_ge _).trans_eq p.eqn)

def nodeFee (a h : ℕ) := BitYPre.walkWork a h+400

theorem node_run {a : ℕ} (h : ℕ) (cfg K ρ : T) (o : Outcome a) :
    Within nextNode (TreeIO.frame nextNode (nodeArg cfg (h+1) a (outcomeTree o) K) ρ)
      (.pair (nextState cfg h a K o) (.bit true)) (nodeFee a (h+1)) := by
  let e := TreeIO.frame nextNode (nodeArg cfg (h+1) a (outcomeTree o) K) ρ
  have Arg : Within .arg e (nodeArg cfg (h+1) a (outcomeTree o) K) 2 := Within.arg
  have Cfg := Arg.left
  have Tree := Arg.right.right.left
  have Tag := Tree.fst
  have A := Arg.right.left.right
  have K' := Arg.right.right.right
  have H := pred_visit Arg.right.left.left
  rw [Nat.add_sub_cancel] at H
  have ret {P z : T} {n : ℕ} (u : Within P e z n) :=
    (Within.mk (Within.mk Cfg (Within.mk (Within.mk (Within.literal (y:=T.bit true)) u) K')))
      (Within.literal (y:=T.bit true))
  have ask {P R d s : T} {i j : ℕ} (v : Within P e d i) (k : Within R e s j) :=
    (Within.mk (Within.mk Cfg (Within.mk (Within.mk (Within.literal (y:=T.nil)) (Within.mk H v)) (Within.mk k K'))))
      (Within.literal (y:=T.bit true))
  cases o with
  | one eq =>
    exact (Within.no Tag (ret (Within.literal (y:=T.nil)))).mono (by unfold nodeFee BitYPre.walkWork; omega)
  | prime hp =>
    exact (Within.yes Tag (Within.no Tag.snd (ret (Within.mk (Within.literal (y:=T.tag 0)) A)))).mono
      (by unfold nodeFee BitYPre.walkWork; omega)
  | exhausted large =>
    exact (Within.yes Tag (Within.yes Tag.snd (Within.yes Tag.snd.snd (Within.yes Tag.snd.snd.snd
      (ret (Within.mk (Within.literal (y:=T.tag 1)) A)))))).mono
      (by unfold nodeFee BitYPre.walkWork; omega)
  | divide d =>
    have label := Tree.right.left
    have b := div_runtime (a:=a) (b:=d.val) A label
    have frame := Within.mk (Within.literal (y:=T.tag 0)) (Within.mk H (Within.mk label b))
    exact (Within.yes Tag (Within.yes Tag.snd (Within.no Tag.snd.snd (ask label frame)))).mono
      (by unfold nodeFee BitYPre.walkWork; omega)
  | compress w =>
    have label := Tree.right.left.left
    have ex := pred_visit (a:=w.exponent) Tree.right.left.right.left
    have frame := Within.mk (Within.literal (y:=T.tag 2)) (Within.mk label ex)
    have size := exponent_width w
    exact (Within.yes Tag (Within.yes Tag.snd (Within.yes Tag.snd.snd (Within.no Tag.snd.snd.snd
      (ask label frame))))).mono (by unfold nodeFee BitYPre.walkWork; omega)

def commitBody : T :=
  let out := T.fst .arg
  let state := T.snd .arg
  let cfg := T.fst state
  let control := T.fst (.snd state)
  let payload := T.snd control
  let stack := T.snd (.snd state)
  let r := T.app (.lam finishReturn) (.mk cfg (.mk payload stack))
  let one := T.app (.lam leafBody) (.mk cfg (.mk (.snd payload) stack))
  let node := T.app (.lam nextNode) (.mk cfg (.mk payload (.mk out stack)))
  .branch (.fst control) (.branch out one node) r

def commitCode := T.pair commitBody .nil

def commitFee (a h : ℕ) := nodeFee a h+1000

theorem commit_leaf {a : ℕ} (pos : 0<a) (cfg K : T) (h : ℕ) :
    Call commitCode (.pair .nil (askState cfg h a K))
      (.pair (retState cfg (BitXCode.smallTree (SmallFactorDispatcher.leaf a pos)) K) (.bit true)) (commitFee a h) := by
  apply Call.body
  let e := TreeIO.frame commitBody (.pair .nil (askState cfg h a K)) .nil
  have r := leaf_run pos cfg K e
  have v : Within .arg e (.pair .nil (askState cfg h a K)) 2 := Within.arg
  have go := Within.app Within.lam (v.right.left.mk (v.right.right.left.right.right.mk v.right.right.right)) r
  exact (v.right.right.left.left.no (v.left.no go)).mono (by unfold commitFee nodeFee BitYPre.walkWork; omega)

theorem commit_node {a : ℕ} (cfg K : T) (h : ℕ) (o : Outcome a) :
    Call commitCode (.pair (outcomeTree o) (askState cfg (h+1) a K))
      (.pair (nextState cfg h a K o) (.bit true)) (commitFee a (h+1)) := by
  apply Call.body
  let e := TreeIO.frame commitBody (.pair (outcomeTree o) (askState cfg (h+1) a K)) .nil
  have v : Within .arg e (.pair (outcomeTree o) (askState cfg (h+1) a K)) 2 := Within.arg
  have go := Within.app Within.lam
    (v.right.left.mk (v.right.right.left.right.mk (v.left.mk v.right.right.right))) (node_run h cfg K e o)
  cases o <;> exact (v.right.right.left.left.no (v.left.yes go)).mono (by unfold commitFee; omega)

theorem commit_return {cfg t K y : T} {act : Bool} {n : ℕ}
    (p : Within finishReturn (TreeIO.frame finishReturn (.pair cfg (.pair t K))
      (TreeIO.frame commitBody (.pair .nil (retState cfg t K)) .nil))
      (.pair y (.bit act)) n) :
    Call commitCode (.pair .nil (retState cfg t K)) (.pair y (.bit act)) (n+50) := by
  apply Call.body
  let e := TreeIO.frame commitBody (.pair .nil (retState cfg t K)) .nil
  have v : Within .arg e (.pair .nil (retState cfg t K)) 2 := Within.arg
  have go := Within.app Within.lam (v.right.left.mk (v.right.right.left.right.mk v.right.right.right)) p
  exact (v.right.right.left.left.yes go).mono (by omega)

end BitTape.Private.Forest
