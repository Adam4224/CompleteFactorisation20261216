module

public import BitTapePrivateForestData
public import BitYPreAuto

@[expose] public section

/-! Return from one bounded cofactor task. Joining a split uses the
already computed left tree, and no further access to the fair tape. -/
namespace BitTape.Private.Forest
open BitXCode (T num smallTree)
open BitYCost (Within Call)
open BitYPre (eq_apply)
open SmallFactorDispatcher (leaf)
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000

def splitTree (a b : ℕ) (l r : T) :=
  T.pair (.tag 2) (.pair (.pair (num a) l) (.pair (num b) r))
def powerTree (a e : ℕ) (z : T) :=
  T.pair (.tag 3) (.pair (.pair (num a) z) (num e))

def finishReturn : T :=
  let cfg := T.fst .arg
  let t := T.fst (.snd .arg)
  let stack := T.snd (.snd .arg)
  let tag := T.fst (.fst stack)
  let data := T.snd (.fst stack)
  let tail := T.snd stack
  let first := T.fst data
  let second := T.fst (.snd data)
  let third := T.snd (.snd data)
  let right := askM cfg first third
    (.mk (.mk (.literal (.tag 1)) (.mk second (.mk third t))) tail)
  let join := retM cfg
    (.mk (.literal (.tag 2)) (.mk (.mk first third) (.mk second t))) tail
  let power := retM cfg
    (.mk (.literal (.tag 3)) (.mk (.mk first t) (.snd data))) tail
  .branch stack (reportM t false)
    (.branch tag (reportM right true) (.branch (.snd tag) (reportM join true) (reportM power true)))

def returnEnv (cfg t K ρ : T) :=
  TreeIO.frame finishReturn (.pair cfg (.pair t K)) ρ

theorem finish_nil (cfg t ρ : T) :
    Within finishReturn (returnEnv cfg t .nil ρ) (.pair t (.bit false)) 100 := by
  have h := within_eval% finishReturn at (returnEnv cfg t .nil ρ) using []
  exact h.mono (by decide)

theorem finish_right (cfg t K ρ : T) (h a b : ℕ) :
    Within finishReturn (returnEnv cfg t (.pair (wantRight h a b) K) ρ)
      (.pair (askState cfg h b (.pair (wantJoin a b t) K)) (.bit true)) 200 := by
  have w := within_eval% finishReturn at (returnEnv cfg t (.pair (wantRight h a b) K) ρ) using []
  exact w.mono (by decide)

theorem finish_join (cfg l r K ρ : T) (a b : ℕ) :
    Within finishReturn (returnEnv cfg r (.pair (wantJoin a b l) K) ρ)
      (.pair (retState cfg (splitTree a b l r) K) (.bit true)) 200 := by
  have w := within_eval% finishReturn at (returnEnv cfg r (.pair (wantJoin a b l) K) ρ) using []
  exact w.mono (by decide)

theorem finish_power (cfg t K ρ : T) (a e : ℕ) :
    Within finishReturn (returnEnv cfg t (.pair (wantPower a e) K) ρ)
      (.pair (retState cfg (powerTree a e t) K) (.bit true)) 200 := by
  have w := within_eval% finishReturn at (returnEnv cfg t (.pair (wantPower a e) K) ρ) using []
  exact w.mono (by decide)

theorem small_tree_cast {a b : ℕ} (e : a=b) (t : SmallPart.Tree a) :
    smallTree (e ▸ t) = smallTree t := by subst b; rfl

theorem split_tree {a : ℕ} (d : SmallFactorBranch.Divisor a)
    (l : SmallPart.Tree d.val) (r : SmallPart.Tree (a/d.val)) :
    smallTree (SmallFactorDispatcher.joined d l r) =
      splitTree d.val (a/d.val) (smallTree l) (smallTree r) := by
  unfold SmallFactorDispatcher.joined
  simp only [small_tree_cast,smallTree,splitTree]

theorem power_tree {a : ℕ} (w : SmallFactorPreparation.Power a)
    (t : SmallPart.Tree w.base) :
    smallTree (SmallFactorDispatcher.powered w t) = powerTree w.base (w.exponent-1) (smallTree t) := by
  unfold SmallFactorDispatcher.powered
  simp only [small_tree_cast,smallTree,powerTree]

def leafBody : T :=
  let cfg := T.fst .arg
  let a := T.fst (.snd .arg)
  let stack := T.snd (.snd .arg)
  let t := T.branch (.app (.app BitXCode.eqCode a) (.literal (num 1)))
    (.mk (.literal (.tag 1)) a) (.literal .nil)
  reportM (retM cfg t stack) true

theorem leaf_run {a : ℕ} (pos : 0<a) (cfg K ρ : T) :
    Within leafBody (TreeIO.frame leafBody (.pair cfg (.pair (num a) K)) ρ)
      (.pair (retState cfg (smallTree (leaf a pos)) K) (.bit true)) (100*a.size+210) := by
  let e := TreeIO.frame leafBody (.pair cfg (.pair (num a) K)) ρ
  have arg : Within .arg e (.pair cfg (.pair (num a) K)) 2 := Within.arg
  have test := eq_apply arg.right.left (Within.literal (y:=num 1))
  have le : min a.size (1:ℕ).size≤a.size := min_le_left _ _
  have tail := arg.right.right
  have control {p y : T} {n : ℕ} (v : Within p e y n) :=
    Within.mk (Within.mk arg.left (Within.mk (Within.mk (Within.literal (y:=T.bit true)) v) tail))
      (Within.literal (y:=T.bit true))
  unfold leaf
  by_cases eq : a=1
  · rw [decide_eq_true eq] at test
    rw [dite_eq_left eq,small_tree_cast]
    refine (control (test.yes (Within.literal (y:=.nil)))).mono ?_
    omega
  · rw [decide_eq_false eq] at test
    rw [dite_eq_right eq]
    refine (control (test.no (Within.mk (Within.literal (y:=T.tag 1)) arg.right.left))).mono ?_
    omega

end BitTape.Private.Forest
