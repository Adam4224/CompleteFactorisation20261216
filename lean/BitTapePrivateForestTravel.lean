module

public import BitTapePrivateForestWidth
public import BitTapePrivateForestSource
import all BitCantorPaidTreeBound

@[expose] public section

/-! The physical dispatcher shares one request interface across both trial
engines. Each controller transition preserves the unread fair suffix. -/
noncomputable section
namespace BitTape.Private.Forest
open BitXCode (T num smallTree)
open BitYCost (Call Within)
open TreeIO (width state)
open BitYPre (outcomeTree)
open SmallFactorDispatcher (Outcome leaf)
open BitCantorPaidTreeBound (potential)
open private positive from BitCantorPaidTreeBound
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

abbrev Port := Pair.Port

def Admits (P : Draw.Block Port) (cfg : T) (node : Node) (A H U : ℕ) : Prop :=
  ∀ h a (p : 0<a), h≤H → a≤A → ∀ {w : List Bool} {o : Outcome a} {tail : List Bool},
    node a p w=some (o,tail) → ∃ u, w=u++tail ∧
      P.Exec (state (request cfg h a) true) (state (outcomeTree o) false) u U

def Space (A H M : ℕ) (cfg K : T) (a : ℕ) : Prop :=
  width cfg+width K+unitWidth A H*(potential a+1)≤M

theorem space_old {A H M h a : ℕ} {cfg K : T} (s : Space A H M cfg K a) (ha : a≤A) (hh : h≤H) :
    width (askState cfg h a K)≤M := by
  have x := ask_width ha hh cfg K
  unfold Space at s
  rw [Nat.mul_add,Nat.mul_one] at s
  omega

theorem space_return {A H M a : ℕ} {cfg K t : T} (s : Space A H M cfg K a)
    (w : width t≤unitWidth A H*potential a) : width (retState cfg t K)≤M := by
  have x := ret_width (A:=A) (H:=H) cfg t K
  unfold Space at s
  rw [Nat.mul_add,Nat.mul_one] at s
  omega

theorem space_unit {A H M a : ℕ} {cfg K : T} (s : Space A H M cfg K a) :
    width cfg+width K+unitWidth A H≤M := by
  unfold Space at s
  rw [Nat.mul_add,Nat.mul_one] at s
  omega

theorem space_leaf {A H M a : ℕ} {cfg K t : T} (s : Space A H M cfg K a)
    (w : width t≤unitWidth A H) : width (retState cfg t K)≤M :=
  space_return s (w.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (unitWidth A H) (positive a)))

theorem space_grow {A H M a b : ℕ} {cfg K K' : T} (s : Space A H M cfg K a) {r : ℕ}
    (w : width K'≤width K+unitWidth A H*r) (fit : potential b+r≤potential a) : Space A H M cfg K' b := by
  have x := Nat.mul_le_mul_left (unitWidth A H) fit
  unfold Space at s ⊢
  simp only [Nat.mul_add,Nat.mul_one] at *
  omega

theorem space_pos {A H M a : ℕ} {cfg K : T} (s : Space A H M cfg K a) : 1≤M :=
  (unit_pos A H).trans (by have := space_unit s; omega)

theorem finish_leaf {P : Draw.Block Port} {skip : Bool} {A H M U h a : ℕ} {cfg K : T}
    (s : Space A H M cfg K a) (ha : a≤A) (hh : h≤H) (hu : 1≤U) (p : 0<a)
    (q : Call (prepareCode skip) (askState cfg h a K) (.pair .nil (.bit false)) (prepareFee a)) :
    (step skip P).Travel .second (state (askState cfg h a K) true)
      (state (retState cfg (smallTree (leaf a p)) K) true) [] (localPrice skip A H M U) := by
  have aa := Nat.size_le_size ha
  exact half_round (space_old s ha hh) (space_leaf s (leaf_width ha p)) (space_pos s) hu
    (by unfold prepareFee; omega) (fee_mono ha hh) q (commit_leaf p cfg K h)

theorem request_round {P : Draw.Block Port} {skip : Bool} {A H M U h a : ℕ} {cfg K : T}
    (s : Space A H M cfg K a) (ha : a≤A) (hh : h+1≤H) (no : ¬(skip ∧ a=1))
    {w : List Bool} {o : Outcome a}
    (path : P.Exec (state (request cfg (h+1) a) true) (state (outcomeTree o) false) w U)
    (after : width (nextState cfg h a K o)≤M) :
    (step skip P).Travel .second (state (askState cfg (h+1) a K) true)
      (state (nextState cfg h a K o) true) w (localPrice skip A H M U) := by
  have x := space_unit s
  have aa := Nat.size_le_size ha
  exact draw_round (u:=prepareFee a) (v:=commitFee a (h+1)) (space_old s ha hh) ((req_width ha hh cfg).trans (by omega))
    ((outcome_width (H:=H) ha o).trans (by omega)) after (by unfold prepareFee; omega)
    (fee_mono ha hh) le_rfl (by simpa only [ite_eq_right no] using prepare_succ skip cfg K h a)
    path (commit_node cfg K h o)

theorem return_round {P : Draw.Block Port} {skip act : Bool} {A H M U n : ℕ} {cfg t K y : T}
    (hu : 1≤U) (hm : 1≤M) (old : width (retState cfg t K)≤M) (new : width y≤M) (hn : n≤200)
    (p : Within finishReturn (TreeIO.frame finishReturn (.pair cfg (.pair t K))
      (TreeIO.frame commitBody (.pair .nil (retState cfg t K)) .nil)) (.pair y (.bit act)) n) :
    (step skip P).Travel .second (state (retState cfg t K) true) (state y act) [] (localPrice skip A H M U) := by
  have s := Nat.size_le_size (Nat.zero_le A)
  exact half_round (u:=prepareFee 0) (v:=n+50) old new hm hu (by unfold prepareFee; omega)
    (by unfold commitFee nodeFee BitYPre.walkWork; omega) (prepare_return skip cfg t K) (commit_return p)

end BitTape.Private.Forest
