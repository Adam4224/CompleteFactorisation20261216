module

public import BitTapePrivateForestTravel
import all BitCantorPaidTreeBound

@[expose] public section

/-! Traverse only the reached children in their source order. The logarithmic
potential accounts for joins, suspensions, and the saved left subtree. -/
noncomputable section
namespace BitTape.Private.Forest
open BitXCode (T num smallTree)
open TreeIO (width state)
open BitYPre (outcomeTree)
open SmallFactorDispatcher (Outcome leaf divideFacts joined powered checkedPrime)
open SmallFactorStreamedWalk (afterInput)
open BitCantorPaidTreeBound (potential)
open private positive split_room power_room from BitCantorPaidTreeBound
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000

theorem traversal {P : Draw.Block Port} {cfg : T} {node : Node} {skip : Bool} {A H M U : ℕ}
    (policy : Admits P cfg node A H U) (hu : 1≤U) {h a : ℕ} (hh : h≤H) (ha : a≤A)
    (p : 0<a) {K : T} (space : Space A H M cfg K a) {w s : List Bool} {t : SmallPart.Tree a}
    (hit : walk node skip h a p w=some (t,s)) :
    width (smallTree t)≤unitWidth A H*potential a ∧ ∃ u, w=u++s ∧
      (step skip P).Travel .second (state (askState cfg h a K) true)
        (state (retState cfg (smallTree t) K) true) u (3*potential a*localPrice skip A H M U) := by
  let F := localPrice skip A H M U
  let B := unitWidth A H
  have bfit (a : ℕ) : B≤B*potential a := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left B (positive a)
  have ffit (a : ℕ) : F≤3*potential a*F := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right F (show 1≤3*potential a by have := positive a; omega)
  have hm := space_pos space
  induction h generalizing a K w s with
  | zero =>
    simp only [walk,SmallFactorStreamedTrials.ret,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨(leaf_width ha p).trans (bfit a),[],rfl,
      (finish_leaf space ha hh hu p (prepare_zero skip cfg K a)).mono (ffit a)⟩
  | succ h ih =>
    have hp : h≤H := by omega
    by_cases fast : skip ∧ a=1
    · simp only [walk,ite_eq_left fast,SmallFactorStreamedTrials.ret,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨(leaf_width ha p).trans (bfit a),[],rfl,
        (finish_leaf space ha hh hu p (by simpa only [ite_eq_left fast] using prepare_succ skip cfg K h a)).mono (ffit a)⟩
    simp only [walk,ite_eq_right fast] at hit
    obtain ⟨o,r,read,rest⟩ := then_some hit
    obtain ⟨u,wu,did⟩ := policy (h+1) a p hh ha read
    have round (bound : width (nextState cfg h a K o)≤M) :=
      request_round (skip:=skip) space ha hh fast did bound
    clear hit read did
    cases o with
    | one eq =>
      simp only [afterInput,SmallFactorStreamedTrials.ret,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      rw [small_tree_cast]
      have widthOne : width (.nil : T)≤B := unit_pos A H
      exact ⟨widthOne.trans (bfit a),u,wu,(round (space_leaf space widthOne)).mono (ffit a)⟩
    | prime prime =>
      simp only [afterInput,SmallFactorStreamedTrials.ret,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      have v : width (smallTree (.prime a (checkedPrime prime)))≤B := prime_width ha prime
      exact ⟨v.trans (bfit a),u,wu,(round (space_leaf space v)).mono (ffit a)⟩
    | exhausted big =>
      simp only [afterInput,SmallFactorStreamedTrials.ret,Option.some.injEq,Prod.mk.injEq] at rest
      obtain ⟨rfl,rfl⟩ := rest
      have v : width (smallTree (.exhausted a big))≤B := exhausted_width ha big
      exact ⟨v.trans (bfit a),u,wu,(round (space_leaf space v)).mono (ffit a)⟩
    | divide d =>
      let b := a/d.val
      let KR := T.pair (wantRight h d.val b) K
      have dl : d.val ≤ A := d.property.2.1.le.trans ha
      have dr : b≤A := (divideFacts d).2.1.le.trans ha
      have room := split_room d
      have lr : Space A H M cfg KR d.val :=
        space_grow space (r:=1) (by simpa only [Nat.mul_one] using frame_right hp dl dr K) (by omega)
      simp only [afterInput] at rest
      obtain ⟨tl,rs,hl,htr⟩ := then_some rest
      obtain ⟨tr,rightRead,eq⟩ := map_some htr
      subst t
      obtain ⟨wl,ul,el,L⟩ := ih hp dl (by have :=d.property.1; omega) lr hl
      have leftWidth : width (smallTree tl)≤B*potential d.val := wl
      let KJ := T.pair (wantJoin d.val b (smallTree tl)) K
      have join_room : width KJ≤width K+B*(potential d.val+1) := by
        have v := frame_join (H:=H) dl dr (smallTree tl) K
        unfold KJ
        rw [Nat.mul_add,Nat.mul_one]
        have v' : width (.pair (wantJoin d.val b (smallTree tl)) K)≤width K+B+width (smallTree tl) := v
        omega
      have rr : Space A H M cfg KJ b := space_grow space (r:=potential d.val+1) join_room (by dsimp only [b]; omega)
      obtain ⟨wr,ur,er,R⟩ := ih hp dr (by have :=(divideFacts d).1; omega) rr rightRead
      have rightWidth : width (smallTree tr)≤B*potential (a/d.val) := wr
      have joinedWidth : width (smallTree (joined d tl tr))≤B*potential a := by
        rw [split_tree]
        have v : width (splitTree d.val b (smallTree tl) (smallTree tr))≤width (smallTree tl)+width (smallTree tr)+B :=
          split_width dl dr _ _
        exact v.trans ((Nat.add_le_add_right (Nat.add_le_add leftWidth rightWidth) B).trans (by
          simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left B room))
      have one := round (space_old lr dl hp)
      have two := return_round (P:=P) (skip:=skip) (A:=A) (H:=H) hu hm (space_return lr wl) (space_old rr dr hp) le_rfl
        (finish_right cfg (smallTree tl) K _ _ _ _)
      have three := return_round (P:=P) (skip:=skip) (A:=A) (H:=H) hu hm (space_return rr wr)
        (space_return space joinedWidth) (n:=200) le_rfl (by
          rw [split_tree]
          exact finish_join cfg (smallTree tl) (smallTree tr) K _ _ _)
      have travel := (((one.trans L).trans two).trans R).trans three
      simp only [List.append_nil] at travel
      refine ⟨joinedWidth,(u++ul)++ur,?_,travel.mono ?_⟩
      · simp only [wu,el,er,List.append_assoc]
      · have total : 1+3*potential d.val+1+3*potential b+1≤3*potential a := by dsimp only [b]; omega
        have bound := Nat.mul_le_mul_right F total
        simp only [Nat.add_mul,Nat.one_mul] at bound
        exact bound
    | compress q =>
      let KP := T.pair (wantPower q.base (q.exponent-1)) K
      have qb : q.base≤A := q.base_lt.le.trans ha
      have qe := exponent_fit ha q
      have qp : 0<q.base := by have :=q.base_ge; omega
      have room := power_room q
      have bp : Space A H M cfg KP q.base :=
        space_grow space (r:=1) (by simpa only [Nat.mul_one] using frame_power (H:=H) qb qe K) room
      simp only [afterInput] at rest
      obtain ⟨t',ht,eq⟩ := map_some rest
      subst t
      obtain ⟨wt,ur,er,R⟩ := ih hp qb qp bp ht
      have wt' : width (smallTree t')≤B*potential q.base := wt
      have powerWidth : width (smallTree (powered q t'))≤B*potential a := by
        rw [power_tree]
        have v : width (powerTree q.base (q.exponent-1) (smallTree t'))≤width (smallTree t')+B := power_width qb qe _
        exact v.trans ((Nat.add_le_add_right wt' B).trans (by
          simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left B room))
      have one := round (space_old bp qb hp)
      have done := return_round (P:=P) (skip:=skip) (A:=A) (H:=H) hu hm (space_return bp wt)
        (space_return space powerWidth) (n:=200) le_rfl (by rw [power_tree]; exact finish_power cfg (smallTree t') K _ _ _)
      have travel := (one.trans R).trans done
      simp only [List.append_nil] at travel
      refine ⟨powerWidth,u++ur,by rw [wu,er,List.append_assoc],travel.mono ?_⟩
      have total : 1+3*potential q.base+1≤3*potential a := by omega
      have bound := Nat.mul_le_mul_right F total
      simpa only [Nat.add_mul,Nat.one_mul] using bound

end BitTape.Private.Forest
