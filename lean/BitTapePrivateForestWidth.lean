module

public import BitTapePrivateForestPrice
import all BitCantorPaidTreeBound

@[expose] public section

/-! Local workspace bounds for an outstanding cofactor. Each continuation
stores two bounded numeric labels and at most one already joined subtree. -/
namespace BitTape.Private.Forest
open BitXCode (T num smallTree)
open TreeIO (width)
open SmallFactorDispatcher (Outcome leaf)
open BitYPre (outcomeTree)
open BitCantorPaidTreeBound (potential)
open private positive from BitCantorPaidTreeBound

def unitWidth (A H : ℕ) := 100*(A.size+H.size+1)

theorem unit_pos (A H : ℕ) : 1≤unitWidth A H := by unfold unitWidth; omega

theorem num_bound {x A : ℕ} (h : x≤A) : width (num x)≤4*A.size+1 := by
  exact (Genus.width_num x).trans (by have := Nat.size_le_size h; omega)

theorem ask_width {A H a h : ℕ} (ha : a≤A) (hh : h≤H) (cfg K : T) :
    width (askState cfg h a K)≤width cfg+width K+unitWidth A H := by
  have x := num_bound ha
  have y := num_bound hh
  simp only [askState,job,TreeIO.pair_width,TreeIO.nil_width,unitWidth]
  omega

theorem req_width {A H a h : ℕ} (ha : a≤A) (hh : h≤H) (cfg : T) :
    width (request cfg h a)≤width cfg+unitWidth A H := by
  have x := num_bound ha
  have y := num_bound hh
  simp only [request,job,TreeIO.pair_width,unitWidth]
  omega

theorem ret_width {A H : ℕ} (cfg t K : T) :
    width (retState cfg t K)≤width cfg+width K+width t+unitWidth A H := by
  have g : width (.bit true)=3 := rfl
  simp only [retState,TreeIO.pair_width,g,unitWidth]
  omega

theorem frame_right {A H h a b : ℕ} (hh : h≤H) (ha : a≤A) (hb : b≤A) (K : T) :
    width (.pair (wantRight h a b) K)≤width K+unitWidth A H := by
  have x := num_bound ha
  have y := num_bound hb
  have z := num_bound hh
  have g : width (.tag 0)=1 := rfl
  simp only [wantRight,TreeIO.pair_width,g,unitWidth]
  omega

theorem frame_join {A H a b : ℕ} (ha : a≤A) (hb : b≤A) (t K : T) :
    width (.pair (wantJoin a b t) K)≤width K+unitWidth A H+width t := by
  have x := num_bound ha
  have y := num_bound hb
  have g : width (.tag 1)=3 := rfl
  simp only [wantJoin,TreeIO.pair_width,g,unitWidth]
  omega

theorem frame_power {A H a e : ℕ} (ha : a≤A) (he : e.size≤A.size) (K : T) :
    width (.pair (wantPower a e) K)≤width K+unitWidth A H := by
  have x := num_bound ha
  have y := Genus.width_num e
  have g : width (.tag 2)=5 := rfl
  simp only [wantPower,TreeIO.pair_width,g,unitWidth]
  omega

theorem leaf_width {A H a : ℕ} (ha : a≤A) (p : 0<a) :
    width (smallTree (leaf a p))≤unitWidth A H := by
  unfold leaf
  split
  · rw [small_tree_cast]
    have := unit_pos A H
    exact this
  · have x := num_bound ha
    have g : width (.tag 1)=3 := rfl
    simp only [smallTree,TreeIO.pair_width,g,unitWidth]
    omega

theorem prime_width {A H a : ℕ} (ha : a≤A) (hp : a.Prime) :
    width (smallTree (.prime a (SmallFactorDispatcher.checkedPrime hp)))≤unitWidth A H := by
  have x := num_bound ha
  have g : width (.tag 0)=1 := rfl
  simp only [smallTree,TreeIO.pair_width,g,unitWidth]
  omega

theorem exhausted_width {A H a : ℕ} (ha : a≤A) (hp : 2≤a) :
    width (smallTree (.exhausted a hp))≤unitWidth A H := by
  have x := num_bound ha
  have g : width (.tag 1)=3 := rfl
  simp only [smallTree,TreeIO.pair_width,g,unitWidth]
  omega

theorem split_width {A H a b : ℕ} (ha : a≤A) (hb : b≤A) (l r : T) :
    width (splitTree a b l r)≤width l+width r+unitWidth A H := by
  have x := num_bound ha
  have y := num_bound hb
  have g : width (.tag 2)=5 := rfl
  simp only [splitTree,TreeIO.pair_width,g,unitWidth]
  omega

theorem power_width {A H a e : ℕ} (ha : a≤A) (he : e.size≤A.size) (t : T) :
    width (powerTree a e t)≤width t+unitWidth A H := by
  have x := num_bound ha
  have y := Genus.width_num e
  have g : width (.tag 3)=7 := rfl
  simp only [powerTree,TreeIO.pair_width,g,unitWidth]
  omega

theorem exponent_fit {a A : ℕ} (ha : a≤A) (p : SmallFactorPreparation.Power a) :
    (p.exponent-1).size≤A.size :=
  (Nat.size_le_size (Nat.sub_le ..)).trans ((exponent_width p).trans (Nat.size_le_size ha))

theorem outcome_width {A H a : ℕ} (ha : a≤A) (o : Outcome a) : width (outcomeTree o)≤unitWidth A H := by
  cases o with
  | one h => change 5≤unitWidth A H; unfold unitWidth; omega
  | prime h => change 7≤unitWidth A H; unfold unitWidth; omega
  | exhausted h => change 13≤unitWidth A H; unfold unitWidth; omega
  | divide d =>
    have y := num_bound (d.property.2.1.le.trans ha)
    have g : width (.tag 2)=5 := rfl
    simp only [outcomeTree,TreeIO.pair_width,g,TreeIO.nil_width,unitWidth]
    omega
  | compress p =>
    have y := num_bound (p.base_lt.le.trans ha)
    have z := Genus.width_num p.exponent
    have s := (exponent_width p).trans (Nat.size_le_size ha)
    have g : width (.tag 3)=7 := rfl
    simp only [outcomeTree,BitYPre.powerTree,TreeIO.pair_width,g,TreeIO.nil_width,unitWidth]
    omega

end BitTape.Private.Forest
