module

public import BitYPreRootCode
public import BitYPreWidths

@[expose] public section

/-! A visit bound on the emitted perfect-power bisection. Each reached
predecessor closure uses one interval midpoint and one power comparison. -/
noncomputable section
namespace BitYPre

set_option maxRecDepth 12000

open BitXCode BitYCost
open BitYArithmetic (powCost powStepCost)
open BitYDelayed (delay smaller)

def rootShiftCost (b : ℕ) : ℕ := b * powStepCost (b+1)+18
def rootTestCost (b : ℕ) : ℕ := b * powStepCost (b*b+1)+18
def rootRoundCost (b : ℕ) : ℕ := rootShiftCost b + rootTestCost b+300*b+400
def rootCost (b n : ℕ) : ℕ := n*rootRoundCost b+65

def rootBelow (a k n : ℕ) (ρ cap : T) : T :=
  match n with
  | 0 => .nil
  | n+1 => delay smaller (num n) (rootHandler a k ρ) cap

theorem root_prepare (a k n : ℕ) (ρ cap : T) :
    BitYDelayCost.Prepare smaller (num n) (rootHandler a k ρ) cap (rootBelow a k n ρ cap) (15*n.size+21) := by
  cases n with
  | zero =>
    intro q
    rw [num_zero]
    exact ((BitYDelayCost.stop smaller (rootHandler a k ρ) cap) q).mono (by decide)
  | succ n => exact BitYDelayCost.number n (rootHandler a k ρ) cap

theorem size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))

theorem pow_cap {m n u v : ℕ} (size : n.size ≤ u) (out : max 1 (m^n).size ≤ v) :
    powCost m n ≤ u * powStepCost v +18 := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul size
  unfold powStepCost
  gcongr

theorem root_loop (a k b n lo : ℕ) (ρ cap : T) (wa : a.size ≤ b) (wk : k ≤ b)
    (wn : n ≤ b) (room : lo+2^n ≤ 2^b) :
    Call (.pair rootBody (rootFrame a k n ρ (rootBelow a k n ρ cap))) (num lo)
      (num (SmallFactorPreparation.rootSearch a k n lo)) (rootCost b n) := by
  induction n generalizing lo with
  | zero =>
    simpa only [rootCost,Nat.zero_mul,Nat.zero_add,SmallFactorPreparation.rootSearch,rootBelow] using
      root_zero a k lo ρ .nil
  | succ n ih =>
    let old := fp (num lo) rootBody (rootFrame a k (n+1) ρ (rootBelow a k (n+1) ρ cap))
    let t := delay smaller (num n) (rootHandler a k ρ) cap
    let sp := fp (num lo) (.lam rootStepBody) (fp (num n) (.lam (.lam rootStepBody)) old)
    let env := fp t rootStepBody sp
    let delta := T.app (.app powCode (.literal (num 2))) (index 2)
    let midpoint := T.app (.app addCode (index 1)) delta
    let mid := lo+2^n
    let test := T.app (.app leCode (.app (.app powCode (index 0)) (index 7))) (index 8)
    let choice := T.branch test (index 2) (index 0)
    let cont := T.app (.app (.lam (.app .arg (.literal .nil))) (index 1)) choice
    let inner := fp (num mid) cont env
    let newLo := if mid^k ≤ a then mid else lo
    have lw : lo.size ≤ b := by
      apply Nat.size_le.mpr
      have h : 0 < 2^(n+1) := Nat.pow_pos (by decide)
      omega
    have poww : (2^n : ℕ).size ≤ b+1 := by rw [Nat.size_pow]; omega
    have powshift : powCost 2 n ≤ rootShiftCost b :=
      pow_cap ((size_self n).trans (by omega)) (max_le (by omega) poww)
    have shift : Within delta env (num (2^n)) (rootShiftCost b+7) :=
      (pow_apply Within.literal (indexed 2 (show _ = num n from rfl))).mono (by omega)
    have calcMid : Within midpoint env (num mid) (rootShiftCost b+79*b+99) :=
      (add_apply (indexed 1 (show _ = num lo from rfl)) shift).mono (by omega)
    have mw : mid.size ≤ b := midpoint_width room
    have pw : (mid^k).size ≤ b*b+1 := (BitYArithmetic.size_pow mid k).trans
      (Nat.add_le_add_right (Nat.mul_le_mul wk mw) 1)
    have powerCost : powCost mid k ≤ rootTestCost b := pow_cap ((size_self k).trans wk) (max_le (by omega) pw)
    have powered : Within (.app (.app powCode (index 0)) (index 7)) inner (num (mid^k)) (rootTestCost b+18) :=
      (pow_apply (indexed 0 (show _ = num mid from rfl)) (indexed 7 (show _ = num k from rfl))).mono (by omega)
    have maybe := le_apply powered (indexed 8 (show _ = num a from rfl))
    have testCost : Within test inner (.bit (decide (mid^k ≤ a))) (rootTestCost b+38*b+73) :=
      maybe.mono (by have h := min_le_right (mid^k).size a.size; omega)
    have branch := bool_branch testCost (indexed 2 (show _ = num lo from rfl)) (indexed 0 (show _ = num mid from rfl))
    have chooseLo : Within choice inner (num newLo) (rootTestCost b+38*b+80) := by
      by_cases good : mid^k ≤ a
      · simpa only [good,newLo,decide_true,ite_true,show max (2*2+2) (2*0+2) = 6 by decide] using branch
      · simpa only [good,newLo,decide_false,Bool.false_eq_true,ite_false,
          show max (2*2+2) (2*0+2) = 6 by decide] using branch
    have request : Within (.app (.lam (.app .arg (.literal .nil))) (index 1)) inner
        (.pair rootBody (rootFrame a k n ρ (rootBelow a k n ρ cap))) (15*n.size+48) :=
      (root_request (indexed 1 (show _ = t from rfl)) (root_prepare a k n ρ cap)).mono (by omega)
    have newRoom : newLo+2^n ≤ 2^b := by
      dsimp only [newLo,mid]
      rw [pow_succ] at room
      split <;> omega
    have next := ih newLo (by omega) newRoom
    have step : Call (rootSuccessor n lo old) t (num (SmallFactorPreparation.rootSearch a k (n+1) lo))
        (rootCost b n+rootShiftCost b+rootTestCost b+132*b+230) := by
      apply Call.body
      change Within (.app (.lam cont) midpoint) env _ _
      rw [SmallFactorPreparation.rootSearch]
      have count := Within.app (ρ := env) Within.lam calcMid (next.run request chooseLo)
      have ns : n.size ≤ b := (size_self n).trans (by omega)
      exact count.mono (by omega)
    have run := root_succ step
    have ns : (n+1).size ≤ b := (size_self _).trans wn
    obtain ⟨code,capture,eq,h⟩ := run
    exact ⟨code,capture,eq,h.mono (by unfold rootCost rootRoundCost; rw [Nat.add_mul n 1,one_mul]; omega)⟩

theorem root_search_counted {a k b n lo p q r s : ℕ} {A K N L ρ : T}
    (arg : Within A ρ (num a) p) (exp : Within K ρ (num k) q) (bound : Within N ρ (num n) r)
    (initial : Within L ρ (num lo) s) (wa : a.size ≤ b) (wk : k ≤ b) (wn : n ≤ b)
    (room : lo+2^n ≤ 2^b) :
    Within (.app (.app (.app (.app YPrograms.code.SmallFactorPreparation.rootSearch A) K) N) L) ρ
      (num (SmallFactorPreparation.rootSearch a k n lo)) (p+q+r+s+rootCost b n+15*n.size+86) := by
  let body := T.app (.app (.app (.lam (.lam (BitYDelayed.call smaller))) (index 1))
    (.app (.app YPrograms.code.SmallFactorPreparation.rootSearch._f (index 3)) (index 2))) (index 0)
  let env := fp (num lo) body (fp (num n) (.lam body) (fp (num k) (.lam (.lam body))
    (fp (num a) (.lam (.lam (.lam body))) ρ)))
  let cap := BitYDelayCost.closure smaller (num n) env
  have digit : Within (index 1) env (num n) 4 := indexed 1 rfl
  have ha : Within (index 3) env (num a) 8 := indexed 3 rfl
  have hk : Within (index 2) env (num k) 6 := indexed 2 rfl
  have head := BitYDelayCost.enter digit (root_handler ha hk) (root_prepare a k n env cap)
    (root_handler_first a k n env) (root_handler_second a k n env (rootBelow a k n env cap))
  have final : Within body env (num (SmallFactorPreparation.rootSearch a k n lo))
      (rootCost b n+15*n.size+78) :=
    ((root_loop a k b n lo env cap wa wk wn room).run head (indexed 0 (show _ = num lo from rfl))).mono (by omega)
  change Within (.app (.app (.app (.app (.lam (.lam (.lam (.lam body)))) A) K) N) L) ρ _ _
  exact (Within.app (Within.app (Within.app (Within.app Within.lam arg Within.lam) exp Within.lam) bound Within.lam)
    initial final).mono (by omega)

end BitYPre
