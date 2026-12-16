module

public import NativeEulerJacobi
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The operation counter follows the actual compiled
Mathlib Jacobi reciprocity recursion, including its even divisions
and exact zero, one, and divisibility exits. -/
namespace NativeJacobiClock

open private fastJacobiSymAux fastJacobiSym from Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
set_option maxHeartbeats 1800000

def aux (a b : ℕ) (flip : Bool) (ha0 : 0<a) : ℤ×ℕ :=
  if ha4 : a % 4=0 then
    let t := aux (a/4) b flip (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha4)) (by decide))
    (t.1,t.2+1)
  else if ha2 : a % 2=0 then
    let t := aux (a/2) b (xor (b%8=3 ∨ b%8=5) flip)
      (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha2)) (by decide))
    (t.1,t.2+1)
  else if a=1 then (if flip then -1 else 1,1)
  else if hba : b%a=0 then (0,1)
  else
    let t := aux (b%a) a (xor (a%4=3 ∧ b%4=3) flip) (Nat.pos_of_ne_zero hba)
    (t.1,t.2+1)
termination_by a
decreasing_by
  · exact a.div_lt_self ha0 (by decide)
  · exact a.div_lt_self ha0 (by decide)
  · exact b.mod_lt ha0

theorem aux_value (a b : ℕ) (flip : Bool) (ha : 0<a) :
    (aux a b flip ha).1=fastJacobiSymAux a b flip ha := by
  induction a using Nat.strong_induction_on generalizing b flip with
  | ind a ih =>
    rw [aux,fastJacobiSymAux]
    split_ifs <;> try rfl
    · exact ih (a/4) (a.div_lt_self ha (by decide)) _ _ _
    · exact ih (a/2) (a.div_lt_self ha (by decide)) _ _ _
    · exact ih (b%a) (b.mod_lt ha) _ _ _

def rank (a b : ℕ) : ℕ := 2*a.size + if (b%a).size=a.size then 1 else 0

theorem rank_decreases_of_size {a b c d : ℕ} (size : c.size<a.size) :
    rank c d<rank a b := by
  unfold rank
  split <;> split <;> omega

theorem shorter_div2 {a : ℕ} (ap : 0<a) : (a/2).size<a.size := by
  have p : 0<a.size := Nat.size_pos.mpr ap
  have h := Nat.lt_size_self a
  have eq : 2^a.size=2^(a.size-1)*2 :=
    (congrArg (fun k : ℕ=>2^k) (show a.size=a.size-1+1 by omega)).trans (pow_succ ..)
  rw [eq] at h
  exact (Nat.size_le.mpr (show a/2<2^(a.size-1) by omega)).trans_lt (by omega)

theorem rank_decreases_of_mod {a b : ℕ} (ap : 0<a) :
    rank (b%a) a<rank a b := by
  let r := b%a
  have lt : r<a := Nat.mod_lt _ ap
  have rs : r.size≤a.size := Nat.size_le_size lt.le
  by_cases eq : r.size=a.size
  · have spos : 0<a.size := Nat.size_pos.mpr ap
    let h := 2^(a.size-1)
    have rn : h≤r := by
      by_contra! y
      have t := Nat.size_le.mpr y
      change r.size≤a.size-1 at t
      omega
    have an : a<2*h := by
      have t := Nat.lt_size_self a
      rw [show a.size=a.size-1+1 by omega,pow_succ] at t
      change a<h*2 at t
      omega
    have modsmall : a%r<h := by
      rw [Nat.mod_eq_sub_mod lt.le,Nat.mod_eq_of_lt (show a-r<r by omega)]
      omega
    have high : (a%r).size≤a.size-1 := Nat.size_le.mpr modsmall
    have near : (a%r).size≠r.size := by omega
    change rank r a<rank a b
    unfold rank
    change 2*r.size+(if (a%r).size=r.size then 1 else 0) <
      2*a.size+(if r.size=a.size then 1 else 0)
    rw [if_neg near,if_pos eq,eq]
    omega
  · exact rank_decreases_of_size (by omega : r.size<a.size)

theorem aux_count (a b : ℕ) (flip : Bool) (ha : 0<a) :
    (aux a b flip ha).2≤rank a b := by
  induction a using Nat.strong_induction_on generalizing b flip with
  | ind a ih =>
    have rankPos : 1≤rank a b := by
      have p := Nat.size_pos.mpr ha
      unfold rank
      split <;> omega
    rw [aux]
    split_ifs <;> try exact rankPos
    · have d : (a/4).size<a.size :=
        (Nat.size_le_size (by omega : a/4≤a/2)).trans_lt (shorter_div2 ha)
      exact (Nat.succ_le_succ (ih (a/4) (a.div_lt_self ha (by decide)) _ _ _)).trans
        (rank_decreases_of_size d)
    · exact (Nat.succ_le_succ (ih (a/2) (a.div_lt_self ha (by decide)) _ _ _)).trans
        (rank_decreases_of_size (shorter_div2 ha))
    · exact (Nat.succ_le_succ (ih (b%a) (b.mod_lt ha) _ _ _)).trans
        (rank_decreases_of_mod ha)

/-- The testing program enters the odd denominator part with a positive
base strictly below the denominator. -/
def meter (a b : ℕ) : ℤ×ℕ :=
  if h : a%b=0 then (0,1)
  else
    let t := aux (a%b) b false (Nat.pos_of_ne_zero h)
    (t.1,t.2+1)

theorem value (a b : ℕ) (b1 : 1<b) (bo : Odd b) :
    (meter a b).1=jacobiSym (a:ℤ) b := by
  have hb := Nat.odd_iff.mp bo
  rw [show jacobiSym (a:ℤ) b=fastJacobiSym (a:ℤ) b from congrFun (congrFun fastJacobiSym.eq a) b]
  rw [meter,fastJacobiSym]
  simp only [show b≠0 by omega,show b%2≠0 by omega,show b≠1 by omega,←Int.natCast_mod,
    Int.natCast_eq_zero,Int.natAbs_natCast,ite_false]
  by_cases h : a%b=0
  · simp [h]
  · simpa only [h,ite_false,dite_eq_right,not_false_eq_true] using aux_value (a%b) b false (Nat.pos_of_ne_zero h)

theorem count (a b : ℕ) (bp : 0<b) : (meter a b).2≤2*b.size+2 := by
  unfold meter
  split
  · omega
  · have ap : 0<a%b := Nat.pos_of_ne_zero ‹a%b≠0›
    have h := Nat.succ_le_succ (aux_count (a%b) b false ap)
    apply h.trans
    have sz := Nat.size_le_size (Nat.mod_lt a bp).le
    unfold rank
    split <;> omega

end NativeJacobiClock
