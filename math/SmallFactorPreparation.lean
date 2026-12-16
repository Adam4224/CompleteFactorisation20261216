module

public import SmallFactorBranch
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. Bounded trial division and integer bisection for perfect
powers before a cofactor reaches the genus-two splitter. -/
namespace SmallFactorPreparation
open SmallFactorBranch GuardedCantorArithmetic GuardedCantorRecognition
set_option maxHeartbeats 2000000

def rootSearch (a k : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | n+1, lo =>
    let mid := lo+2^n
    rootSearch a k n (if mid^k≤a then mid else lo)

theorem rootSearch_exact {a b k : ℕ} (hk : k≠0) (power : b^k=a)
    (n lo : ℕ) (low : lo≤b) (high : b<lo+2^n) : rootSearch a k n lo=b := by
  induction n generalizing lo with
  | zero => simp only [rootSearch,pow_zero] at *; omega
  | succ n ih =>
    simp only [rootSearch]
    have test : (lo+2^n)^k≤a ↔ lo+2^n≤b := by rw [←power]; exact Nat.pow_le_pow_iff_left hk
    rw [pow_succ] at high
    by_cases h : lo+2^n≤b
    · rw [if_pos (test.mpr h)]
      exact ih _ h (by omega)
    · rw [if_neg (mt test.mp h)]
      exact ih _ low (by omega)

structure Power (a : ℕ) where
  base : ℕ
  exponent : ℕ
  base_ge : 2≤base
  base_lt : base<a
  exponent_ge : 2≤exponent
  eqn : base^exponent=a

def tryPower (a k : ℕ) : Option (Power a) :=
  let b := rootSearch a k a.size 0
  if h : 2≤b ∧ b<a ∧ 2≤k ∧ b^k=a then
    some ⟨b,k,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

theorem findSome_none {α β : Type*} (f : α→Option β) (xs : List α) :
    xs.findSome? f=none ↔ ∀x∈xs,f x=none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?_cons,List.mem_cons,forall_eq_or_imp]
    cases e : f x <;> simp [ih,e]

def power (a : ℕ) : Option (Power a) := (List.range a.size).findSome? (tryPower a)

theorem noPower {a : ℕ} (noneFound : power a=none) (b k : ℕ) (hb : 2≤b)
    (hk : 2≤k) : a≠b^k := by
  intro eq
  have small : b<a := by
    rw [eq]
    simpa only [pow_one] using ((Nat.pow_lt_pow_iff_right (by omega : 1<b)).mpr (show 1<k by omega))
  have bounded : k<a.size := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact (Nat.pow_le_pow_left hb k).trans_lt (eq ▸ Nat.lt_size_self a)
  have bsearch := rootSearch_exact (by omega : k≠0) eq.symm a.size 0
    (Nat.zero_le b) (by simpa using small.trans (Nat.lt_size_self a))
  have missing := (findSome_none (tryPower a) (List.range a.size)).mp noneFound k (List.mem_range.mpr bounded)
  simp only [tryPower,bsearch,dif_pos (show 2≤b ∧ b<a ∧ 2≤k ∧ b^k=a from ⟨hb,small,hk,eq.symm⟩),Option.some_ne_none] at missing

local instance properDec (a d : ℕ) : Decidable (proper a d) := inferInstanceAs (Decidable (1<d ∧ d<a ∧ d∣a))

def trialDivisor (a z : ℕ) : Option (Divisor a) :=
  (List.range (min a (z+1))).findSome? fun d =>
    if h : proper a d then some ⟨d,h⟩ else none

theorem noTrial {a z p : ℕ} (noneFound : trialDivisor a z=none)
    (h : proper a p) : z<p := by
  by_contra! hz
  have mem : p∈List.range (min a (z+1)) :=
    List.mem_range.mpr (lt_min h.2.1 (by omega))
  have missing := (findSome_none _ _).mp noneFound p mem
  simp [h] at missing

inductive Step (a : ℕ) where
  | one (eqn : a=1)
  | prime (cert : a.Prime)
  | divide (d : Divisor a)
  | compress (w : Power a)
  | curves (nontrivial : 1<a) (composite : ¬a.Prime)

def prepare (a z : ℕ) (pos : 0<a) : Step a :=
  if h : a=1 then .one h else
  match trialDivisor a z with
  | some d => .divide d
  | none =>
    if p : a.Prime then .prime p else
    match power a with
    | some w => .compress w
    | none => .curves (by omega) p

theorem curveInputs {a z : ℕ} {pos : 0<a} {h : 1<a} {comp : ¬a.Prime}
    (reached : prepare a z pos=.curves h comp) {p : ℕ} (pp : p.Prime) (pd : p∣a) :
    z<p ∧ ∀k≥2,a≠p^k := by
  have pa : p<a := lt_of_le_of_ne (Nat.le_of_dvd pos pd) (fun eq => comp (eq ▸ pp))
  have properp : proper a p := ⟨pp.one_lt,pa,pd⟩
  unfold prepare at reached
  simp only [dif_neg (by omega : a≠1)] at reached
  cases e : trialDivisor a z with
  | some d => simp [e] at reached
  | none =>
    rw [e] at reached
    simp only [dif_neg comp] at reached
    cases w : power a with
    | some d => simp [w] at reached
    | none => exact ⟨noTrial e properp,fun k hk => noPower w p k pp.two_le hk⟩

end SmallFactorPreparation
#print axioms SmallFactorPreparation.curveInputs
