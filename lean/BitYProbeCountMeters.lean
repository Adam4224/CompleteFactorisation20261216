module

public import BitYProbeCountMeter
public import NativePrimeInstructionClock

@[expose] public section

/-! The Euclidean, quadratic-symbol and modular-power instruction
charges are computed using only bounded binary-register passes. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible NativePrimeInstructionClock
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

theorem gcd_pos (a b : ℕ) : 0 < (gcdMeter a b).2 := by
  rw [gcdMeter]
  split <;> simp

def unitFee (p : ℕ × ℕ) := if p.1=0 then 0 else 1

def gcdCounter : Counter where
  next p := (if p.1=0 then 0 else p.2%p.1,p.1)
  debt p := (gcdMeter p.1 p.2).2-1
  fee := unitFee
  pay := by
    rintro ⟨a,b⟩
    simp only [unitFee]
    by_cases h : a=0
    · subst a; simp [gcdMeter]
    rw [ite_eq_right h,ite_eq_right h,gcdMeter.eq_1 a b,dite_eq_right h]
    have := gcd_pos (b%a) a
    dsimp only
    omega
  decrease := by
    rintro ⟨a,b⟩
    dsimp only
    by_cases h : a=0
    · subst a; simp [gcdMeter]
    rw [ite_eq_right h,gcdMeter.eq_1 a b,dite_eq_right h]
    have := gcd_pos (b%a) a
    dsimp only
    omega
  size := by
    rintro ⟨a,b⟩
    dsimp only
    have := Nat.mod_le b a
    split <;> omega
  execute := by
    intro U a b w env x y
    exact ⟨x.onEqual (.const 0) (.const 0) (y.remainder x),x,
      x.onEqual (.const 0) (.const 0) (.const 1)⟩

open NativeJacobiClock (aux meter)

theorem aux_flip (a b : ℕ) (flip : Bool) (ha : 0<a) :
    (aux a b flip ha).2 = (aux a b false ha).2 := by
  induction a using Nat.strong_induction_on generalizing b flip with
  | ind a ih =>
    conv => lhs; rw [aux]
    conv => rhs; rw [aux]
    split
    · exact congrArg (·+1) (ih _ (Nat.div_lt_self ha (by decide : 1 < 4)) _ _ _)
    split
    · dsimp only
      apply congrArg (·+1)
      exact (ih _ (Nat.div_lt_self ha (by decide : 1 < 2)) b _ _).trans
        (ih _ (Nat.div_lt_self ha (by decide : 1 < 2)) b _ _).symm
    split
    · rfl
    split
    · rfl
    dsimp only
    apply congrArg (·+1)
    exact (ih _ (Nat.mod_lt b ha) a _ _).trans (ih _ (Nat.mod_lt b ha) a _ _).symm

def jacDebt (a b : ℕ) := if h : 0<a then (aux a b false h).2 else 0

def jacNext (p : ℕ × ℕ) :=
  (if p.1%4=0 then p.1/4 else if p.1%2=0 then p.1/2 else p.2%p.1,
    if p.1%4=0 then p.2 else if p.1%2=0 then p.2 else p.1)

theorem jac_step (a b : ℕ) :
    jacDebt (jacNext (a,b)).1 (jacNext (a,b)).2 + unitFee (a,b) = jacDebt a b := by
  by_cases h : a=0
  · subst a; simp [jacDebt,jacNext,unitFee]
  have pos : 0<a := by omega
  simp only [jacNext,unitFee,h,ite_false]
  conv => rhs; rw [jacDebt,dite_eq_left pos,aux]
  by_cases h4 : a%4=0
  · have hg := Nat.div_pos (Nat.le_of_dvd pos (Nat.dvd_of_mod_eq_zero h4)) (by decide)
    simp only [h4,ite_true,dite_true,jacDebt,dite_eq_left hg]
  by_cases h2 : a%2=0
  · have hg := Nat.div_pos (Nat.le_of_dvd pos (Nat.dvd_of_mod_eq_zero h2)) (by decide)
    simp only [h4,h2,ite_true,ite_false,dite_true,dite_false,jacDebt,dite_eq_left hg]
    exact congrArg (·+1) (aux_flip _ _ _ _).symm
  simp only [h4,h2,ite_false,dite_false]
  by_cases ho : a=1
  · subst a; simp [jacDebt,Nat.mod_one]
  by_cases hz : b%a=0
  · simp [ho,hz,jacDebt]
  simp only [ho,ite_false,dite_eq_right hz,jacDebt,dite_eq_left (Nat.pos_of_ne_zero hz)]
  exact congrArg (·+1) (aux_flip _ _ _ _).symm

def jacCounter : Counter where
  next := jacNext
  debt p := jacDebt p.1 p.2
  fee := unitFee
  pay := by rintro ⟨a,b⟩; exact jac_step a b
  decrease := by
    rintro ⟨a,b⟩
    dsimp only
    by_cases h : a=0
    · subst a; simp [jacDebt,Nat.mod_one]
    have hs := jac_step a b
    simp only [unitFee,h,ite_false] at hs
    omega
  size := by
    rintro ⟨a,b⟩
    simp only [jacNext]
    have := Nat.mod_le b a
    split_ifs <;> omega
  execute := by
    intro U a b w env x y
    have v := x.remainder (.const 4)
    have z := x.remainder (.const 2)
    exact ⟨v.onEqual (.const 0) (x.div (.const 4))
      (z.onEqual (.const 0) (x.div (.const 2)) (y.remainder x)),
      v.onEqual (.const 0) y (z.onEqual (.const 0) y x),
      x.onEqual (.const 0) (.const 0) (.const 1)⟩


def powFee (e : ℕ) := if e=0 then 0 else if e%2=1 then 2 else 1
def powDebt (e : ℕ) := (NativeModularPowerClock.meter (0:ZMod 1) e).2

theorem power_step {p : ℕ} (v : ZMod p) (e : ℕ) :
    (NativeModularPowerClock.meter v (e/2)).2 + powFee e =
      (NativeModularPowerClock.meter v e).2 := by
  induction e using Nat.binaryRec with
  | zero => simp [powFee]
  | bit b k ih =>
    conv => rhs; rw [NativeModularPowerClock.meter,Nat.binaryRec_eq b k (Or.inl (by simp))]
    cases b
    · rw [Nat.bit_false]
      have he : 2*k/2 = k := by omega
      simp only [powFee,he,Nat.mul_mod_right,ite_false,Bool.false_eq_true]
      cases k <;> simp [NativeModularPowerClock.meter]
    · rw [Nat.bit_true]
      have he : (2*k+1)/2 = k := by omega
      have hm : (2*k+1)%2=1 := by omega
      simp [powFee,he,hm,NativeModularPowerClock.meter]

theorem power_eq {p : ℕ} (v : ZMod p) (e : ℕ) :
    (NativeModularPowerClock.meter v e).2 = powDebt e := by
  unfold powDebt
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases h : e=0
    · subst e; simp [NativeModularPowerClock.meter]
    rw [← power_step v e,← power_step (0:ZMod 1) e,ih _ (by omega : e/2 < e)]

def powerCounter : Counter where
  next p := (p.1/2,p.2)
  debt p := powDebt p.1
  fee p := powFee p.1
  pay p := power_step _ _
  decrease := by
    rintro ⟨a,b⟩
    dsimp only
    by_cases h : a=0
    · subst a; simp [powDebt,NativeModularPowerClock.meter]
    have hs := power_step (0:ZMod 1) a
    unfold powDebt
    unfold powFee at hs
    split_ifs at hs <;> omega
  size := by
    rintro ⟨a,b⟩
    dsimp only
    omega
  execute := by
    intro U a b w env x y
    exact ⟨x.div (.const 2),y,x.onEqual (.const 0) (.const 0)
      ((x.remainder (.const 2)).onEqual (.const 1) (.const 2) (.const 1))⟩

variable {S : Type} {w a b : S → ℕ} {e : S → T}

theorem gcd_fee (x : Num e w a) (y : Num e w b) :
    Num e w (fun s => (gcdMeter (a s) (b s)).2) := by
  have count := ((Num.const 2).mul x.size).add (.const 2)
  have h := gcdCounter.run x y count (((Small.const 2).mul x.width).add (.const 2))
    (fun s => (Nat.sub_le _ _).trans (gcd_count _ _))
  exact (h.add (.const 1)).eq (fun s => Nat.sub_add_cancel (gcd_pos _ _))

theorem jac_fee (x : Num e w a) (y : Num e w b) (pos : ∀ s, 0 < b s) :
    Num e w (fun s => (meter (a s) (b s)).2) := by
  have eq (s : S) : (meter (a s) (b s)).2 = jacDebt (a s % b s) (b s)+1 := by
    unfold meter jacDebt
    split
    · rename_i h; simp [h]
    · rename_i h; simp [Nat.pos_of_ne_zero h]
  have count := ((Num.const 2).mul y.size).add (.const 2)
  have h := jacCounter.run (x.remainder y) y count
    (((Small.const 2).mul y.width).add (.const 2)) (fun s => by
      have bound := NativeJacobiClock.count (a s) (b s) (pos s)
      rw [eq] at bound
      exact (Nat.le_succ _).trans bound)
  exact (h.add (.const 1)).eq (fun s => (eq s).symm)

theorem power_fee (x : Num e w a) :
    Num e w (fun s => powDebt (a s)) := by
  exact powerCounter.run x (.const 0) ((Num.const 2).mul x.size) ((Small.const 2).mul x.width)
    (fun s => NativeModularPowerClock.count (0:ZMod 1) _)

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.gcd_fee
set_option linter.hashCommand false in
#print axioms BitYProbeCount.jac_fee
set_option linter.hashCommand false in
#print axioms BitYProbeCount.power_fee
