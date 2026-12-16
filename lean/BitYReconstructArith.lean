module

public import BitYPreCutoff
public import BitYArithmeticIntDiv
public import BitPublicBackendClock

@[expose] public section

/-! The arithmetic used by reconstruction. Products are charged in the
two operand widths, while signed division allows the square-width debit
of the original clock. These estimates also include producing the debit
as a binary value. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitPublicOrderClock (width addTicks mulTicks signedProduct signed_value)
open BitPublicLiftClock (divideTicks)
open BitYArithmetic (intDivCost intMulCost)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

def addInt (x y : T) := T.app (.app intAddCode x) y
def subInt (x y : T) := T.app (.app intSubCode x) y
def mulInt (x y : T) := T.app (.app intMulCode x) y
def divInt (x y : T) := T.app (.app intDivCode x) y
def modInt (x y : T) := T.app (.app intModCode x) y
def negInt (x : T) := T.app intNegCode x
def absInt (x : T) := T.app absCode x
def sz (x : T) := T.app sizeCode x
def suc (x : T) := T.app succCode x
def plus (x y : T) := T.app (.app addCode x) y
def times (x y : T) := T.app (.app mulCode x) y
def natural (n : ℕ) := T.literal (num n)
def signed (n : ℤ) := T.literal (integer n)

variable {x y ρ : T} {a b : ℤ} {i j : ℕ}

theorem add_int (x' : Within x ρ (integer a) i) (y' : Within y ρ (integer b) j) :
    Within (addInt x y) ρ (integer (a+b)) (i+j+121*(a.natAbs.size+b.natAbs.size)+125) := by
  obtain ⟨u,hu,ex⟩ := x'
  obtain ⟨v,hv,ey⟩ := y'
  exact Within.mono (BitYArithmetic.intAdd_counted ex ey) (by omega)

theorem sub_int (x' : Within x ρ (integer a) i) (y' : Within y ρ (integer b) j) :
    Within (subInt x y) ρ (integer (a-b)) (i+j+136*(a.natAbs.size+b.natAbs.size)+168) := by
  obtain ⟨u,hu,ex⟩ := x'
  obtain ⟨v,hv,ey⟩ := y'
  exact Within.mono (BitYArithmetic.intSub_counted ex ey) (by omega)

theorem mul_int (x' : Within x ρ (integer a) i) (y' : Within y ρ (integer b) j) :
    Within (mulInt x y) ρ (integer (a*b)) (i+j+intMulCost a.natAbs.size b.natAbs.size) := by
  obtain ⟨u,hu,ex⟩ := x'
  obtain ⟨v,hv,ey⟩ := y'
  exact Within.mono (BitYArithmetic.intMul_counted ex ey) (by omega)

theorem signed_mul (x' : Within x ρ (integer a) i) (y' : Within y ρ (integer b) j) :
    Within (mulInt x y) ρ (integer (signedProduct a b)) (i+j+intMulCost a.natAbs.size b.natAbs.size) := by
  rw [signed_value]
  exact mul_int x' y'

theorem div_int (x' : Within x ρ (integer a) i) (y' : Within y ρ (integer b) j) :
    Within (divInt x y) ρ (integer (a/b)) (i+j+intDivCost a.natAbs.size b.natAbs.size) := by
  obtain ⟨u,hu,ex⟩ := x'
  obtain ⟨v,hv,ey⟩ := y'
  exact Within.mono (BitYArithmetic.intDiv_counted ex ey) (by omega)

theorem mod_int (x' : Within x ρ (integer a) i) (y' : Within y ρ (integer b) j) :
    Within (modInt x y) ρ (integer (a%b)) (i+j+intDivCost a.natAbs.size b.natAbs.size) := by
  obtain ⟨u,hu,ex⟩ := x'
  obtain ⟨v,hv,ey⟩ := y'
  exact Within.mono (BitYArithmetic.intMod_counted ex ey) (by omega)

theorem neg_int (x' : Within x ρ (integer a) i) :
    Within (negInt x) ρ (integer (-a)) (i+15*a.natAbs.size+24) := by
  obtain ⟨u,hu,ex⟩ := x'
  exact Within.mono (BitYArithmetic.intNeg_counted ex) (by omega)

theorem abs_int (x' : Within x ρ (integer a) i) :
    Within (absInt x) ρ (num a.natAbs) (i+15*a.natAbs.size+15) := by
  obtain ⟨u,hu,ex⟩ := x'
  exact Within.mono (BitYArithmetic.abs_counted ex) (by omega)

def signedWidth (x : T) := suc (sz (absInt x))

theorem width_int (h : Within x ρ (integer a) i) :
    Within (signedWidth x) ρ (num (width a)) (i+68*width a+27) := by
  have s := succ_apply (size_apply (abs_int h))
  have w : a.natAbs.size.size≤a.natAbs.size := Nat.size_le.mpr Nat.lt_two_pow_self
  exact s.mono (by unfold width; omega)

theorem int_add_fee (A : ℕ) (a b : ℤ) :
    121*(a.natAbs.size+b.natAbs.size)+125≤10*addTicks A a b := by
  have t : 16*(width a+width b+1)≤16*(A+1)*(width a+width b+1) := by
    gcongr
    omega
  unfold addTicks width at t ⊢
  omega

theorem int_mul_fee (A : ℕ) (a b : ℤ) :
    intMulCost a.natAbs.size b.natAbs.size≤10*mulTicks A a b := by
  let u := a.natAbs.size
  let v := b.natAbs.size
  have t : 16*(u+2)*(v+2)≤16*(A+1)*(u+2)*(v+2) := by
    gcongr
    omega
  calc
    _ ≤ 10*(16*(u+2)*(v+2)) := by
      unfold intMulCost
      dsimp [u,v]
      nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ t

theorem int_div_fee (A : ℕ) (a b : ℤ) :
    intDivCost a.natAbs.size b.natAbs.size≤20*divideTicks A a b := by
  let u := a.natAbs.size
  let v := b.natAbs.size
  have eq : divideTicks A a b = 16*(A+1)*(u+v+3)^2 := by
    have h : width a+width b+1 = u+v+3 := by unfold width u v; omega
    simp only [divideTicks,h]
  have t : 16*(u+v+3)^2≤16*(A+1)*(u+v+3)^2 := by
    gcongr
    omega
  calc
    _ ≤ 20*(16*(u+v+3)^2) := by
      unfold intDivCost
      dsimp [u,v]
      nlinarith
    _ ≤ _ := by rw [eq]; exact Nat.mul_le_mul_left _ t

def addDebit (M X Y : T) := times (times (natural 16) (suc M))
  (suc (plus (signedWidth X) (signedWidth Y)))

def mulDebit (M X Y : T) := times
  (times (times (natural 16) (suc M)) (suc (signedWidth X))) (suc (signedWidth Y))

def divDebit (M X Y : T) :=
  let s := suc (plus (signedWidth X) (signedWidth Y))
  times (times (natural 16) (suc M)) (times s s)

def feeBook (B : ℕ) := 1000*(B+1)^2

end BitYReconstruct

#print axioms BitYReconstruct.int_mul_fee
