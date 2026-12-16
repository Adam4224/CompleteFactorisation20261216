module

public import BitYReconstructEntry
public import BitYReconstructKeyResidue
public import BitYReconstructSignedPower
public import BitYReconstructTests
public import BitYReconstructCenter

@[expose] public section

/-! One guard bill is paid even for a zero or an odd exponent.
The bookkeeping and arithmetic allowances use a single width. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitYFeasible (Small)
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (Family)
open BitYFlag (Ready)
open BitPublicOrderClock (Run width)
open BitPublicModularClock (unitTicks rationalFold guardRun powerRun)
open NativePrimeInstructionClock (gcdMeter)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

variable {A n k C B W w i j l m u v H : ℕ} {family : Family n k}
  {x y f M N K F P Z ρ : T} {z r : ZMod n} {e : Entry} {xs : List Entry}


namespace RationalFold

abbrev encode (n : ℕ) := runTree (outcomeTree (residue n) (n:=n))
def scale (A n k B C W : ℕ) := A.size+n.size+k.size+B+C+W+1

def bill (A : ℕ) (e : ℤ) := 32*(A+1)*(width e+1)^2
def billCode (M E : T) : T :=
  let w := suc (suc (sz (absInt E)))
  times (times (natural 32) (suc M)) (times w w)
def quad (w : ℕ) := 10000*(w+10)^2


theorem bill_pos (A : ℕ) (a : ℤ) : 0<bill A a := by unfold bill; positivity

theorem div_le {a : ℤ} (h : a.natAbs.size≤w) :
    BitYArithmetic.intDivCost a.natAbs.size (Int.natAbs 2).size ≤ 320*(w+5)^2 := by
  have r := int_div_fee 0 a 2
  unfold BitPublicLiftClock.divideTicks width at r
  rw [show (Int.natAbs 2).size=2 by decide] at r ⊢
  refine r.trans ?_
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_left 320 (Nat.pow_le_pow_left (by omega) 2)

theorem bill_run {a : ℤ} (ha : Within x ρ (integer a) i) (hm : Within y ρ (num A) j)
    (h : a.natAbs.size≤w) (fit : (bill A a).size≤w) :
    Within (billCode y x) ρ (num (bill A a)) (i+i+j+quad w) := by
  let b := width a+1
  let c := 32*(A+1)
  have pos : 0<b := by unfold b; omega
  have pc : 0<c := by unfold c; positivity
  have high : bill A a = c*(b*b) := by unfold bill c b; rw [pow_two]
  have c₁ : c≤bill A a := high.symm ▸ Nat.le_mul_of_pos_right c (Nat.mul_pos pos pos)
  have b₂ : b*b≤bill A a := high.symm ▸ Nat.le_mul_of_pos_left _ pc
  have b₁ : b≤bill A a := (Nat.le_mul_of_pos_right _ pos).trans b₂
  have s {k : ℕ} (le : k≤bill A a) := (Nat.size_le_size le).trans fit
  have aa : A+1≤c := Nat.le_mul_of_pos_left _ (by decide)
  have c₃ : 32≤c := Nat.le_mul_of_pos_right 32 (Nat.succ_pos _)
  have u := suc_small (width_int ha) (s ((Nat.le_succ _).trans b₁))
  have v := suc_small hm (s ((Nat.le_succ A).trans (aa.trans c₁)))
  have z := times_small (times_small (Within.literal (y:=num 32)) v (s (c₃.trans c₁)) (s (aa.trans c₁)))
    (times_small u u (s b₁) (s b₁)) (s c₁) (s b₂)
  rw [high]
  apply z.mono
  unfold quad width
  nlinarith

end RationalFold

open RationalFold (quad)

def rationalFoldWork (w : ℕ) :=
  signedPowerWork w+keyPrice w+(w+2)^BitYSeed.exp ModInput.guard_fast+4*quad w

theorem rationalFoldWork_mono : Monotone rationalFoldWork := by
  intro a b h
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (signedPowerWork_mono h) (keyPrice_mono h))
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _))
    (Nat.mul_le_mul_left _ (by unfold quad; gcongr))

theorem rationalFoldWork_small : Small id rationalFoldWork := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  exact ((signedPowerWork_small.add keyPrice_small).add ((w.add (.const 2)).pow _)).add
    ((Small.const 4).mul ((Small.const 10000).mul ((w.add (.const 10)).pow 2)))

end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.rationalFoldWork_small
