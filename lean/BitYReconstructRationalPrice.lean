module

public import BitYReconstructRationalBill
public import BitYReconstructRationalFoldWork

@[expose] public section

/-! A common width bound gives one polynomial visit multiplier.
The ordering invoice already pays for every encounter, even when
the modular fold exits at its first combined item. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open NativeMixedLedger (Family)
open LiteralPublicRational (Entry sorted combine code)
open BitPublicBackendClock (keyWidths combineRun combine_value rationalRun)
open BitPublicRationalReserve (exponentMass)
open BitPublicModularClock (rationalFold)
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000
variable {A n k C B W i j l m u : ℕ} {family : Family n k}
variable {M N K F P ρ f : T} {xs : List Entry}

namespace Rational

def sortUnits (w : ℕ) := (2*(40*w+70)+80*w+600)*w

theorem sort_counted (p : Within P ρ (listTree entryTree xs) i)
    (keys : keyWidths xs ≤ W) (fit : xs.length.size ≤ W) :
    Within (sortEntries P) ρ (listTree entryTree (sorted xs))
      (i+sortUnits W*xs.length+40) := by
  have cap := Nat.mul_le_mul_right xs.length
    (Nat.mul_le_mul_left (2*(40*W+70)+80*W+600) fit)
  exact (sort_entries_counted p fit keys).mono (by unfold Sort.sortFee sortUnits; omega)

theorem local_small : Small id (fun w=>sortUnits w+work w+combineWork w+160*w+1000) := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  have a : Small id sortUnits :=
    ((((Small.const 2).mul (((Small.const 40).mul w).add (.const 70))).add
      ((Small.const 80).mul w)).add (.const 600)).mul w
  have b : Small id debitFactorWork :=
    (w.mul (((Small.const 64).mul w).add (.const 60))).add (.const 22)
  have c : Small id work := (((Small.const 10).mul b).add ((Small.const 1000).mul w)).add (.const 2000)
  have d : Small id feeBook := (Small.const 1000).mul ((w.add (.const 1)).pow 2)
  have e : Small id combineWork := ((((Small.const 3).mul d).add ((Small.const 1200).mul w)).add
    (.const 1900)).add (.const 100)
  exact ((((a.add c).add e).add ((Small.const 160).mul w))).add (.const 1000)

end Rational
open Rational (sortUnits work)
def rationalWork (w : ℕ) :=
  rationalFoldWork w+(sortUnits w+work w+combineWork w+160*w+1000)

theorem rationalWork_mono : Monotone rationalWork := by
  intro a b h
  apply Nat.add_le_add (rationalFoldWork_mono h)
  unfold sortUnits work debitFactorWork combineWork combineLocal feeBook
  gcongr

theorem rationalWork_small : Small id rationalWork := rationalFoldWork_small.add Rational.local_small

namespace Rational
theorem cover (w t x y z : ℕ) (le : t+1≤z) :
    rationalFoldWork w*(x+1) + sortUnits w*t + work w*(t+1) + combineWork w*y +
      160*w+900 ≤ rationalWork w*(x+y+z+1) := by
  have b := Nat.mul_le_mul_left (rationalFoldWork w) (show x+1≤x+y+z+1 by omega)
  have c := Nat.mul_le_mul_left (sortUnits w) (show t≤x+y+z+1 by omega)
  have d := Nat.mul_le_mul_left (work w) (show t+1≤x+y+z+1 by omega)
  have e := Nat.mul_le_mul_left (combineWork w) (show y≤x+y+z+1 by omega)
  have g := Nat.le_mul_of_pos_right (160*w) (by omega : 0<x+y+z+1)
  have h := Nat.le_mul_of_pos_right 1000 (by omega : 0<x+y+z+1)
  unfold rationalWork
  simp only [Nat.add_mul]
  omega

end Rational
end BitYReconstruct
#print axioms BitYReconstruct.rationalWork_small
