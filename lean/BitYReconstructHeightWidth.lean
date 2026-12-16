module

public import BitYReconstructMass

@[expose] public section

/-! Every exponentiation in the height budget has bounded output
width, including when the polynomial's magnitude sum is zero. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord bound)
open BitPublicOrderClock (multiplyRun)
open BitPublicLiftClock (targetRun)
open BitArchiveProductCost (mass)
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
variable {M L P ρ : T} {low p : Word} {A B i j k : ℕ}

namespace Height
open BitYArithmetic (powCost powStepCost)
def value (d a b : ℕ) := d*(b*(a+1)^d+1)*(a+1+1)^d+1

theorem exact_height (low p : Word) :
    (bound low p+1).natAbs=value low.length (mass low) (mass p) := by
  have he : bound low p+1 = (value low.length (mass low) (mass p) : ℤ) := by
    simp only [bound,mass_nat,value,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow]
    ring
  rw [he,Int.natAbs_natCast]

structure Room (d a b H : ℕ) : Prop where
  len : d.size≤H
  low : a.size≤H
  seed : b.size≤H
  pow₁ : ((a+1)^d).size≤H
  pow₂ : ((a+1+1)^d).size≤H
  mul : (b*(a+1)^d).size≤H
  inc : (b*(a+1)^d+1).size≤H
  times : (d*(b*(a+1)^d+1)).size≤H
  out : (d*(b*(a+1)^d+1)*(a+1+1)^d).size≤H
  base : (a+1).size≤H

theorem room {d : ℕ} (pos : 0<d) (a b : ℕ) : Room d a b (value d a b).size := by
  let r := a+1
  let x := b*r^d+1
  have rp : 0<r := Nat.succ_pos _
  have xp : 0<x := Nat.succ_pos _
  have top : d*x*(r+1)^d ≤ value d a b := Nat.le_succ _
  have mid := (Nat.le_mul_of_pos_right (d*x) (pow_pos (Nat.succ_pos r) d)).trans top
  have zx := (Nat.le_mul_of_pos_left x pos).trans mid
  have z₁ := (Nat.le_succ (b*r^d)).trans zx
  have z₂ := (Nat.le_mul_of_pos_left ((r+1)^d) (Nat.mul_pos pos xp)).trans top
  have z₃ := (Nat.pow_le_pow_left (Nat.le_succ r) d).trans z₂
  have z₄ : r ≤ value d a b := by
    simpa only [pow_one] using (Nat.pow_le_pow_right rp (show 1 ≤ d from pos)).trans z₃
  exact ⟨Nat.size_le_size ((Nat.le_mul_of_pos_right d xp).trans mid),
    Nat.size_le_size ((Nat.le_succ a).trans z₄),
    Nat.size_le_size ((Nat.le_mul_of_pos_right b (pow_pos rp d)).trans z₁),
    Nat.size_le_size z₃,Nat.size_le_size z₂,Nat.size_le_size z₁,Nat.size_le_size zx,
    Nat.size_le_size mid,Nat.size_le_size top,Nat.size_le_size z₄⟩

def unit (D H : ℕ) := (D+1)*(H+1)^2
theorem pow_le {d a D H : ℕ} (hd : d≤D) (fit : (a^d).size≤H) :
    powCost a d ≤ 400*unit D H+18 := by
  have b : max 1 (a^d).size ≤ H+1 := by omega
  have m : powStepCost (max 1 (a^d).size) ≤ 400*(H+1)^2 := by
    have le : powStepCost (max 1 (a^d).size) ≤ powStepCost (H+1) := by
      unfold powStepCost
      gcongr
    exact le.trans (by unfold powStepCost; nlinarith)
  have h : d.size ≤ D+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  unfold powCost
  apply Nat.add_le_add_right
  exact (Nat.mul_le_mul h m).trans_eq (by unfold unit; ring)

end Height
end BitYReconstruct
#print axioms BitYReconstruct.Height.room
