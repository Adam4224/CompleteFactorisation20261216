module

public import BitYReconstructResidue

@[expose] public section

/-! Width-sensitive positive arithmetic circuits charge every operand
by the width of their result, including shared subexpressions. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitYFeasible (Small)
open BitPublicModularClock (unitTicks)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

namespace Fee

def Digit (B : ℕ) (x ρ : T) (a i : ℕ) : Prop :=
  a.size≤B → Within x ρ (num a) i

variable {B a b i j : ℕ} {x y ρ : T}

theorem read (B : ℕ) (u : Within x ρ (num a) i) : Digit B x ρ a i := fun _=>u

theorem fixed (B a : ℕ) (ρ : T) : Digit B (natural a) ρ a 1 := fun _=>.literal

theorem Digit.suc' (u : Digit B x ρ a i) : Digit B (suc x) ρ (a+1) (i+feeBook B) := by
  intro fit
  have w := (Nat.size_le_size (Nat.le_succ _)).trans fit
  exact (suc_small (u w) w).mono (by unfold feeBook; nlinarith)

theorem Digit.add (u : Digit B x ρ a i) (v : Digit B y ρ b j) :
    Digit B (plus x y) ρ (a+b) (i+j+feeBook B) := by
  intro fit
  have l := (Nat.size_le_size (Nat.le_add_right _ _)).trans fit
  have r := (Nat.size_le_size (Nat.le_add_left _ _)).trans fit
  exact (plus_small (u l) (v r) l r).mono (by unfold feeBook; nlinarith)

theorem Digit.mul (u : Digit B x ρ a i) (v : Digit B y ρ b j) (ha : 0<a) (hb : 0<b) :
    Digit B (times x y) ρ (a*b) (i+j+feeBook B) := by
  intro fit
  have l := (Nat.size_le_size (Nat.le_mul_of_pos_right _ hb)).trans fit
  have r := (Nat.size_le_size (Nat.le_mul_of_pos_left _ ha)).trans fit
  exact (times_small (u l) (v r) l r).mono (by unfold feeBook; nlinarith)

def square (x : T) := times x x

theorem Digit.sq (u : Digit B x ρ a i) (h : 0<a) :
    Digit B (square x) ρ (a^2) (i+i+feeBook B) := by
  rw [pow_two]
  exact u.mul u h h

theorem Digit.four (u : Digit B x ρ a i) (h : 0<a) :
    Digit B (square (square x)) ρ (a^4)
      (i+i+feeBook B+(i+i+feeBook B)+feeBook B) := by
  rw [show a^4=(a^2)^2 by ring]
  exact (u.sq h).sq (pow_pos h _)

theorem unit (B : ℕ) (u : Within x ρ (num a) i) (v : Within y ρ (num b) j) :
    Digit B (unitDebit x y) ρ (unitTicks a b) (i+j+j+76*b.size+feeBook B) :=
  unit_debit u v

end Fee
end BitYReconstruct
