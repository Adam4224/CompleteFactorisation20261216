module

public import BitYSourceStart
public import BitPrivateChildAllowance

@[expose] public section

/-! The stack estimate keeps local prices outside the depth multiplier.
The full quota for each reached level is bounded by the printed maximum. -/
namespace BitYSource.Allowance
open BitXCode BitYCost
open BitYBackend (Rate Cost)
open BitPrivateRecursiveInput (Schedule)
open BitPrivateNumberSchedule (schedule frame level top)
open BitPrivateChildAllowance (maxFrames bound frameDebit localDebit)
open LateInternalChargedWork (poly)
open LateInternalOverhead (multiplier)
open BitYSource.Rank.Region (overhead scale innerCount outerCount)
open BitYSource.Climb (amount step move toll)
open BitYSource.Start (setup)
open Filter IntegerInputScales
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
noncomputable section

variable {N k h j M W D : ℕ}

def layer (k N : ℕ) := maxFrames k N 1 0 (N.size.size+5)+1
def ratio (N : ℕ) := 1024*(N.size+1)^2
def overhead₀ (N M : ℕ) := toll N M + M + 15*N.size + 300 + move N M + overhead N M
def unitPrice (D N M W : ℕ) := overhead₀ N M + scale D N M W true

theorem max_mono (k N : ℕ) : Monotone (maxFrames k N 1 0) := by
  apply monotone_nat_of_le_succ
  intro j
  simp only [maxFrames]
  exact le_max_left _ _

theorem inner_bound (k : ℕ) (reach : j+1≤N.size.size+5) :
    innerCount ((schedule k N).atLevel (j+1)).frame ≤ layer k N := by
  let b := frame k N (level k N (j+1))
  have m : frameDebit N 1 0 b ≤ maxFrames k N 1 0 (j+1) := by
    rw [maxFrames]
    exact le_max_right _ _
  have u := m.trans (max_mono k N reach)
  change innerCount b≤_
  unfold layer
  simp only [frameDebit,poly,localDebit,pow_zero,mul_one,one_mul] at u
  unfold innerCount Rank.localCount reportScale
  omega

theorem room_ratio (k N j : ℕ) :
    ((schedule k N).atLevel j).frame.candidates*(N.size+1)+2≤ratio N := by
  have rep : FifthPrintedRawQuota.repeats N≤7*(N.size+1) :=
    (AuxiliaryPrintedWork.repeatsUpper N).trans (by omega)
  change 128*FifthPrintedRawQuota.repeats N*(N.size+1)+2≤_
  have u := Nat.mul_le_mul_right (N.size+1) (Nat.mul_le_mul_left 128 rep)
  unfold ratio
  nlinarith

theorem combine {x y a b c u e : ℕ} (one : 0<c) (hit : a≤c) (bound : u≤(x+y)*c*ratio N^h)
    (br : b+2≤ratio N) (prev : e≤u) :
    x + y*a + e + b*u ≤ (x+y)*c*ratio N^(h+1) := by
  let T := (x+y)*c*ratio N^h
  have each : x+y*a ≤ T := by
    have h₀ := Nat.le_mul_of_pos_right x one
    have h₁ := Nat.mul_le_mul_left y hit
    have h₂ : (x+y)*c ≤ T :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0<ratio N by omega))
    rw [Nat.add_mul] at h₂
    omega
  calc
    _ ≤ T + T + b*T := Nat.add_le_add (Nat.add_le_add each (prev.trans bound))
      (Nat.mul_le_mul_left _ bound)
    _ = T*(b+2) := by ring
    _ ≤ T*ratio N := Nat.mul_le_mul_left _ br
    _ = _ := by rw [pow_succ,←Nat.mul_assoc]

theorem stack (k D N M W : ℕ) (reach : h+j≤N.size.size+5) :
    toll N M + amount D N M W (schedule k N) h j ≤
      unitPrice D N M W * layer k N * ratio N^h := by
  induction h generalizing j with
  | zero =>
    rw [amount,pow_zero,Nat.mul_one]
    have b : 0<layer k N := Nat.succ_pos _
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ b)
    unfold unitPrice overhead₀
    omega
  | succ h ih =>
    let prev := amount D N M W (schedule k N) h (j+1)
    let b := ((schedule k N).atLevel (j+1)).frame
    have best := combine (x:=overhead₀ N M) (y:=scale D N M W true)
      (show 0<layer k N from Nat.succ_pos _) (inner_bound k (by omega : j+1≤N.size.size+5))
      (ih (j:=j+1) (by omega)) (room_ratio k N (j+1)) (Nat.le_add_left prev (toll N M))
    rw [amount]
    unfold step
    rw [←Nat.mul_assoc b.candidates]
    unfold overhead₀ prev at best
    unfold unitPrice overhead₀ b
    omega

theorem stack_top (k D N M W : ℕ) (j : Fin 5) :
    toll N M + amount D N M W (schedule k N) N.size.size (MainRoutedSchedule.route j) ≤
      unitPrice D N M W * bound k N 1 0 := by
  have room := Choose.route_le j
  have h := stack (j:=MainRoutedSchedule.route j) (h:=N.size.size) k D N M W (by omega)
  rw [Nat.mul_assoc] at h
  simpa only [layer,ratio,bound,poly,pow_zero,mul_one,multiplier] using h

end
end BitYSource.Allowance
set_option linter.hashCommand false in
#print axioms BitYSource.Allowance.stack_top
