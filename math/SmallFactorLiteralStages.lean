module

public import SmallFactorStreamedTrials
public import Mathlib.Data.Nat.Size
public import NativeLiteralPrimeTest
public import NativePrimeInstructionClock

@[expose] public section

/-! Astra 6.2. The actual trial accepts the same curves when its list of
stage primes is constructed with the bounded Euler--Jacobi scan. The
primality scans together cost one stage-range length times a polynomial
in its bit width, including every composite candidate. -/
noncomputable section
namespace SmallFactorLiteralStages
open GuardedCantorRecognition GuardedCantorSpecialize GuardedCantorArithmetic
open GenusTwoCompositeDraw SmallFactorBranch SmallFactorStreamedTrials
open NativeLiteralPrimeTest NativePrimeInstructionClock
open scoped BigOperators

def passes (l : ℕ) : Bool := decide (3≤l) && (meteredTest constant l).1

theorem passes_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (l : ℕ) :
    passes l=decide (3≤l ∧ l.Prime) := by
  have eq : (meteredTest constant l).1=decide l.Prime := by
    rw [test_value]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,NativeLiteralPrimeTest.test] using NativeLiteralPrimeTest.correct rh grh l
  by_cases small : 3≤l <;> simp [passes,eq,small]

def stages (a z : ℕ) := ((List.range (z+1)).filter passes).map fun l=>l^(Nat.log l (16*a^2))

theorem stages_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a z : ℕ) :
    stages a z=primeStages a z := by simp only [stages,primeStages,funext (passes_eq rh grh)]

def charge (z : ℕ) := ∑ l ∈ Finset.range (z+1),bitClock constant l

theorem charge_bound (z : ℕ) : charge z≤(z+1)*(128*(constant+1)*(8+constant.size)^2*(z.size+1)^8) := by
  unfold charge
  calc
    _ ≤ ∑ _l ∈ Finset.range (z+1),128*(constant+1)*(8+constant.size)^2*(z.size+1)^8 := by
      apply Finset.sum_le_sum
      intro l member
      have le : l≤z:=Nat.le_of_lt_succ (Finset.mem_range.mp member)
      exact (bitClock_bound constant l).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size le) 1) 8))
    _ = _ := by simp

local instance rangeDec {a : ℕ} (b : Bits a) : Decidable (inRange b) :=
  inferInstanceAs (Decidable (∀i : Fin 8,(b i).val<a))
local instance properDec (a d : ℕ) : Decidable (proper a d) :=
  inferInstanceAs (Decidable (1<d ∧ d<a ∧ d∣a))

def trial (a z : ℕ) [NeZero a] [Fact (1<a)] (b : Bits a) : Option (Divisor a) :=
  if inRange b then
    match GuardedCantorEndpoint.trial GuardedCantorSetup.setup (stages a z) (fromBits b) with
    | .factor d=>if h : proper a d then some ⟨d,h⟩ else none
    | _=>none
  else none

theorem trial_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a z : ℕ) [NeZero a] [Fact (1<a)] :
    trial a z=checked a z := by
  funext b
  by_cases good : inRange b
  · simp only [trial,checked,stages_eq rh grh,if_pos good]
    cases GuardedCantorEndpoint.trial GuardedCantorSetup.setup (primeStages a z) (fromBits b) with
    | invalid=>rfl
    | ok v=>rfl
    | factor d=>by_cases h : proper a d <;> simp [h]
  · simp only [trial,checked,if_neg good]

def streamed (a y L : ℕ) [NeZero a] [Fact (1<a)] : Input (Option (Divisor a)) :=
  scan (tuple (digitInput a.size) 8) (trial a (cutoff y)) (SmallPart.trials (cutoffBits y) L) none

theorem streamed_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) [NeZero a] [Fact (1<a)] :
    streamed a y L=physical a y L := by simp only [streamed,physical,trial_eq rh grh]

end SmallFactorLiteralStages
set_option linter.hashCommand false in
#print axioms SmallFactorLiteralStages.streamed_eq
