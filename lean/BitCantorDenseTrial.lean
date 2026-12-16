module

public import BitCantorDenseScalar
public import SmallFactorLiteralStages
public import BitScreenArithmeticGenusPrefix

@[expose] public section

/-! Concrete replacement for the supplied genus trial in the actual literal
gate. It retains invalid packets, failed guards, the first proper divisor,
and the exhausted scalar path on the same input. -/
namespace BitCantorDenseTrial

open GuardedCantorArithmetic GenusTwoCompositeDraw
open BitCantorDenseSetup (mapResult)
open BitCantorDenseEuclid (map_bind)
open BitCantorDenseStep (Pair pairImage)

set_option maxHeartbeats 1800000

variable {n : ℕ} [NeZero n] [Fact (1<n)]

def run (z : ℕ) (x : Tape n) : Result (Pair n) :=
  (BitCantorDenseSetup.setup x).bind fun a =>
    BitCantorDenseScalar.stages a.f (SmallFactorLiteralStages.stages n z) ⟨a.u,a.v⟩

theorem run_eq (z : ℕ) (x : Tape n) :
    mapResult pairImage (run z x) =
      GuardedCantorEndpoint.trial GuardedCantorSetup.setup (SmallFactorLiteralStages.stages n z) x := by
  rw [run, GuardedCantorEndpoint.trial]
  let stages := SmallFactorLiteralStages.stages n z
  calc
    _ = (mapResult BitCantorDenseSetup.image (BitCantorDenseSetup.setup x)).bind
          (fun a => GuardedCantorScalar.stages a.1 stages a.2) := by
      apply map_bind BitCantorDenseSetup.image pairImage rfl
      intro a
      exact BitCantorDenseScalar.stages_eq a.f stages ⟨a.u,a.v⟩
    _ = _ := by
      rw [BitCantorDenseSetup.setup_eq]
      cases GuardedCantorSetup.setup x <;> rfl

local instance rangeDec (b : Bits n) : Decidable (inRange b) :=
  inferInstanceAs (Decidable (∀ i : Fin 8,(b i).val<n))

local instance properDec (d : ℕ) : Decidable (proper n d) :=
  inferInstanceAs (Decidable (1<d ∧ d<n ∧ d∣n))

def reported {A : Type*} (n : ℕ) : Result A → Option (SmallFactorBranch.Divisor n)
  | .factor d => if h : proper n d then some ⟨d,h⟩ else none
  | _ => none

theorem reported_map {A B : Type*} (f : A → B) (n : ℕ) (r : Result A) :
    reported n (mapResult f r) = reported n r := by
  cases r <;> rfl

def trial (z : ℕ) (b : Bits n) : Option (SmallFactorBranch.Divisor n) :=
  if inRange b then reported n (run z (fromBits b)) else none

theorem trial_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (z : ℕ) (b : Bits n) :
    trial z b = SmallFactorBranch.checked n z b := by
  rw [← SmallFactorLiteralStages.trial_eq rh grh]
  by_cases fit : inRange b
  · simp only [trial,SmallFactorLiteralStages.trial, if_pos fit]
    rw [← reported_map pairImage n (run z (fromBits b)), run_eq]
    cases GuardedCantorEndpoint.trial GuardedCantorSetup.setup (SmallFactorLiteralStages.stages n z) (fromBits b) with
    | ok a => rfl
    | invalid => rfl
    | factor d => by_cases h : proper n d <;> simp only [reported, dif_pos, dif_neg, h, not_false_eq_true]
  · simp only [trial,SmallFactorLiteralStages.trial, if_neg fit]

def execute : BitScreenArithmeticGenusPrefix.Trial := fun a z pos big bits =>
  letI : NeZero a := ⟨pos.ne'⟩
  letI : Fact (1<a) := ⟨big⟩
  trial z bits

theorem exact_trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    BitScreenArithmeticGenusPrefix.ExactTrial execute := by
  intro a z pos big bits
  exact @trial_eq a ⟨pos.ne'⟩ ⟨big⟩ rh grh z bits

end BitCantorDenseTrial

set_option linter.hashCommand false in
#print axioms BitCantorDenseTrial.exact_trial
