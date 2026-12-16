module

public import BitYMachine
public import BitArithmeticVerifiedSources

@[expose] public section

/-! Bind the actual batched machine to the checked analytic inputs.
This file separates the residual time inequality from the unconditional
correctness of the initialized factoring reader. -/
namespace BitZMachineVerified
open BitGenusDirichletGRHImport
open FairStoppedSuffix FairStoppedSuffix.Reader FairRestartDeadline
open PrintedDovetailRound PrintedDovetailExecution BitFactoringProgram
open RecursiveDovetailPrice UniformRecursiveProgram Filter Real IntegerInputScales
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)
open BitYMachine (code attempt)
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

variable (rh : RiemannHypothesis) (nonvanishing : DirichletLNonvanishingRightOfHalf)
  (zeros : DirichletLZerosOnLine)
local notation "grh" => ofDirichletLFunction nonvanishing zeros

include rh nonvanishing zeros

theorem valid (s N : ℕ) (pos : 1 < N) :
    Every (Valid N) (program attempt s N) :=
  BitFactoringProgram.correct attempt rh grh s N pos

theorem price {k : ℕ} (late : 15 ≤ k) (work : BitYRate.Rate code k rh grh) :
    BitScheduleLimsup.CompositePrice attempt k (pivot k + 3 * epsilon k) :=
  BitYMachine.price rh grh late BitArithmeticVerifiedSources.region work

/-- The time in this conclusion is the reader's recorded time. The
effective physical scheduler still has to refine this semantics. -/
theorem reader (s : ℕ) (work : ∃ᶠ k : ℕ in atTop, BitYRate.Rate code k rh grh) :
    (∀ N : ℕ, 1 < N → Every (Valid N) (program attempt s N)) ∧
    limsup (fun N : ℕ => log ((program attempt s N).mean time)/H N) atTop ≤
      (64/9:ℝ)^(1/3:ℝ) := by
  apply BitFactoringTheorem.cofinal _ rh grh s
  exact (work.and_eventually (eventually_ge_atTop 15)).mono fun _ h =>
    price rh nonvanishing zeros h.2 h.1

end BitZMachineVerified

#print axioms BitZMachineVerified.valid
#print axioms BitZMachineVerified.price
#print axioms BitZMachineVerified.reader
