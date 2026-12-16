module

public import BitXCertifiedTick

@[expose] public section

/-! Isolate the final projection so that checking it never needs to
normalize the loop on a symbolic allowance. -/
namespace BitXCertified
open BitCantorBudgetedTrial

def readTrial (n : ℕ) (q : BitEpochCostCutoff.Bill (Reply n)) : Reply n :=
  q.result.getD none

def trial : BitScreenArithmeticGenusPrefix.Trial := fun n z pos big bits =>
  letI : NeZero n := ⟨pos.ne'⟩
  letI : Fact (1<n) := ⟨big⟩
  readTrial n (tick z (allowance n z) bits)

theorem trial_eq : BitCantorBudgetedTrial.execute = trial := by
  funext n z pos big bits
  rfl

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
run_meta do XCompile.certify [``readTrial, ``trial]

end BitXCertified

open BitXCode

theorem XPrograms.correct.BitCantorBudgetedTrial.execute (ρ : T) :
    Realizes (Arrow RN (fun n => Arrow RN (fun _ =>
      Arrow (BitXCode.Erased (0<n)) (fun _ => Arrow (BitXCode.Erased (1<n)) (fun _ =>
      Arrow (Arrow (RF 8) (fun _ => RF (2^n.size)))
        (fun _ => RO (RS RN (GuardedCantorArithmetic.proper n))))))))
      BitCantorBudgetedTrial.execute XPrograms.code.BitXCertified.trial ρ := by
  rw [BitXCertified.trial_eq]
  exact XPrograms.correct.BitXCertified.trial ρ

#print axioms XPrograms.correct.BitCantorBudgetedTrial.execute
