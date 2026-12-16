module

public import BitXCompiler
public import BitXCursorProgram

@[expose] public section

/-! First closed source certificates, reused by the complete reader. -/
namespace BitXCertified
open BitXCode
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

run_meta do XCompile.certify [``BitPublicAttempt.guard, ``NativeLiteralPrimeTest.test, ``KalaiExactCoin.value]

theorem guard : ∃ c, ∀ ρ, Realizes (Arrow RN (fun _ => Arrow RN (fun _ => RB)))
    BitPublicAttempt.guard c ρ := by x_proof

theorem primeTest : ∃ c, ∀ ρ, Realizes (Arrow RN (fun _ => RB))
    NativeLiteralPrimeTest.test c ρ := by x_proof

theorem coin : ∃ c, ∀ ρ, Realizes (Arrow RN (fun n => Arrow (RWord n) (fun _ => RN)))
    (@KalaiExactCoin.value) c ρ := by x_proof

end BitXCertified
#print axioms BitXCertified.guard
#print axioms BitXCertified.primeTest
#print axioms BitXCertified.coin
