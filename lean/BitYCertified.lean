module

public import BitYGuardAdapter
public import BitYCompiler
public import BitYReadWord
public import BitYBird
public import BitYPrePasses
public import BitYArithmeticPrime
public import BitXCursorProgram

@[expose] public section

/-! Compile the literal tests, integer coin and exact-width draw. -/
set_option maxHeartbeats 35000000
set_option maxRecDepth 12000

open BitXCode

def YPrograms.code.KalaiExactCoin.value : T := BitYCoin.decode
def YPrograms.code.KalaiExactCoin.readWord : T := BitYCoin.readCode

theorem YPrograms.correct.KalaiExactCoin.value (ρ : T) :
    Realizes (Arrow RN (fun k => Arrow (RWord k) (fun _ => RN)))
      KalaiExactCoin.value YPrograms.code.KalaiExactCoin.value ρ :=
  BitYCoin.value_rule ρ

theorem YPrograms.correct.KalaiExactCoin.readWord (ρ : T) :
    Realizes (Arrow RN (fun k => Arrow (RL RB) (fun _ => RO (RP (RWord k) (RL RB)))))
      KalaiExactCoin.readWord YPrograms.code.KalaiExactCoin.readWord ρ :=
  BitYCoin.read_rule ρ

def YPrograms.code.NativeLiteralPrimeTest.test : T := BitYArithmetic.primeCode

theorem YPrograms.correct.NativeLiteralPrimeTest.test (ρ : T) :
    Realizes (Arrow RN (fun _ => RB)) NativeLiteralPrimeTest.test
      YPrograms.code.NativeLiteralPrimeTest.test ρ :=
  BitYArithmetic.literal_prime ρ

def YPrograms.code.SmallFactorLiteralStages.passes : T := BitYPre.passesCode

theorem YPrograms.correct.SmallFactorLiteralStages.passes (ρ : T) :
    Realizes (Arrow RN (fun _ => RB)) SmallFactorLiteralStages.passes
      YPrograms.code.SmallFactorLiteralStages.passes ρ :=
  BitYPre.passes_rule ρ

/-- The determinant computation stores one table per Bird iteration. -/
theorem YPrograms.correct.BitIntegerProbeCursor.determinant (ρ : T) :
    Realizes (Arrow RN (fun d => Arrow
      (Arrow (RF d) (fun _ => Arrow (RF d) (fun _ => RI))) (fun _ => RI)))
      BitIntegerProbeCursor.determinant BitYBird.code ρ :=
  BitYBird.determinant ρ

#print axioms YPrograms.correct.SmallFactorLiteralStages.passes

#print axioms YPrograms.correct.BitIntegerProbeCursor.determinant

#print axioms YPrograms.correct.KalaiExactCoin.readWord
#print axioms YPrograms.correct.KalaiExactCoin.value
#print axioms YPrograms.correct.BitPublicAttempt.guard
#print axioms YPrograms.correct.NativeLiteralPrimeTest.test
