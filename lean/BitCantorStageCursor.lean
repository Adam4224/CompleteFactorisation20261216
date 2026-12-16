module

public import BitCantorDenseScalar
public import SmallFactorLiteralStages

@[expose] public section

/-! The reached stage scan keeps a candidate index and a remaining length.
The first scalar failure stops both the scan and the generation of stages. -/
namespace BitCantorStageCursor

open GuardedCantorArithmetic
open BitCantorDenseStep (Pair)

set_option maxHeartbeats 1100000

variable {n : ℕ} [NeZero n] [Fact (1<n)]

abbrev Coeffs (n : ℕ) := BitCantorDenseCoefficients.Dense (ZMod n)

def scalar (n l : ℕ) : ℕ := l^(Nat.log l (16*n^2))

def advance (f : Coeffs n) (l : ℕ) (a : Pair n) : Result (Pair n) :=
  if SmallFactorLiteralStages.passes l then BitCantorDenseScalar.power f a (scalar n l) else .ok a

def scan (f : Coeffs n) : ℕ → ℕ → Pair n → Result (Pair n)
  | 0, _, a => .ok a
  | left+1, l, a => (advance f l a).bind (scan f left (l+1))

theorem scan_eq (f : Coeffs n) (left l : ℕ) (a : Pair n) :
    scan f left l a = BitCantorDenseScalar.stages f
      (((List.range' l left).filter SmallFactorLiteralStages.passes).map (scalar n)) a := by
  induction left generalizing l a with
  | zero => rfl
  | succ left ih =>
    have range : List.range' l (left+1) = l :: List.range' (l+1) left := rfl
    rw [scan,range,List.filter_cons]
    cases passes : SmallFactorLiteralStages.passes l with
    | false => simp only [advance,passes,Bool.false_eq_true,if_false,Result.bind,ih,Nat.add_one]
    | true =>
      simp only [advance,passes,if_true,List.map_cons,BitCantorDenseScalar.stages]
      exact congrArg (Result.bind (BitCantorDenseScalar.power f a (scalar n l))) (funext (ih (l+1)))

theorem scan_from_zero (f : Coeffs n) (z : ℕ) (a : Pair n) :
    scan f (z+1) 0 a = BitCantorDenseScalar.stages f (SmallFactorLiteralStages.stages n z) a := by
  rw [scan_eq,SmallFactorLiteralStages.stages,List.range_eq_range']
  rfl

end BitCantorStageCursor

set_option linter.hashCommand false in
#print axioms BitCantorStageCursor.scan_from_zero
