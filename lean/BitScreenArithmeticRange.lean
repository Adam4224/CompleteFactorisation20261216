module

public import BitScreenArithmeticScalar
public import NativeLiteralPrimeTest

@[expose] public section

/-! Astra 6.2. The reached literal candidate scan and its cold path charge. -/
namespace BitScreenArithmetic
open GuardedCantorArithmetic GuardedEllipticArithmetic
set_option maxHeartbeats 420000
set_option maxRecDepth 3200

open NativeLiteralPrimeTest (constant)
open NativePrimeInstructionClock (meteredTest test_value)

def scanMeter {n : ℕ} (A : ZMod n) (y : ℕ) : ℕ→ℕ→RawPoint (ZMod n)→Result (RawPoint (ZMod n))×ℕ
  | 0,_,P => (.ok P,0)
  | count+1,r,P =>
    let check := meteredTest constant r
    if check.1 then
      let e := logMeter r (GuardedEllipticStages.upper y)
      let next := bindMeter (runPrimeMeter A r e.1 P) (scanMeter A y count (r+1))
      (next.1,check.2+e.2+next.2+1)
    else
      let next := scanMeter A y count (r+1) P
      (next.1,check.2+next.2+1)

theorem scan_value {n : ℕ} (pos : 0<n) (A : ZMod n) (y count r : ℕ) (P : RawPoint (ZMod n)) :
    (scanMeter A y count r P).1=GuardedEllipticStreaming.scan A NativeLiteralPrimeTest.test y count r P := by
  induction count generalizing r P with
  | zero => rfl
  | succ count ih =>
    have test_eq := test_value constant r
    change (meteredTest constant r).1=NativeLiteralPrimeTest.test r at test_eq
    rw [scanMeter,GuardedEllipticStreaming.scan]
    simp only [test_eq,log_exact,bind_value,prime_value pos,ih]
    split
    · cases GuardedEllipticStreaming.runPrime A r (Nat.log r (GuardedEllipticStages.upper y)) P <;> rfl
    · rfl

def candidatePrice (n y r : ℕ) : ℕ :=
  (meteredTest constant r).2+1+
    if r.Prime then 4*(GuardedEllipticStages.upper y).size*(12*n.size+87)+2 else 0

/-- The cold range pays all integer candidates, including composites.
The repeated scalar price at a prime is tied to the same natural logarithm
used by the executable loop. -/
theorem scan_count {n : ℕ} (pos : 0<n) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (A : ZMod n) (y count r : ℕ) (P : RawPoint (ZMod n)) :
    (scanMeter A y count r P).2≤((List.range' r count).map (candidatePrice n y)).sum := by
  induction count generalizing r P with
  | zero => exact le_rfl
  | succ count ih =>
    rw [scanMeter,show List.range' r (count+1)=r::List.range' (r+1) count from rfl]
    dsimp only
    by_cases prime : r.Prime
    · have yes : (meteredTest constant r).1=true := (test_value constant r).trans
        ((NativeLiteralPrimeTest.correct rh grh r).mpr prime)
      simp only [if_pos yes,List.map_cons,List.sum_cons,candidatePrice,if_pos prime]
      let e := logMeter r (GuardedEllipticStages.upper y)
      have work := prime_log_count pos prime A y P
      have remainder := bind_count (runPrimeMeter A r e.1 P) (scanMeter A y count (r+1)) _ (ih (r+1))
      dsimp only [e] at remainder
      omega
    · have no : (meteredTest constant r).1=false := Bool.eq_false_iff.mpr (fun yes=>prime
        ((NativeLiteralPrimeTest.correct rh grh r).mp ((test_value constant r).symm.trans yes)))
      simp only [no,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons,candidatePrice,if_neg prime]
      have rest := ih (r+1) P
      omega

end BitScreenArithmetic
