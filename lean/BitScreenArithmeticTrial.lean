module

public import BitScreenArithmeticRange
public import BitScreenArithmeticHasse

@[expose] public section

/-! Astra 6.2. The exact fast trial and bounded preparation of its Hasse cap. -/
namespace BitScreenArithmetic
open GuardedCantorArithmetic GuardedEllipticArithmetic
set_option maxHeartbeats 420000
set_option maxRecDepth 3200

open NativeLiteralPrimeTest (constant)

open GuardedEllipticTrial (Draw)

theorem discriminant_value {n : ℕ} (t : Draw (ZMod n)) :
    t.curve.Δ=(-16:ZMod n)*(4*t.A^3+27*t.B^2) := by
  simp only [GuardedEllipticTrial.Draw.curve,model,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

def trialMeter {n : ℕ} (y w : ℕ) (t : Draw (ZMod n)) : Result (RawPoint (ZMod n))×ℕ :=
  let start := guardMeter ((-16:ZMod n)*(4*t.A^3+27*t.B^2))
  match start.1 with
  | .zero => (.invalid,64+start.2)
  | .factor d => (.factor d,64+start.2)
  | .unit => let z := scanMeter t.A y (w+1) 0 t.raw; (z.1,64+start.2+z.2)

theorem trial_value {n : ℕ} (pos : 0<n) (y w : ℕ) (t : Draw (ZMod n)) :
    (trialMeter y w t).1=GuardedEllipticStreaming.trialStream NativeLiteralPrimeTest.test y w t := by
  simp only [trialMeter,GuardedEllipticStreaming.trialStream,←discriminant_value,guard_value]
  cases GenusTwoCompositeDraw.test t.curve.Δ with
  | zero => rfl
  | factor d => rfl
  | unit => exact scan_value pos t.A y (w+1) 0 t.raw

def candidateCap (n y w : ℕ) : ℕ :=
  128*(constant+1)*(w.size+1)^6+4*(GuardedEllipticStages.upper y).size*(12*n.size+87)+3

theorem candidate_bound {n y w r : ℕ} (fits : r≤w) : candidatePrice n y r≤candidateCap n y w := by
  have small := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size fits) 1) 6
  have clock := (NativePrimeInstructionClock.test_bound constant r).trans (Nat.mul_le_mul_left _ small)
  unfold candidatePrice candidateCap
  split <;> omega

private theorem range_sum (n y w : ℕ) (l : List ℕ) (fits : ∀ r∈l,r≤w) :
    (l.map (candidatePrice n y)).sum≤l.length*candidateCap n y w := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,le_rfl]
  | cons r l ih =>
    have head := candidate_bound (n:=n) (y:=y) (fits r (List.mem_cons_self ..))
    have tail := ih (fun s hs=>fits s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm _ _)

theorem trial_count {n : ℕ} (pos : 0<n) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (y w : ℕ) (t : Draw (ZMod n)) : (trialMeter y w t).2≤(w+1)*candidateCap n y w+2*n.size+67 := by
  have work := scan_count pos rh grh t.A y (w+1) 0 t.raw
  have full : (scanMeter t.A y (w+1) 0 t.raw).2≤(w+1)*candidateCap n y w := by
    rw [←List.range_eq_range'] at work
    exact work.trans (by
      simpa only [List.length_range] using range_sum n y w (List.range (w+1))
        (fun r mem=>Nat.le_of_lt_succ (List.mem_range.mp mem)))
  unfold trialMeter
  have test := guard_count pos ((-16:ZMod n)*(4*t.A^3+27*t.B^2))
  dsimp only
  split <;> omega

end BitScreenArithmetic
