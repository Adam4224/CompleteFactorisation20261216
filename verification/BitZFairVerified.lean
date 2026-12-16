module

public import BitZFactoringVerified
public import BitZFair

@[expose] public section

/-! Interpret the same program on the product probability space of
independent fair bits. The prefix length is a bound used in the proof.
The program requests bits only as it needs them. -/
noncomputable section
namespace BitZFairVerified
open BitGenusDirichletGRHImport BitZRecursive BitZFactoringVerified
open BitZFair MeasureTheory Filter Real
open BitXHeap (Word)
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def cost (N : ℕ) (w : Bits) : ℝ :=
  (run machine N (readPrefix (need N) w)).charge

theorem expectation (N : ℕ) :
    Integrable (cost N) law ∧ (∫ w, cost N w ∂law) = expected machine N :=
  mean (need N) (fun w => ((run machine N w).charge : ℝ))

def correct (N : ℕ) (w : Bits) : Prop :=
  ∃ ps : List ℕ, BitZOutput.decode (BitZOutput.write ps) = some ps ∧
    ps.prod = N ∧ (∀ q ∈ ps, q.Prime) ∧
    ∀ suffix : Word,
      (run machine N (readPrefix (need N) w ++ suffix)).written = some (BitZOutput.write ps) ∧
      (run machine N (readPrefix (need N) w ++ suffix)).charge =
        (run machine N (readPrefix (need N) w)).charge

variable (rh : RiemannHypothesis) (nonvanishing : DirichletLNonvanishingRightOfHalf)
  (zeros : DirichletLZerosOnLine)
include rh nonvanishing zeros

theorem all_streams (N : ℕ) (large : 1<N) (w : Bits) : correct N w :=
  BitZFactoringVerified.stream rh nonvanishing zeros N large w

theorem complete :
    Certified machine degree ∧
    (∀ N : ℕ, 1<N → ∀ᵐ w ∂law, correct N w) ∧
    (∀ N : ℕ, Integrable (cost N) law) ∧
    limsup (fun N : ℕ => log (∫ w, cost N w ∂law) /
      ((log (N:ℝ))^(1/3:ℝ) * (log (log (N:ℝ)))^(2/3:ℝ))) atTop ≤ (64/9:ℝ)^(1/3:ℝ) := by
  refine ⟨linked.2, fun N h => ae_of_all _ (all_streams rh nonvanishing zeros N h),
    fun N => (expectation N).1, ?_⟩
  simp_rw [fun N => (expectation N).2]
  exact BitZFactoringVerified.time rh nonvanishing zeros

end BitZFairVerified
#print axioms BitZFairVerified.expectation
#print axioms BitZFairVerified.all_streams
#print axioms BitZFairVerified.complete
