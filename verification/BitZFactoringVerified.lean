module

public import BitYClosed
public import BitZDenominator
public import BitYLastRemaining
public import BitZMachineVerified
public import BitZLimit
public import BitZPrefixRec

@[expose] public section

/-! Bind the physical recursion to the actual joined code, the
verified arithmetic imports, and the three analytic hypotheses.
The intermediate lemmas expose the cost reductions. The final
results time, stream and complete discharge all implementation costs. -/
noncomputable section
namespace BitZFactoringVerified
open BitGenusDirichletGRHImport BitZRecursive
open BitXHeap (Word)
open BitYPhase (ContinuingCost rough)
open Filter Real IntegerInputScales
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def machine := Classical.choose (exists_program BitYMachine.code)
def degree := Classical.choose (Classical.choose_spec (exists_program BitYMachine.code))

theorem linked : machine.batch = BitYMachine.code ∧ Certified machine degree :=
  Classical.choose_spec (Classical.choose_spec (exists_program BitYMachine.code))

theorem padding {N : ℕ} (large : 1 < N) (L : ℕ) (bits : need N ≤ L) :
    average machine N L = expected machine N :=
  BitZRecursive.stable linked.2 large L bits

variable (rh : RiemannHypothesis) (nonvanishing : DirichletLNonvanishingRightOfHalf)
  (zeros : DirichletLZerosOnLine)
local notation "grh" => ofDirichletLFunction nonvanishing zeros

include rh nonvanishing zeros

theorem returned (N : ℕ) (large : 1 < N) (w : Word) (enough : need N ≤ w.length) :
    ∃ ps : List ℕ, (run machine N w).written = some (BitZOutput.write ps) ∧
      BitZOutput.decode (BitZOutput.write ps) = some ps ∧
      ps.prod = N ∧ ∀ q ∈ ps, q.Prime :=
  factors rh grh linked.2 N large w enough

theorem prices (work : ∃ᶠ k : ℕ in atTop, BitYRate.Rate BitYMachine.code k rh grh) :
    Prices machine := by
  unfold Prices
  rw [linked.1]
  exact (work.and_eventually (eventually_ge_atTop 15)).mono fun _ h =>
    BitZUnit.transfer (BitZMachineVerified.price rh nonvanishing zeros h.2 h.1)

theorem charge (work : ∃ᶠ k : ℕ in atTop, BitYRate.Rate BitYMachine.code k rh grh) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  BitZRecursive.limit linked.2 (prices rh nonvanishing zeros work)

theorem phases (work : ∃ᶠ k : ℕ in atTop,
    ContinuingCost rough k rh grh) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  charge rh nonvanishing zeros ((work.and_eventually (eventually_ge_atTop 15)).mono
    fun _ h => BitYMachine.rate rh grh h.2 h.1)

theorem reduced (work : ∃ᶠ k : ℕ in atTop, BitYReduced.Remaining k rh grh) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  charge rh nonvanishing zeros (BitYReduced.sufficient work)

theorem continuation (work : ∃ᶠ k : ℕ in atTop, BitYExecute.Remaining k rh grh) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  charge rh nonvanishing zeros (BitYExecute.sufficient work)

theorem drivers (work : ∃ᶠ k : ℕ in atTop, BitYLast.Drivers k) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  charge rh nonvanishing zeros (BitYLast.sufficient rh grh work)

/-- The remaining sufficient conditions concern the private loop,
the reached auxiliary report and the reconstruction after selection. -/
theorem local_costs (work : ∃ᶠ k : ℕ in atTop, BitYLast.Work k) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  charge rh nonvanishing zeros (BitYLast.from_work rh grh work)

/-- Independent eventual bounds suffice. The source link supplies
the public debit and the residue for the scalar continuation. -/
theorem estimates
    (capture : ∀ᶠ k : ℕ in atTop, BitYLast.Prices k BitYLast.Private.Price)
    (reports : ∀ᶠ k : ℕ in atTop, BitYLast.Auxiliary k)
    (backend : ∀ᶠ k : ℕ in atTop, BitYLast.FinalCosts k) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  local_costs rh nonvanishing zeros (BitYLast.schedules capture reports backend)

/-- The public report estimate is discharged on the mounted child selector. -/
theorem private_and_final
    (capture : ∀ᶠ k : ℕ in atTop, BitYLast.Prices k BitYLast.Private.Price)
    (backend : ∀ᶠ k : ℕ in atTop, BitYLast.FinalCosts k) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  estimates rh nonvanishing zeros capture
    ((eventually_ge_atTop 15).mono fun _ h => BitYLast.auxiliary h) backend

theorem rectangles_slots_final
    (boxes : ∀ᶠ k : ℕ in atTop, BitYLast.Prices k BitYLast.Private.Rectangles)
    (slots : ∀ᶠ k : ℕ in atTop, BitYLast.Prices k BitYLast.Private.Loop)
    (backend : ∀ᶠ k : ℕ in atTop, BitYLast.FinalCosts k) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  local_costs rh nonvanishing zeros (BitYLast.remaining boxes slots backend)

/-- Sufficient visit bounds on the remaining reached code. The public trial,
four random draws, thinning, exact coin, root selection, coefficient setup, guard and slot control are paid. -/
theorem reached_costs
    (arithmetic : ∀ᶠ k : ℕ in atTop, BitYLast.Private.TableCosts k)
    (steps : ∀ᶠ k : ℕ in atTop, BitYLast.Private.ScreenCosts k)
    (backend : ∀ᶠ k : ℕ in atTop, BitYLast.FinalCosts k) :
    limsup (fun N : ℕ => log (expected machine N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  local_costs rh nonvanishing zeros (BitYLast.reached arithmetic steps backend)

/-- The same code is used on every input. The three analytic premises
are used only in the proof, never to select the program. -/
theorem time :
    limsup (fun N : ℕ => log (expected machine N) /
      ((log (N:ℝ))^(1/3:ℝ) * (log (log (N:ℝ)))^(2/3:ℝ))) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  BitZDenominator.printed (f:=fun N => log (expected machine N))
    (local_costs rh nonvanishing zeros (BitYClosed.work rh grh))

/-- A direct eventual bound for every sufficiently padded average. -/
theorem exponential_bound (η : ℝ) (pos : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ L ≥ need N,
      average machine N L ≤ exp (((64/9:ℝ)^(1/3:ℝ)+η) *
        ((log (N:ℝ))^(1/3:ℝ) * (log (log (N:ℝ)))^(2/3:ℝ))) := by
  have paid := prices rh nonvanishing zeros (BitYLast.from_work rh grh (BitYClosed.work rh grh))
  filter_upwards [BitZRecursive.eventual linked.2 paid η pos, BitZDenominator.scale] with N h eq
  rw [←eq]
  exact h

/-- Every infinite stream supplies a long enough finite prefix.
Appending more bits preserves the output and the charge. -/
theorem stream (N : ℕ) (large : 1<N) (bits : ℕ → Bool) :
    let w : Word := List.ofFn (fun i : Fin (need N) => bits i.val)
    ∃ ps : List ℕ, BitZOutput.decode (BitZOutput.write ps) = some ps ∧
      ps.prod = N ∧ (∀ q ∈ ps, q.Prime) ∧
      ∀ suffix : Word, (run machine N (w ++ suffix)).written = some (BitZOutput.write ps) ∧
        (run machine N (w ++ suffix)).charge = (run machine N w).charge := by
  intro w
  have enough : need N ≤ w.length := by simp [w]
  obtain ⟨ps,out,read,prod,prime⟩ := returned rh nonvanishing zeros N large w enough
  refine ⟨ps,read,prod,prime,fun suffix => ?_⟩
  rw [BitZRecursive.append_run linked.2 w suffix large enough]
  exact ⟨out,rfl⟩

/-- Complete factorization in the charged bit model. The mean is
the uniform average over fair binary words. It is independent of
padding beyond the proved sufficient prefix. -/
theorem complete :
    Certified machine degree ∧
    (∀ N : ℕ, 1<N → ∀ w : Word, need N ≤ w.length →
      ∃ ps : List ℕ, (run machine N w).written = some (BitZOutput.write ps) ∧
        BitZOutput.decode (BitZOutput.write ps) = some ps ∧
        ps.prod = N ∧ ∀ q ∈ ps, q.Prime) ∧
    (∀ N : ℕ, 1<N → ∀ L ≥ need N, average machine N L = expected machine N) ∧
    limsup (fun N : ℕ => log (expected machine N) /
      ((log (N:ℝ))^(1/3:ℝ) * (log (log (N:ℝ)))^(2/3:ℝ))) atTop ≤ (64/9:ℝ)^(1/3:ℝ) :=
  ⟨linked.2,returned rh nonvanishing zeros,fun _ large => padding large,time rh nonvanishing zeros⟩

end BitZFactoringVerified

#print axioms BitZFactoringVerified.linked
#print axioms BitZFactoringVerified.padding
#print axioms BitZFactoringVerified.returned
#print axioms BitZFactoringVerified.prices
#print axioms BitZFactoringVerified.charge
#print axioms BitZFactoringVerified.phases
#print axioms BitZFactoringVerified.reduced
#print axioms BitZFactoringVerified.continuation
#print axioms BitZFactoringVerified.drivers
#print axioms BitZFactoringVerified.local_costs
#print axioms BitZFactoringVerified.estimates
#print axioms BitZFactoringVerified.private_and_final
#print axioms BitZFactoringVerified.rectangles_slots_final
#print axioms BitZFactoringVerified.reached_costs

#print axioms BitZFactoringVerified.exponential_bound
#print axioms BitZFactoringVerified.time
#print axioms BitZFactoringVerified.stream
#print axioms BitZFactoringVerified.complete
