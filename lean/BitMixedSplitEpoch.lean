module

public import BitEpochCostExpansion

@[expose] public section

/-! Astra 6.2. One attempted split spends two fair bits, then runs the
selected charged branch with the remaining budget of the outer slot. -/
namespace BitMixedSplitEpoch
open FairRestartDeadline FairStoppedSuffix.Reader BitEpochCostClock

variable {α σ τ : Type*}

/-- The rough branch is selected by `00`. The other three words enter
the same preliminary program with their untouched suffix. -/
def mix (preliminary rough : Epoch α) : Epoch α :=
  .flip (.flip rough preliminary) (.flip preliminary preliminary)

theorem resume_prefix (preliminary rough : Epoch α) (budget : ℕ) :
    Epoch.resume (mix preliminary rough) (budget+2) (mix preliminary rough) =
      .draw (.draw (Epoch.resume (mix preliminary rough) budget rough)
        (Epoch.resume (mix preliminary rough) budget preliminary))
        (.draw (Epoch.resume (mix preliminary rough) budget preliminary)
          (Epoch.resume (mix preliminary rough) budget preliminary)) := rfl

theorem fail (preliminary rough : Epoch α) :
    (mix preliminary rough).fail = (3*preliminary.fail+rough.fail)/4 := by
  simp only [mix,Epoch.fail]
  ring

theorem success (preliminary rough : Epoch α) :
    1-(mix preliminary rough).fail =
      (3*(1-preliminary.fail)+(1-rough.fail))/4 := by
  rw [fail]
  ring

theorem ticks (preliminary rough : Epoch α) :
    (mix preliminary rough).ticks = 2+(3*preliminary.ticks+rough.ticks)/4 := by
  simp only [mix,Epoch.ticks]
  ring

theorem ticks_le (preliminary rough : Epoch α) {limit : ℝ}
    (first : preliminary.ticks≤limit) (second : rough.ticks≤limit) :
    (mix preliminary rough).ticks≤2+limit := by
  rw [ticks]
  linarith only [first,second]

/-- Each part uses the existing checked positive-price interpreter. The
branch counters may differ while their outer restart slot is shared. -/
def ofInstructions (pre : σ→BitEpochCostCutoff.Instruction σ α)
    (rough : τ→BitEpochCostCutoff.Instruction τ α)
    (preFuel roughFuel preBudget roughBudget mount extra : ℕ) (p : σ) (r : τ) : Epoch α :=
  mix (BitEpochCostExpansion.chargedEpoch pre preFuel preBudget mount extra p)
    (BitEpochCostExpansion.chargedEpoch rough roughFuel roughBudget mount extra r)

theorem instruction_law (pre : σ→BitEpochCostCutoff.Instruction σ α)
    (rough : τ→BitEpochCostCutoff.Instruction τ α)
    (preFuel roughFuel preBudget roughBudget mount extra preWord roughWord : ℕ)
    (p : σ) (r : τ) (preRoom : preFuel≤preWord) (roughRoom : roughFuel≤roughWord) :
    let epoch := ofInstructions pre rough preFuel roughFuel preBudget roughBudget mount extra p r
    epoch.ticks = 2+(mount:ℝ)+(extra+1:ℝ)*
      (1+(3*expectedWork pre p preFuel preWord preBudget+
        expectedWork rough r roughFuel roughWord roughBudget)/4) ∧
    1-epoch.fail = (3*BitEpochCostClock.success pre p preFuel preWord preBudget+
      BitEpochCostClock.success rough r roughFuel roughWord roughBudget)/4 := by
  dsimp only [ofInstructions]
  have first := BitEpochCostExpansion.charge_law pre preFuel preBudget mount extra preWord p preRoom
  have second := BitEpochCostExpansion.charge_law rough roughFuel roughBudget mount extra roughWord r roughRoom
  constructor
  · rw [ticks,first.1,second.1]
    ring
  · rw [success,first.2,second.2]

end BitMixedSplitEpoch

set_option linter.hashCommand false in
#print axioms BitMixedSplitEpoch.instruction_law
