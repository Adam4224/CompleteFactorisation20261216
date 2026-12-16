module

public import BitYLastCriteria
public import BitYPickJoin
public import BitYFlagGateReady

@[expose] public section

/-! The public reports are paid for each late schedule on the installed
child selector. Keep the three remaining estimates on the same index. -/
namespace BitYLast
open Filter
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 4800000

theorem child_selector : BitYPublic.Children.install := rfl

theorem auxiliary {k : ℕ} (late : 15≤k) : Auxiliary k :=
  BitYFlagLaunch.installed_parts (X:=Record k) late child_selector
    (fun _ z => z.visit) (fun _ z => z.stage.g)

theorem remaining
    (r : ∀ᶠ k : ℕ in atTop, Prices k Private.Rectangles)
    (l : ∀ᶠ k : ℕ in atTop, Prices k Private.Loop)
    (f : ∀ᶠ k : ℕ in atTop, FinalCosts k) :
    ∃ᶠ k : ℕ in atTop, Work k := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 15,r,l,f] with k late boxes slots costs
  exact criteria (Private.private_costs late boxes slots) (auxiliary late) costs

theorem reached
    (arithmetic : ∀ᶠ k : ℕ in atTop, Private.TableCosts k)
    (steps : ∀ᶠ k : ℕ in atTop, Private.ScreenCosts k)
    (final : ∀ᶠ k : ℕ in atTop, FinalCosts k) :
    ∃ᶠ k : ℕ in atTop, Work k := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 15,arithmetic,steps,final] with k late roots slots costs
  exact criteria (Private.combined late (Private.root_costs (Private.include_coin (Private.selection roots))) slots) (auxiliary late) costs
end
end BitYLast
#print axioms BitYLast.auxiliary
#print axioms BitYLast.remaining
#print axioms BitYLast.reached
