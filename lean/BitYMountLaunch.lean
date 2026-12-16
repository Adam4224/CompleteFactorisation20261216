module

public import BitYMountRate
public import BitYSourceLaunch

@[expose] public section

/-! Instantiate the uniform prime routine on the initialized field
and the actual two schedule closures. -/
namespace BitYMount
open BitYPrivate (InitGeometry)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

theorem launch_cost {k : ℕ} (late : 15 ≤ k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    LaunchCost BitYSource.singleBody k := by
  have rate := BitYField.budget_rate (X:=InitGeometry k) late (fun _ a=>a)
  filter_upwards [BitYSource.launch late rate] with N h
  intro a g t field ρ η
  let _ := a.nz
  have mem := Finset.mem_product.mp (Finset.mem_sigma.mp a.data.z.property).1
  intro b st
  exact h a rh grh (Nat.pos_of_ne_zero (NeZero.ne N)) mem.1 mem.2
    (BitYField.budget_tables a) field ρ η st

end BitYMount
set_option linter.hashCommand false in
#print axioms BitYMount.launch_cost
