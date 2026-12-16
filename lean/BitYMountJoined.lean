module

public import BitYMountCheck
public import BitYMountLaunch
public import BitYSlotRate
public import BitYLocalPaid

@[expose] public section

/-! Close both estimates for the private epoch on the installed code.
Ordinary work is paid at each slot and the initial credit only once. -/
namespace BitYMount
open BitXCode BitYResume BitYLast BitYLast.Private
open PrintedScheduleCoefficient (pivot)
open Filter
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000
variable {k : ℕ}

theorem screen_costs (late : 15 ≤ k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ScreenCosts k := by
  obtain ⟨d,gate⟩ := BitYScreen.gate_ready rh grh
  have h := gives_start late gate (launch_cost late rh grh)
  apply BitYSlotControl.screens rfl
  refine ⟨pivot k,_,_,?_,bill_rate (X:=Request k) late d (fun _ q => geometry q),
    init_rate (X:=Request k) late d (fun _ q => geometry q),?_⟩
  · exact lt_add_of_pos_right _ (div_pos (BitYCutoff.e_pos k) (by norm_num))
  filter_upwards [h] with N each
  intro q x
  let s : Entry (geometry q) := ⟨q.p,q.size,q.r,q.same,q.installed,q.g,q.data,q.main⟩
  have same : BitYLast.Private.screen = BitYMount.screen BitYSource.singleBody := by
    unfold BitYLast.Private.screen
    rw [BitYMount.installed]
    rfl
  unfold screener
  rw [same]
  exact each (geometry q) s (opened q x (policy q)) rfl rfl rfl rfl rfl rfl

theorem private_costs (late : 15 ≤ k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    Prices k Price :=
  combined late (root_costs (include_coin (BitYLocal.localCosts k))) (screen_costs late rh grh)

end BitYMount
#print axioms BitYMount.screen_costs
#print axioms BitYMount.private_costs
