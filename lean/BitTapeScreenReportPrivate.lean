module

public import BitTapeScreenReport
public import BitTapeScreenReportStamped

@[expose] public section

/-! The physical local private gate computes the integer cutoff
pair and consumes exactly the prefix reached at that screen. -/
noncomputable section
namespace BitTape.ScreenReport
open MainPrivateScreenReports (Report)
open TreeIO (state)
def privateGate := Stamp.block gate
def private_exp := (Stamp.small degree).choose
theorem private_exec : PrivateSpec privateGate private_exp := Stamp.complete gate_spec

theorem private_paid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (a : ℕ) (pos : 0<a) (fit : a≤N)
    {w t : List Bool} {r : Report N i a}
    (h : BitPrivatePaidScreen.gate rh grh k N i a pos w=some (r,t)) :
    ∃ u, w=u++t ∧ privateGate.Paid (state (privateInput k N i a) true) (state (privateOutput r) false)
      u (2*privateCost private_exp k N i) := by
  obtain ⟨u,e,p⟩ := private_exec rh grh k N i a pos fit h
  exact ⟨u,e,p.paid⟩

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.private_paid
