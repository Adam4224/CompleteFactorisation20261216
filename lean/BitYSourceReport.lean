module

public import BitYSourceMount
public import LateInternalGatePrices

@[expose] public section

/-! Interface for the two native report readers used by the private
source. The tape is the rightmost subtree in the register. -/
namespace BitYSource
open BitXCode BitYCost BitYPublic
open FifthPrintedGateWiring (Report)
open LateInternalGatePrices (genus elliptic)
set_option autoImplicit false
noncomputable section

abbrev RReport : Rel Report := fun z =>
  more (RL RPair z.factors) (more (RO RN z.gcdInput) (fun _ => True))

def read (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fast : Bool) (N base target a : ℕ) :=
  if fast then BitPrivateReportInput.combined rh grh BitCantorBudgetedTrial.execute N base target a
  else BitPrivateReportInput.rational rh grh BitCantorBudgetedTrial.execute N target a

def reportInput (fast : Bool) (N base target a : ℕ) (bits : List Bool) :=
  T.pair (.bit fast) (.pair (num N) (.pair (num base) (.pair (num target)
    (.pair (num a) (.bits bits)))))

abbrev ReportFee := Bool → ℕ → ℕ → ℕ → ℕ → ℕ

def ReportSpec (body : T) (fee : ReportFee) :=
  ∀ rh grh fast N base target a bits ρ, ∃ z,
    Within body (.pair (reportInput fast N base target a bits) ρ) z (fee fast N base target a) ∧
    RRead RReport (read rh grh fast N base target a bits) z

def reportScale (fast : Bool) (base target : ℕ) :=
  if fast then genus base + elliptic target else genus target

def reportWidth (N base target a : ℕ) := N.size + base.size + target.size + a.size + 2

def ReportPrice (fee : ReportFee) :=
  ∃ d : ℕ, ∀ fast N base target a, fee fast N base target a ≤
    reportWidth N base target a ^ d * (reportScale fast base target + 1)

end
end BitYSource
