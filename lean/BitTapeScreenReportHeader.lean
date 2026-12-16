module

public import BitTapeDrawBlock
public import BitTapeTreeStep
public import BitYSourceReport
public import BitYPrivateFactorList
public import BitAuxiliaryPaidReport

@[expose] public section

/-! A fixed public and private report interface. The fair input is
external, never encoded as a second copy in the request. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T num)
open FifthPrintedGateWiring (Report)
open TreeIO (state)
open LateInternalGatePrices (genus)
open BitYSource (reportWidth reportScale)

def input (fast : Bool) (N base target a : ℕ) :=
  T.pair (.bit fast) (.pair (num N) (.pair (num base) (.pair (num target) (num a))))

def output (r : Report) := T.pair (BitYPrivate.factorsTree r.factors) (.pair .nil .nil)

def cost (d : ℕ) (fast : Bool) (N base target a : ℕ) :=
  reportWidth N base target a ^ d * (reportScale fast base target + 1)

def publicFee (d N y a : ℕ) := (N.size+y.size+a.size+2)^d * (genus y+1)

def Public (P : Draw.Block Pair.Port) (d : ℕ) : Prop :=
  ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N y a : ℕ)
    {w t : List Bool} {r : Report},
    (BitAuxiliaryPaidReport.report rh grh fee N y a w).2=some (r,t) →
    ∃ u, w=u++t ∧ P.Exec (state (input false N 0 y a) true) (state (output r) false)
      u (publicFee d N y a)

def All (P : Draw.Block Pair.Port) (d : ℕ) : Prop :=
  ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fast : Bool) (N base target a : ℕ)
    {w t : List Bool} {r : Report},
    BitYSource.read rh grh fast N base target a w=some (r,t) →
    ∃ u, w=u++t ∧ P.Exec (state (input fast N base target a) true) (state (output r) false)
      u (cost d fast N base target a)

end BitTape.ScreenReport
