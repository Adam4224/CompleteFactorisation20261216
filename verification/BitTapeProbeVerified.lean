module

public import BitTapeProbeDone
public import BitArithmeticVerifiedSources

@[expose] public section

/-! Two remaining producer obligations for the sharp physical bound.
Setup and probes consume physical random prefixes. The remaining
work starts with a successful probe table and its exact transcript. -/
noncomputable section
namespace BitTapeProbeVerified
open BitGenusDirichletGRHImport BitTape Filter
open BitTape.PreHit.Main
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
set_option maxHeartbeats 6000000

variable (rh : RiemannHypothesis)
    (nonvanishing : DirichletLNonvanishingRightOfHalf) (zeros : DirichletLZerosOnLine)

theorem sufficient (B : Draw.Block Front.Wide) (P : Block Bundle.Slot)
    (often : ∃ᶠ k : ℕ in atTop, Probe.Rest.Funded B rh
      (ofDirichletLFunction nonvanishing zeros) P k) :
    DFS.Certified (Node.block (Mix.engine
      (Bundle.producer (Opening.Post.program (Probe.Rest.produce B)) P) Pre.block)) ((64/9:ℝ)^(1/3:ℝ)) :=
  Probe.Rest.certified B rh _ P BitArithmeticVerifiedSources.region often

end BitTapeProbeVerified
#print axioms BitTapeProbeVerified.sufficient
