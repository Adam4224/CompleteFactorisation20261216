module

public import BitTapeSharpBridgeVerified
public import BitTapePrivateCaptureFinal

@[expose] public section

/-! One fixed, finite multitape controller, including retries, recursion
and output. Its expected number of physical transitions has upper
leading coefficient (64/9)^(1/3) in the single-field construction. -/
noncomputable section
namespace BitTapeSharpVerified
open BitGenusDirichletGRHImport
open BitTape
open BitTapeSharpBridgeVerified (backend)
set_option maxRecDepth 64000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 320000

def privateScan := Private.Capture.Boot.block (Private.Capture.Slot.block Private.Capture.Config.code ScreenReport.privateGate Sharp.primes)
def splitter := BitTapeCacheVerified.machine (backend privateScan)
def machine := DFS.controller splitter

theorem complete (rh : RiemannHypothesis)
    (nonvanishing : DirichletLNonvanishingRightOfHalf) (zeros : DirichletLZerosOnLine) :
    DFS.Certified splitter ((64/9:ℝ)^(1/3:ℝ)) := by
  apply BitTapeSharpBridgeVerified.sufficient rh nonvanishing zeros privateScan
  intro k late
  obtain ⟨W,entry⟩ := Sharp.private_paid late
  obtain ⟨F,policy⟩ := Private.Capture.Slot.policy (P:=Sharp.primes) late entry.1
  exact Private.Capture.Boot.complete rh (ofDirichletLFunction nonvanishing zeros) late entry policy

end BitTapeSharpVerified
#print axioms BitTapeSharpVerified.complete
