module

public import NativeProbeCheckedFamily
public import NativeProbeInitializedTuple

@[expose] public section

/-! Astra 6.2. Accepted probe populations provide the physical witnesses
used in the Checked initialized field family. -/
noncomputable section
namespace NativeProbeCheckedPopulation

open Finset PhysicalNativeSetup NativeProbeCheckedFamily NativeInitializedField
open NativeProbeInitializedTuple NativeProbeParameters NativeMixedLedger NativeMixedPrepared
open PrivateAddressedSlots
open scoped NumberField Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 15000

theorem accepted_address {N n : ℕ} (P : Proposal N n) (w : ℕ)
    (q : SignedCertificates.Probe P.f) (h : q∈pop P w) :
    ∃ s∈ProbePopulation.trials (ProbePrintedWindow.xNat (NativeProbeParameters.precision P w)) (n+2),
      ProbePopulation.proposal (ProbeRootEnumeration.roots P.f) s = some q := by
  unfold pop at h
  generalize _r : ProbeRootEnumeration.roots P.f = r at h ⊢
  generalize _x : ProbePrintedWindow.xNat (NativeProbeParameters.precision P w) = x at h ⊢
  have form := @NativeProbeProposalPopulation.mem P.f r x (n+2) q
  convert (form.mp (by convert h using 1)) using 1

end NativeProbeCheckedPopulation
