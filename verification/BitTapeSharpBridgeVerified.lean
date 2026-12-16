module

public import BitTapeCacheVerified
public import BitTapeSharpSources
public import BitTapePackComplete
public import BitTapePackDemand
public import BitTapeBridge

@[expose] public section

/-! The fixed public queue, ledger and archive implement the remainder
of a credited attempt after the private scan. The resulting traversal
has the target leading coefficient for any single private machine
meeting the stated pivot allowance. -/
noncomputable section
namespace BitTapeSharpBridgeVerified
open BitGenusDirichletGRHImport
open BitTape
open Filter
open PrintedScheduleCoefficient (pivot)
set_option maxRecDepth 54000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 300000

def backend (P : Draw.Block Private.Port) :=
  Bridge.block P Packing.Demand.block Sharp.queue Packing.block

theorem credit {k : ℕ} (late : 15≤k) {P : Draw.Block Private.Port}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {W L K : ℕ→ℕ}
    (priv : Private.Capture.Spec P rh grh k (pivot k) W L K) :
    BitTapeCacheVerified.Paid (backend P) k := by
  have gap : pivot k < BitYDispatch.ceiling k := by
    unfold BitYDispatch.ceiling
    exact lt_add_of_pos_right _ (div_pos (BitYCutoff.e_pos k) (by norm_num))
  exact Bridge.complete (t:=@Packing.price) late gap priv
    Packing.Demand.spec Packing.Demand.mono Packing.Demand.costs
    (Sharp.public_paid late) Packing.spec Packing.costs

theorem sufficient (rh : RiemannHypothesis)
    (nonvanishing : DirichletLNonvanishingRightOfHalf) (zeros : DirichletLZerosOnLine)
    (P : Draw.Block Private.Port)
    (paid : ∀ k : ℕ, 15≤k → ∃ W L K, Private.Capture.Spec P rh (ofDirichletLFunction nonvanishing zeros)
      k (pivot k) W L K) :
    DFS.Certified (BitTapeCacheVerified.machine (backend P)) ((64/9:ℝ)^(1/3:ℝ)) := by
  apply BitTapeCacheVerified.sufficient rh nonvanishing zeros
  refine Filter.Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop 15] with k late
  obtain ⟨_,_,_,priv⟩ := paid k late
  exact credit late priv

end BitTapeSharpBridgeVerified
#print axioms BitTapeSharpBridgeVerified.credit
#print axioms BitTapeSharpBridgeVerified.sufficient
