module

public import BitTapeProbeVerified
public import BitTapeProbeCacheRest
public import BitTapeProbeCacheFlag
public import BitTapePreHitMainItinerary

@[expose] public section

/-! One remaining sharp obligation, on the actual resident packet.
The processor and the field itinerary are fixed independently of k. -/
noncomputable section
namespace BitTapeCacheVerified
open BitGenusDirichletGRHImport BitTape Filter
open BitTape.PreHit.Main
open BitTape.Probe.Cache (Capture cachedBlock)
open LateAuxiliarySchedule (base)
open BitYBackend (Rate)
set_option maxRecDepth 54000
set_option synthInstance.maxSize 200000
set_option maxHeartbeats 6800000

def Paid (B : Draw.Block Front.Wide) (k : ℕ) :=
  ∃ (a : ℝ) (s : ℕ → ℕ), a < BitYDispatch.ceiling k ∧ 2*base k ≤ a ∧
    Rate (X:=fun _ => Unit) a (fun N _ => s N) ∧ Capture B k s Order.Params.data

def machine (B : Draw.Block Front.Wide) := Node.block (Mix.engine
  (Bundle.producer (Opening.Post.program (Probe.Rest.produce (cachedBlock B))) Itinerary.block)
  Pre.block)

theorem sufficient (rh : RiemannHypothesis)
    (nonvanishing : DirichletLNonvanishingRightOfHalf) (zeros : DirichletLZerosOnLine)
    (B : Draw.Block Front.Wide) (often : ∃ᶠ k : ℕ in atTop, Paid B k) :
    DFS.Certified (machine B) ((64/9:ℝ)^(1/3:ℝ)) := by
  apply BitTapeProbeVerified.sufficient rh nonvanishing zeros (cachedBlock B) Itinerary.block
  apply (often.and_eventually (eventually_ge_atTop 15)).mono
  rintro k ⟨⟨a,s,gap,le,rate,h⟩,late⟩
  obtain ⟨p,hp,c⟩ := Probe.Cache.capture B rh (ofDirichletLFunction nonvanishing zeros) late le rate h
  exact ⟨Order.Params.data,a,p,Itinerary.price,gap,le,hp,Itinerary.rate late,c,Itinerary.fields late⟩

end BitTapeCacheVerified
#print axioms BitTapeCacheVerified.sufficient
