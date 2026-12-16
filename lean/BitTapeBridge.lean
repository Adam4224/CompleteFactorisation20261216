module

public import BitTapeBridgeArchive

@[expose] public section

/-! One fixed private-to-backend block. Width and payment envelopes
occur only in the proof, never as advice tapes or program parameters. -/
noncomputable section
namespace BitTape.Bridge
open BitTape.Compact (bin)
open BitTape.Probe.Cache (Load packet Prepared)
open Probe
open Packing
open TreeIO (width tape)
open LateAuxiliarySchedule (base)
open BitYDispatch (ceiling)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 250000
set_option maxRecDepth 42000

theorem complete {k : ℕ} {β : ℝ} {W L K : ℕ→ℕ}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {P : Draw.Block Private.Port} {Q : Draw.Block Queue.Port}
    {D : Block Once.Port} {pack : Block Packing.Wide}
    {d : ℕ→ℕ→ℕ} {t : Packing.Price}
    (late : 15 ≤ k) (gap : β<ceiling k)
    (priv : Private.Capture.Spec P rh grh k β W L K)
    (demand : Demand.Spec D d) (mono : Demand.Mono d) (dc : Demand.Costs d)
    (pub : Public.Paid Q k)
    (map : Packing.Spec pack (@t)) (tc : Packing.Costs (@t)) :
    ∃ (a : ℝ) (s : ℕ→ℕ), a<ceiling k ∧ 2*base k ≤ a ∧ Bounded a s ∧
      Cache.Capture (block P D Q pack) k s (fun N=>Order.Params.data N) := by
  obtain ⟨w,l,fee,active⟩ := priv
  obtain ⟨M,H,m,h,queue⟩ := pub
  obtain ⟨a,J,small,le,r,cost⟩ := cover (t:=@t) late gap dc tc w m l fee h
  refine ⟨a,_,small,le,r,?_⟩
  filter_upwards [active,queue,cost,Cache.flagged late,Base.ready late,Probe.fields_small late,
    Supply.valid late,map late] with N doPriv doPub paid prep baseRun fields supply make
  intro test good big nz
  obtain ⟨B,step⟩ := doPriv test good big
  refine ⟨B,?_⟩
  intro u w len short r l setup hs ht x f tail win
  have fit := Supply.ctx_size l x fields short
  have b : BaseReady l x u := ⟨baseRun.1,baseRun.2 l x u short⟩
  have mounted := prep r l u short setup hs ht x
  obtain ⟨fast,log⟩ := step u w len short r l setup hs ht x mounted
  rcases win with direct|screen|⟨p,h|h⟩
  · exact Or.inl (fast_exit fit (fast f tail (.inl direct)))
  · exact Or.inl (fast_exit fit (fast f tail (.inr screen)))
  · obtain ⟨xs,e,run,_⟩ := doPub test good big l x u w short mounted p h
    exact Or.inl (second_exit (d:=f) (tail:=tail) demand mono fit b p (log p) ⟨xs,e,run⟩)
  · right
    refine archive (t:=@t) demand mono fit b short mounted p (log p) ?_ supply make paid h
    intro ws suffix arrive
    obtain ⟨xs,e,run,ok⟩ := doPub test good big l x u w short mounted p arrive
    exact ⟨xs,e,run,ok ws rfl⟩

end BitTape.Bridge
#print axioms BitTape.Bridge.complete
