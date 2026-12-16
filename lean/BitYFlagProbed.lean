module

public import BitYFlagLookups

@[expose] public section

/-! Recover both levels of query receipts from the exact evaluated
probe reply passed to the initialized continuation. -/
namespace BitYFlag
open BitXCode BitYCost BitYProbeCount BitProbePaidLoops
open NativeInitializedField (Proposal)
open NativeProbeIdealField (Population)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
open BitProbePaidCursor (report field packet proposalCap report_bound)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
noncomputable section

open BitYFamily BitYSetup BitYProbe
open LateOpenedProbePayoff (Data)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)

theorem probed_access {N k n m K L A : ℕ} [NeZero N] {D : Data k N n m}
    {p : Records n m} {size : p.2.length=N.size}
    {same : ∀ i, recordForm p size i=(D.P i).form} {ok : Correct}
    {r ρ u w : T} {out : D.Probes} {bits tail : List Bool}
    (tab : Installed p size r L K)
    (hit : (probed size same ok A bits).1=some (some out,tail))
    (ev : Eval (driver reportProgram) (ctx N n m r ρ A bits)
      (accepted u w (probed size same ok A bits).2)) :
    Lookups (PricedProbe D.P) (access N.size+15) out u := by
  let P := D.P
  let F := recordForm p size
  let a := cache N F (width N)
  let cert := BitPrivateInitializedSlot.cache_eq P F same (width N)
  let installed : reportProgram=reportCode := rfl
  let maxBit := fun i => Finset.univ.sup (fun j => (F i j).natAbs.size)
  let B := peak maxBit
  have bound (i : FieldSlot N.size) (j : Fin (levels n m i+2+1)) :
      (F i j).natAbs.size ≤ B :=
    (Finset.le_sup (f:=fun t => (F i t).natAbs.size) (Finset.mem_univ j)).trans (below maxBit i)
  let V := fun i => reportFee N (levels n m i) (a i).precision A K B
      (rawFee N (levels n m i) (a i).precision)
  let s := σ N n m r
  have resident : Resident P F same a cert ok A (.pair degree s) (.pair absent s)
      (.pair form s) (.pair metadata s) L (peak V) := by
    intro i
    obtain ⟨u,v,w,d,b,f,y,rw,c⟩ := tab i
    exact ⟨u,v,w,d,b,f,y,rw,fun _ => installed_ready installed rw c (bound i) (below V i)⟩
  obtain ⟨v,run,hv⟩ := pricedFamily P F same a cert ok A resident
    (below (fun i => fieldPrice N (levels n m i) A (F i) (a i) 220 (peak V)))
    (below (fun i => BitProbePaidCursor.fieldCap A N (F i) (a i))) ρ bits
  have eq := evaluation_unique ev run.value
  rw [←eq] at hv
  obtain ⟨z,_,hz,hr,_⟩ := hv
  change RO (RP (RO (Lookups (PricedProbe D.P) (access N.size+15))) (RL RB))
    (probed size same ok A bits).1 z at hr
  rw [hit] at hr
  obtain ⟨_,rfl,_,_,rfl,⟨_,rfl,h⟩,_⟩ := hr
  cases hz
  exact h

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.probed_access
