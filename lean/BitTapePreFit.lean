module

public import BitTapePrePrice
public import BitTapePreHitMain
public import BitTapeMix

@[expose] public section

/-! A physical preliminary at the original cutoff. Only the separate
main-attempt producer remains as a premise of the sharp transfer. -/
noncomputable section
namespace BitTape.Pre
open BitTape.Compact (bin)
open SmallFactorBranch (Divisor)
open BitXHeap (Safe)
open SmallDivisor (out)
open PreHit (packet z trials)
open BitCantorBudgetedTrial (execute)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 16384
variable {N Z i : ℕ} {w t : List Bool}

open Filter
open BitYCutoff (f)
open BitZPrice (index)
open BitDirectJoinedPaidAttempt (pre)
variable {k : ℕ}

theorem credit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 1<N) (timely : cost N ≤ f k N)
    {d : Divisor N} (win : pre rh grh N pos w=some (some d,t)) :
    Quota.Credit block N k w := by
  obtain ⟨a,u,h,l,r⟩ := exec rh grh pos big win (index k N) (f k N)
  exact ⟨Block.fill block.Aux (endStore N (index k N) (f k N) a),u,a,r.mono timely,l,h,rfl⟩

theorem fits (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ pos : 0<N, Quota.Fits block N k (pre rh grh N pos) := by
  filter_upwards [fits_cost late,eventually_gt_atTop (1:ℕ)] with N h big
  intro pos
  exact ⟨0,fun _ _ _ _ e => credit rh grh pos big h e⟩

theorem sufficient (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (R : Draw.Block BitTape.Compact.Stack)
    (main : ∃ᶠ k : ℕ in atTop, PreHit.Main.Budget R k rh grh) :
    DFS.Certified (Node.block (Mix.engine R block)) ((64/9:ℝ)^(1/3:ℝ)) := by
  apply PreHit.Main.sharp rh grh (Mix.once _ _)
  apply (main.and_eventually (eventually_ge_atTop 15)).mono
  intro k hk
  apply PreHit.Main.lower hk.2 rh grh region hk.1 _ (Mix.route R block k)
  filter_upwards [fits hk.2 rh grh] with N h
  exact fun _ _ => h

end BitTape.Pre
#print axioms BitTape.Pre.fits
#print axioms BitTape.Pre.sufficient
