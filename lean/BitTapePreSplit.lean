module

public import BitTapePreRace
public import BitTapePrePrepare
public import BitTapePreHitArithmetic

@[expose] public section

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

open PrePrologue (divisor)
open SmallDivisor (search)
open BitDirectJoinedPaidAttempt (pre)
theorem cases_initial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 1<N) {d : Divisor N} (win : pre rh grh N pos w=some (some d,t)) :
    Safe N (initial N) ∨ (initial N=0 ∧ PreHit.hit pos big w) := by
  unfold initial
  split
  next zero =>
    cases e : search N (z N) with
    | some v => exact Or.inl v.property
    | none =>
      refine Or.inr ⟨rfl,?_⟩
      rcases PreHit.pre_success rh grh pos big win with h|h|h
      · rw [(PrePrologue.divisor_zero N).mp zero] at h
        contradiction
      · obtain ⟨p,a,b,c,l⟩ := PreHit.trial_iff.mp h
        obtain ⟨v,hv,_⟩ := SmallDivisor.complete l ⟨a,b,c⟩
        rw [e] at hv
        contradiction
      · exact h
  next ne => exact Or.inl (PrePrologue.divisor_proper N ne)

def splitBlock := prepare.draw.seq curves
def work (N : ℕ) := setupPrice N+1+(trials N*(price N (z N)+2)+1)

theorem split_exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 1<N) {d : Divisor N} (win : pre rh grh N pos w=some (some d,t)) :
    ∃ a u, Safe N a ∧ u <+: w ∧ splitBlock.Exec (start N) (found N (z N) a) u (work N) := by
  have run := (prepare_exec big).draw
  rcases cases_initial rh grh pos big win with h|⟨e,hit⟩
  · refine ⟨initial N,[],h,⟨w,rfl⟩,?_⟩
    exact (run.seq (stop h)).mono (by unfold work;omega)
  · rw [e] at run
    obtain ⟨a,u,h,l,r⟩ := complete pos big hit
    exact ⟨a,u,h,l,run.seq r⟩

end BitTape.Pre
#print axioms BitTape.Pre.split_exec
