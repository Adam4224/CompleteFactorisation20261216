module

public import BitYReconstructRowsReached
public import BitYReconstructFieldPrice
public import BitYReconstructItineraryPrice

@[expose] public section

/-! The archive debit pays all linear traversals and actual coefficient
arithmetic. Its multiplier uses only rate-zero widths and callback prices. -/
noncomputable section
namespace BitYReconstruct.Rows
open Filter BitXCode BitYCost BitYReconstruct
open BitYBackend (Call Cost Rate)
open BitYFeasible (Small)
open BitYReconstructArchive (Valid RIndex)
open BitPrivateInitializedSlot (raw)
open BitPublicBackendClock (runRows)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

variable {X : ℕ → Type}

private theorem rate_of_small {f : ℕ → ℕ} {w : Cost X} (hs : Small id f) (hw : Rate 0 w) :
    Rate 0 (fun N x=>f (w N x)) := by
  obtain ⟨d,price⟩ := hs
  exact ((hw.add (Rate.c 2)).pow d).mono (Eventually.of_forall fun N x=>price (w N x))

theorem fieldLimit_rate {B C : Cost X} (b : Rate 0 B) (c : Rate 0 C) (d : ℕ) :
    Rate 0 (fun N x=>fieldLimit N (B N x) (C N x) d) := by
  have nw := Rate.bits (X:=X)
  have kw := nw.size
  have prop : Rate 0 (fun N x=>proposalLimit N (B N x) (C N x) d) :=
    (((nw.add b).add c).add (Rate.c 2)).pow d
  have ab := nw.add b
  have recovery := rate_of_small recoverWork_small b
  have bound := ab.add recovery
  have answer : Rate 0 (fun N x=>answerWork ((0:ℕ).size+N.size+B N x) (recoverWork (B N x))) := by
    simp only [Nat.size_zero,zero_add]
    exact (rate_of_small answerWork_small bound).mono (Eventually.of_forall fun _ _=>
      answerWork_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  obtain ⟨e,large⟩ := Field.price_small
  exact ((((((b.add nw).add kw).add c).add prop).add answer).add (Rate.c 2)).pow e |>.mono
    (Eventually.of_forall fun N x=>large (B N x) N N.size (C N x) _ _)

theorem reachedPrice_rate {B C : Cost X} (b : Rate 0 B) (c : Rate 0 C) (d : ℕ) :
    Rate 0 (fun N x=>reachedPrice N (B N x) (C N x) d) := by
  have nw := Rate.bits (X:=X)
  have kw := nw.size
  have e := rate_of_small BitYReconstructEncounter.price_small b
  have r0 := (((((nw.add kw).add b).add c).add b).add (Rate.c 1))
  have rat : Rate 0 (fun N x=>rationalWork (Nat.size 0+N.size+N.size.size+B N x+C N x+B N x+1)) := by
    simpa only [Nat.size_zero,zero_add] using rate_of_small rationalWork_small r0
  have s := rate_of_small setupWork_small b
  have f := fieldLimit_rate b c d
  obtain ⟨q,qp⟩ := itineraryPrice_poly
  obtain ⟨r,sp⟩ := itinerarySlotsWork_poly
  have w : Rate 0 (fun N x=>itineraryPrice (B N x) N (fieldLimit N (B N x) (C N x) d)) :=
    ((((b.add nw).add f).add (Rate.c 2)).pow q).mono (Eventually.of_forall fun N x=>qp (B N x) N _)
  have slots : Rate (X:=X) 0 (fun N _=>itinerarySlotsWork N.size) :=
    ((nw.add (Rate.c 2)).pow r).mono (Eventually.of_forall fun N _=>sp N.size)
  exact (((((((e.add rat).add s).add w).add slots).add ((Rate.c 200).left b)).add (Rate.c 500)).add (Rate.c 380))

/-- Every reached call receives a rate-zero coefficient on its exact source debit. -/
theorem app_rate {k : ℕ} (late : 15≤k) (call : ∀ N,X N→Call k N) {C : Cost X} (hc : Rate 0 C) :
    ∃ b : Cost X, Rate 0 b ∧ ∀ᶠ N : ℕ in atTop, ∀ z : X N,
      let v := call N z
      ∀ {i j l m u p h : ℕ} {E D K M R F I x f y ρ : T},
        Valid v.archive x → RL (RIndex v.archive) v.ids y → BitYFlag.Ready v.F f (C N z) →
        Within E ρ (num N) i → Within D ρ (num (raw k N)) j → Within K ρ (num N.size) l →
        Within M ρ (num 0) m → Within R ρ x u → Within F ρ f p → Within I ρ y h →
        Within (applySeven runRowsCode E D K M R F I) ρ
          (runTree (outcomeTree (residue N)) (runRows 0 v.archive v.F v.ids))
          (i+j+l+m+u+p+h+b N z*((runRows 0 v.archive v.F v.ids).2+1)) := by
  obtain ⟨d,proposal⟩ := proposal_poly
  refine ⟨_,reachedPrice_rate ((inputWidth_rate late).pull call) hc d,?_⟩
  filter_upwards [volume_le late,eventually_gt_atTop (1:ℕ)] with N vol big
  intro z
  dsimp only
  intro i j l m u p h E D K M R F I x f y ρ ar ids ready hn hd hk ha hr hf hy
  exact reached_app (call N z) big (vol (call N z)) proposal ar ids ready hn hd hk ha hr hf hy

end BitYReconstruct.Rows
end
#print axioms BitYReconstruct.Rows.app_rate
