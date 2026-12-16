module

public import ProbeSamplerWeights

@[expose] public section

/-! Astra 6.2. Literal projection of the accepted prime/root-index trials
onto the population used for all probes. -/
noncomputable section
namespace NativeProbeProposalPopulation

open Polynomial SignedCertificates Finset
open scoped Classical

variable {f : ℤ[X]} (roots : ℕ → List (Probe f)) (x d : ℕ)

abbrev raw := ProbePopulation.trials x d
abbrev ok := ProbeSamplerWeights.acceptedTrials x d roots

def population : Finset (Probe f) :=
  (raw x d).biUnion (fun s =>
    match ProbePopulation.proposal roots s with
    | none => ∅
    | some p => {p})

theorem mem {p : Probe f} : p∈population roots x d ↔
    ∃ s∈raw x d, ProbePopulation.proposal roots s=some p := by
  rw [population,mem_biUnion]
  constructor
  · rintro ⟨s,hs,hm⟩
    refine ⟨s,hs,?_⟩
    cases v : ProbePopulation.proposal roots s with
    | none => simp [v] at hm
    | some q =>
      have e : p=q := by simpa only [v,mem_singleton] using hm
      rw [e]
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,by simp [h]⟩

theorem exact_population (bound : ∀ p, (roots p).length ≤ d)
    (labels : ∀ p q, q∈roots p → q.p=p) (p : Probe f) :
    p∈population roots x d ↔ p.p∈Ioc (x/2) x ∧ p∈roots p.p := by
  rw [mem]
  constructor
  · rintro ⟨s,hs,hm⟩
    exact ProbeSamplerWeights.proposal_sound roots labels hs hm
  · rintro ⟨hr,hp⟩
    exact ProbePopulation.trial_of_probe roots bound p hr hp

theorem accepted_card (bound : ∀ p, (roots p).length ≤ d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q, q∈roots p → q.p=p) : (ok roots x d).card = (population roots x d).card :=
  ProbeSamplerWeights.accepted_counts _ roots (exact_population roots x d bound labels) bound unique labels

theorem conditional_uniform (bound : ∀ p, (roots p).length ≤ d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q, q∈roots p → q.p=p) (p : Probe f) (hp : p∈population roots x d) :
    (((raw x d).filter (fun s => ProbePopulation.proposal roots s = some p)).card : ℚ) /
      (ok roots x d).card = 1/(population roots x d).card :=
  (ProbeSamplerWeights.acceptance_and_conditional _ roots (exact_population roots x d bound labels)
    bound unique labels).2 p hp

theorem miss_card (failure : Probe f → Prop) :
    ((population roots x d).filter failure).card ≤
      ((ok roots x d).filter (fun s => ∀ q : Probe f, ProbePopulation.proposal roots s=some q → failure q)).card := by
  let out := (population roots x d).filter failure
  let missing := (ok roots x d).filter (fun s => ∀ q : Probe f,
    ProbePopulation.proposal roots s=some q → failure q)
  have sub : out.image some ⊆ missing.image (ProbePopulation.proposal roots) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨good,fail⟩ := mem_filter.mp hq
    obtain ⟨s,hs,hz⟩ := (mem roots x d).mp good
    have accepted : s∈ok roots x d := mem_filter.mpr ⟨hs,by simp [hz]⟩
    refine mem_image.mpr ⟨s,mem_filter.mpr ⟨accepted,?_⟩,hz⟩
    intro q' same
    have e := Option.some.inj (same.symm.trans hz)
    exact e.symm ▸ fail
  have price := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (Option.some_injective _)] at price
  exact price

theorem miss_price (failure : Probe f → Prop)
    (estimate : 3*((ok roots x d).filter (fun s => ∀ q : Probe f,
      ProbePopulation.proposal roots s=some q → failure q)).card ≤ 2*(ok roots x d).card)
    (bound : ∀ p, (roots p).length ≤ d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q, q∈roots p → q.p=p) :
    3*((population roots x d).filter failure).card ≤ 2*(population roots x d).card := by
  have h := (Nat.mul_le_mul_left 3 (miss_card roots x d failure)).trans estimate
  rw [accepted_card roots x d bound unique labels] at h
  exact h
end NativeProbeProposalPopulation
