module

public import ProbePopulation

@[expose] public section

/-! Astra 6.2. Exact acceptance probability and conditional uniformity for
the actual single prime and root-index proposal. -/

noncomputable section
namespace ProbeSamplerWeights
open Finset Polynomial ProbePopulation SignedCertificates
open scoped Classical

variable {f : ℤ[X]} {x d : ℕ}

def acceptedTrials (x d : ℕ) (roots : ℕ → List (Probe f)) :=
  (trials x d).filter (fun s => (proposal roots s).isSome)

theorem proposal_sound (roots : ℕ → List (Probe f))
    (primeLabel : ∀ q z, z ∈ roots q → z.p = q) {s : ℕ × Fin d} (hs : s ∈ trials x d)
    {z : Probe f} (hz : proposal roots s = some z) :
    z.p ∈ Ioc (x/2) x ∧ z ∈ roots z.p := by
  have pr : s.1.Prime := by
    by_contra hn
    simp [proposal, hn] at hz
  have hget : (roots s.1)[s.2.val]? = some z := by simpa only [proposal, if_pos pr] using hz
  have hm := List.mem_of_getElem? hget
  have eq := primeLabel s.1 z hm
  rw [eq]
  exact ⟨(mem_product.mp hs).1, hm⟩

theorem accepted_counts (S : Finset (Probe f)) (roots : ℕ → List (Probe f))
    (exactList : ∀ z, z ∈ S ↔ z.p ∈ Ioc (x/2) x ∧ z ∈ roots z.p)
    (bound : ∀ q, (roots q).length ≤ d) (unique : ∀ q, (roots q).Nodup)
    (primeLabel : ∀ q z, z ∈ roots q → z.p = q) :
    (acceptedTrials x d roots).card = S.card := by
  have image : ((acceptedTrials x d roots).image (proposal roots)) = S.image some := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, h⟩ := mem_image.mp hz
      have hs' := mem_filter.mp hs
      rw [h] at hs'
      cases z with
      | none => exact (by simpa using hs'.2 : False).elim
      | some p => exact mem_image.mpr ⟨p, (exactList p).mpr (proposal_sound roots primeLabel hs'.1 h), rfl⟩
    · intro hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      obtain ⟨band, rootMem⟩ := (exactList p).mp hp
      obtain ⟨s, hs, eq⟩ := trial_of_probe roots bound p band rootMem
      exact mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, by rw [eq]; rfl⟩, eq⟩
  have inj : Set.InjOn (proposal roots) (↑(acceptedTrials x d roots) : Set (ℕ × Fin d)) := by
    intro s hs t _ eq
    have hs' := (mem_filter.mp (show s ∈ (trials x d).filter
      (fun s => (proposal roots s).isSome) from mem_coe.mp hs)).2
    cases run : proposal roots s with
    | none => simp [run] at hs'
    | some z => exact proposal_unique roots unique primeLabel run (eq.symm.trans run)
  have c := congrArg Finset.card image
  rwa [card_image_of_injOn inj, card_image_of_injective _ (Option.some_injective _)] at c

theorem acceptance_and_conditional (S : Finset (Probe f)) (roots : ℕ → List (Probe f))
    (exactList : ∀ z, z ∈ S ↔ z.p ∈ Ioc (x/2) x ∧ z ∈ roots z.p)
    (bound : ∀ q, (roots q).length ≤ d) (unique : ∀ q, (roots q).Nodup)
    (primeLabel : ∀ q z, z ∈ roots q → z.p = q) :
    ((acceptedTrials x d roots).card : ℚ) / (trials x d).card =
      (S.card : ℚ) / ((x-x/2)*d : ℕ) ∧
    ∀ z ∈ S,
      (((trials x d).filter (fun s => proposal roots s = some z)).card : ℚ) /
        (acceptedTrials x d roots).card = 1/(S.card : ℚ) := by
  have cnt := accepted_counts S roots exactList bound unique primeLabel
  refine ⟨by rw [cnt, trial_count], ?_⟩
  intro z hz
  obtain ⟨band, rootMem⟩ := (exactList z).mp hz
  rw [eligible_mass roots bound unique primeLabel z band rootMem, cnt, Nat.cast_one]

end ProbeSamplerWeights

#print axioms ProbeSamplerWeights.acceptance_and_conditional
