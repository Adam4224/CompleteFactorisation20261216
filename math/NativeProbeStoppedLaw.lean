module

public import NativeProbeFirstSuccess

@[expose] public section

/-! Astra 6.2. The first-success scan of the actual prime/root-index trials.
Capped ideal rejection is exactly uniform over successful outputs. -/
noncomputable section
namespace NativeProbeStoppedLaw

open PrivateVirtualUniform NativeProbeFirstSuccess SignedCertificates Finset Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

variable {f : ℤ[X]} (roots : ℕ → List (Probe f)) (x d : ℕ)

abbrev Raw := ↥(ProbePopulation.trials x d)

def trial (s : Raw x d) : Option (Probe f) := ProbePopulation.proposal roots s.val

theorem raw_nonempty (hx : 0<x) (hd : 0<d) : Nonempty (Raw x d) := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨⟨(x,i),mem_product.mpr ⟨mem_Ioc.mpr ⟨?_,le_rfl⟩,mem_univ _⟩⟩⟩
  exact Nat.div_lt_self hx (by decide)

theorem raw_prob (test : ℕ×Fin d → Prop) [DecidablePred test] :
    prob (fun s : Raw x d => test s.val) =
      (((ProbePopulation.trials x d).filter test).card : ℝ)/(ProbePopulation.trials x d).card := by
  let e : Raw x d ↪ ℕ×Fin d := ⟨Subtype.val, Subtype.val_injective⟩
  have eq : ((univ : Finset (Raw x d)).filter (fun s => test s.val)).map e =
      (ProbePopulation.trials x d).filter test := by
    ext z
    rw [mem_map,mem_filter]
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s.property,(mem_filter.mp hs).2⟩
    · rintro ⟨hz,hy⟩
      exact ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  rw [prob_card,Fintype.card_coe,← eq,card_map]
  apply congrArg (fun z : ℝ => z/(ProbePopulation.trials x d).card)
  apply congrArg (fun S : Finset (Raw x d) => (S.card:ℝ))
  ext z
  simp only [mem_filter]

theorem raw_one (bound : ∀ p, (roots p).length≤d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q,q∈roots p→q.p=p)
    (q : Probe f) (mem : q∈NativeProbeProposalPopulation.population roots x d) :
    prob (fun s : Raw x d => trial roots x d s=some q) =
      1/((ProbePopulation.trials x d).card:ℝ) := by
  obtain ⟨band,root⟩ := (NativeProbeProposalPopulation.exact_population roots x d bound labels q).mp mem
  change prob (fun s : Raw x d => ProbePopulation.proposal roots s.val=some q) = _
  rw [raw_prob x d (fun s => ProbePopulation.proposal roots s=some q)]
  obtain ⟨s,hs,hq⟩ := ProbePopulation.trial_of_probe roots bound q band root
  have e : ((ProbePopulation.trials x d).filter (fun t=>ProbePopulation.proposal roots t=some q)) = {s} := by
    ext t
    rw [mem_filter,mem_singleton]
    exact ⟨fun ht=>ProbePopulation.proposal_unique roots unique labels ht.2 hq,fun eq=>eq.symm ▸ ⟨hs,hq⟩⟩
  have count : (((ProbePopulation.trials x d).filter (fun s => ProbePopulation.proposal roots s = some q)).card : ℝ) = 1 := by
    rw [e,card_singleton,Nat.cast_one]
  convert congrArg (fun a : ℝ => a / (ProbePopulation.trials x d).card) count using 2

theorem stopped_equal (hx : 0<x) (hd : 0<d)
    (bound : ∀ p, (roots p).length≤d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q,q∈roots p→q.p=p) (m : ℕ)
    (q q' : Probe f) (mem : q∈NativeProbeProposalPopulation.population roots x d)
    (mem' : q'∈NativeProbeProposalPopulation.population roots x d) :
    prob (fun t : Fin m→Raw x d => run (trial roots x d) m t=some q) =
      prob (fun t : Fin m→Raw x d => run (trial roots x d) m t=some q') := by
  letI : Nonempty (Raw x d) := raw_nonempty x d hx hd
  apply equal_return
  exact (raw_one roots x d bound unique labels q mem).trans (raw_one roots x d bound unique labels q' mem').symm

theorem raw_none (hx : 0<x) (hd : 0<d) :
    prob (fun s : Raw x d => trial roots x d s=none) =
      1-((ProbeSamplerWeights.acceptedTrials x d roots).card : ℝ)/(ProbePopulation.trials x d).card := by
  change prob (fun s : Raw x d => ProbePopulation.proposal roots s.val=none) = _
  rw [raw_prob x d (fun s => ProbePopulation.proposal roots s=none)]
  let raw := ProbePopulation.trials x d
  let pred (s : ℕ×Fin d) : Prop := (ProbePopulation.proposal roots s).isSome
  have e : (raw.filter (fun s=>ProbePopulation.proposal roots s=none)) = raw.filter (fun s=>¬pred s) := by
    ext s
    by_cases h : ProbePopulation.proposal roots s = none
    · simp [pred,h]
    · cases v : ProbePopulation.proposal roots s with
      | none => exact False.elim (h v)
      | some q => simp [pred,v]
  have mass := card_filter_add_card_filter_not (s:=raw) pred
  have exactRaw : 0 < (raw.card:ℝ) := by
    letI : Nonempty (Raw x d) := raw_nonempty x d hx hd
    have pos : 0 < Fintype.card (Raw x d) := Fintype.card_pos
    have exactPos : 0 < raw.card := by simpa only [Fintype.card_coe] using pos
    exact_mod_cast exactPos
  change ((raw.filter (fun s=>ProbePopulation.proposal roots s=none)).card:ℝ)/raw.card =
    1 - ((raw.filter pred).card:ℝ)/raw.card
  rw [e]
  have eq : ((raw.filter pred).card:ℝ)+((raw.filter (fun s=>¬pred s)).card:ℝ)=raw.card := by exact_mod_cast mass
  field_simp
  linarith only [eq]

theorem stopped_exhaustion (hx : 0<x) (hd : 0<d) (m : ℕ) :
    prob (fun t : Fin m→Raw x d => run (trial roots x d) m t=none) =
       (1-((ProbeSamplerWeights.acceptedTrials x d roots).card : ℝ)/(ProbePopulation.trials x d).card)^m := by
  letI : Nonempty (Raw x d) := raw_nonempty x d hx hd
  rw [NativeProbeFirstSuccess.exhaustion,raw_none roots x d hx hd]

end NativeProbeStoppedLaw
