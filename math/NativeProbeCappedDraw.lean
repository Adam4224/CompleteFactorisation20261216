module

public import NativeProbeStoppedLaw
public import NativeProbeRejectionTable
public import NativeProbePrintedBudget

@[expose] public section

/-! Astra 6.2. Capped prime/root-index execution with a returned value in
the actual finite population. Equal successful output masses and the cap
failure price hold together on the same raw addressed tape. -/
noncomputable section
namespace NativeProbeCappedDraw

open NativeProbeFirstSuccess NativeProbeStoppedLaw NativeProbeProposalPopulation
open NativeProbeFiniteCoupling NativeProbeRejectionTable PrivateVirtualUniform SignedCertificates Polynomial Finset ProbeSamplerWeights
open scoped Classical BigOperators
set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

theorem successful_address {A B : Type*} (trial : A→Option B) (m : ℕ) (t : Fin m→A) {y : B}
    (h : run trial m t=some y) : ∃ i : Fin m, trial (t i)=some y := by
  induction m with
  | zero => simp [run] at h
  | succ m ih =>
    cases h₀ : trial (t 0) with
    | none =>
      have ret : run trial m (fun i=>t i.succ)=some y := by simpa only [run,h₀] using h
      obtain ⟨i,hi⟩ := ih (fun i=>t i.succ) ret
      exact ⟨i.succ,hi⟩
    | some q => exact ⟨0,by simpa only [run,h₀] using h⟩

def tag {S : Type*} (ok : S→Prop) (a : Option S) (safe : ∀y,a=some y → ok y) :
    Option {s : S // ok s} :=
  match a with
  | none => none
  | some s => some ⟨s,safe s rfl⟩

@[simp] theorem tag_none {S : Type*} (ok : S→Prop) (a : Option S) (safe : ∀y,a=some y → ok y) :
    tag ok a safe=none ↔ a=none := by cases a <;> simp [tag]

@[simp] theorem tag_some {S : Type*} (ok : S→Prop) (a : Option S) (safe : ∀y,a=some y → ok y)
    (s : {s : S // ok s}) : tag ok a safe=some s ↔ a=some s.val := by
  cases a <;> simp [tag,Subtype.ext_iff]

variable {f : ℤ[X]} (roots : ℕ→List (Probe f)) (x d cap : ℕ)

abbrev Population := ↥(population roots x d)
abbrev Tape := Fin cap→Raw x d

def draw (t : Tape x d cap) : Option (Population roots x d) := by
  let out := run (trial roots x d) cap t
  refine tag (fun q=>q∈population roots x d) out ?_
  intro q h
  obtain ⟨i,hi⟩ := successful_address (trial roots x d) cap t h
  exact (mem roots x d).mpr ⟨(t i).val,(t i).property,hi⟩

theorem draw_sound (t : Tape x d cap) (q : Population roots x d) :
    draw roots x d cap t=some q ↔ run (trial roots x d) cap t=some q.val :=
  tag_some _ _ _ _

theorem draw_fail (t : Tape x d cap) :
    draw roots x d cap t=none ↔ run (trial roots x d) cap t=none :=
  tag_none _ _ _

theorem draw_point (hx : 0<x) (hd : 0<d)
    (bound : ∀ p, (roots p).length≤d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q,q∈roots p→q.p=p)
    (q q' : Population roots x d) :
    prob (fun t : Tape x d cap=>draw roots x d cap t=some q)
      = prob (fun t : Tape x d cap=>draw roots x d cap t=some q') := by
  letI : Nonempty (Raw x d) := raw_nonempty x d hx hd
  simp_rw [show (fun t : Tape x d cap=>draw roots x d cap t=some q) =
    (fun t => run (trial roots x d) cap t=some q.val) from funext (fun t=>propext (draw_sound roots x d cap t q)),
    show (fun t : Tape x d cap=>draw roots x d cap t=some q') =
    (fun t => run (trial roots x d) cap t=some q'.val) from funext (fun t=>propext (draw_sound roots x d cap t q'))]
  exact stopped_equal roots x d hx hd bound unique labels cap q.val q'.val q.property q'.property

theorem draw_exhaustion (hx : 0<x) (hd : 0<d) :
    prob (fun t : Tape x d cap=>draw roots x d cap t=none) =
       (1-((acceptedTrials x d roots).card:ℝ)/(ProbePopulation.trials x d).card)^cap := by
  exact (sameProb _ _ _ _ (draw_fail roots x d cap)).trans (stopped_exhaustion roots x d hx hd cap)

open ProbeSamplerWeights NativeProbePrintedBudget

theorem printed_cap (hx : 0<x) (hd : 0<d) (nb T k : ℕ) (hT : 0<T)
    (accept : 15/(32*(d:ℝ)*(d.factorial:ℝ)*(T:ℝ)^8) ≤
      ((acceptedTrials x d roots).card:ℝ)/(ProbePopulation.trials x d).card) :
    prob (fun t : Tape x d (proposalCap nb d T k)=>
      draw roots x d (proposalCap nb d T k) t=none)
      ≤ Real.exp (-(15/32)*(nb:ℝ)^2) := by
  letI : Nonempty (Raw x d) := raw_nonempty x d hx hd
  have live : 0<((ProbePopulation.trials x d).card:ℝ) := by
    rw [←Fintype.card_coe]
    exact_mod_cast (Fintype.card_pos (α:=Raw x d))
  have pu : ((acceptedTrials x d roots).card:ℝ)/(ProbePopulation.trials x d).card≤1 := by
    apply (div_le_iff₀ live).mpr
    rw [one_mul]
    exact_mod_cast (Finset.card_filter_le _ _)
  exact (draw_exhaustion roots x d _ hx hd).trans_le (exhaustion_bound nb d T k hd hT pu accept)

theorem accepted_live (hx : 0<x) (hd : 0<d)
    (bound : ∀ p, (roots p).length≤d) (unique : ∀ p, (roots p).Nodup)
    (labels : ∀ p q,q∈roots p→q.p=p)
    (accept : 0<((acceptedTrials x d roots).card:ℝ)/(ProbePopulation.trials x d).card) :
    Nonempty (Population roots x d) := by
  letI : Nonempty (Raw x d) := raw_nonempty x d hx hd
  have hp : 0<((ProbePopulation.trials x d).card:ℝ) := by
    rw [←Fintype.card_coe]
    exact_mod_cast (Fintype.card_pos (α:=Raw x d))
  have ac : 0<(acceptedTrials x d roots).card := by
    have pos := (lt_div_iff₀ hp).mp accept
    rw [zero_mul] at pos
    exact_mod_cast pos
  rw [accepted_card roots x d bound unique labels] at ac
  exact (card_pos.mp ac).to_subtype

end NativeProbeCappedDraw
