module

public import BitTapeRetryMean

@[expose] public section

/-! Positive mass of each nonempty finite history promotes an
almost-sure safety implication to a statement about every halt. -/
noncomputable section
namespace BitTape
open MeasureTheory BitZFair
open scoped ENNReal

theorem Fair.Determined.positive {q : ℕ} {E : Set Stream} (d : Fair.Determined q E)
    (h : E.Nonempty) : law E≠0 := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨K,e⟩ := d.partition
  rw [e] at hw ⊢
  obtain ⟨j,hj,_⟩ := Set.mem_iUnion₂.mp hw
  have pos : 0<law.real (part j) := by rw [BitZFair.mass];positivity
  have sub : part j ⊆ ⋃ i ∈ K,part i := fun _ h => Set.mem_iUnion₂.mpr ⟨j,hj,h⟩
  intro zero
  have f := measure_mono (μ:=law) sub
  rw [zero,nonpos_iff_eq_zero] at f
  rw [measureReal_def,f,ENNReal.toReal_zero] at pos
  exact lt_irrefl _ pos

namespace Machine
variable {I Γ Q : Type} {M : Machine I Γ Q} {x y : State I Γ Q} {k : ℕ} {w : Stream}

theorem Halts.universal {P : State I Γ Q → Prop} (h : M.Halts w x y k)
    (ae : ∀ᵐ v ∂law,∃ z n, M.Halts v x z n ∧ P z) : P y := by
  obtain ⟨a,_,hit⟩ := (M.halts_iff x).mp h
  have pos := (M.hit_determined x a y.cursor {y}).positive ⟨w,hit⟩
  obtain ⟨v,i,z,n,r,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos (ae_restrict_of_ae ae)
  obtain ⟨b,_,j⟩ := (M.halts_iff x).mp r
  have e := (M.hit_unique x i j).1
  subst b
  have s : M.after x a v=y := i.2.2.2
  have t : M.after x a v=z := j.2.2.2
  rwa [s.symm.trans t]

theorem Halts.duration {U : Machine I Cell Q} {s t : State I Cell Q}
    (h : U.Halts w s t k) : U.elapsed s w≤k := by
  obtain ⟨a,le,hit⟩ := (U.halts_iff s).mp h
  rw [U.elapsed_eq s hit.1 hit.2.1]
  exact Nat.cast_le.mpr le

end Machine
end BitTape
#print axioms BitTape.Machine.Halts.universal
