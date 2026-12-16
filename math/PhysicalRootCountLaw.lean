module

public import PhysicalCrtGuardTransfer
public import MainCommonPrintedBase

@[expose] public section

/-! Astra 6.2. Exact change of coordinates for the physical CRT root,
and the decoded count on the fair coefficient tape. -/
noncomputable section
namespace PhysicalRootCountLaw
open Finset Real OriginalFieldLaw PhysicalFiniteSampler OriginalFiniteCoefficientLaw
open OriginalSignedRootTape PhysicalAcceptedMoments CompatibleFiniteRoots
open FifthWindowCase FifthIncoming
open scoped Classical BigOperators

theorem mean {ι : Type*} [Fintype ι] {d j σ : ℕ} (g : System ι d) (sp : 0<σ) (jp : 0<j)
    (pos : 0<finiteMass j σ g.event) (F : (Fin d→ℤ)→ℝ) :
    (rootLaw g σ j sp jp).mean (fun xs=>F (decode d xs))=finiteMean j σ g.event F := by
  let C:=vectors σ j sp jp d
  let A:=accepts id g.event
  have joint (G : (Fin d→ℤ)→ℝ) :
      C.mean (keep A (fun xs=>G (decode d xs))) =
        DyadicCoefficientDraw.tape σ j d (DyadicSearchLaw.completed (g.event.indicator G)) := by
    rw [←OriginalFiniteCoefficientLaw.original σ j sp jp]
    apply C.congr
    intro xs _
    simp only [keep,A,accepts,id_eq,DyadicSearchLaw.completed]
    by_cases h : xs=VectorCoefficientLaw.listed (decode d xs)
    · rw [if_pos h]
      by_cases e : decode d xs∈g.event
      · rw [if_pos ⟨h,e⟩,Set.indicator_of_mem e]
      · rw [if_neg (fun h'=>e h'.2),Set.indicator_of_notMem e]
    · rw [if_neg (fun h'=>h h'.1),if_neg h]
  have mass : C.prob A=finiteMass j σ g.event:=joint (fun _=>1)
  have h:= (conditionalIntegral C A (fun xs=>F (decode d xs))).trans (joint F)
  unfold finiteMean
  rw [←h,←mass]
  exact (mul_div_cancel_left₀ _ (show C.prob A≠0 by rw [mass];exact pos.ne')).symm

end PhysicalRootCountLaw
#print axioms PhysicalRootCountLaw.mean
