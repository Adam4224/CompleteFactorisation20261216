module

public import BitYReconstructRowsBinder
public import BitYReconstructRecoverPrice
public import BitYReconstructFields

@[expose] public section

/-! The fixed archive implementation realizes the full source relation,
including unreached inputs required by the compiler's rule. -/
noncomputable section
namespace BitYReconstruct.Rows
open BitXCode BitYReconstruct
open BitYReconstructArchive (width)
open BitPublicBackendClock (runRows keyWidths)
open BitPublicRationalReserve (exponentMass)
open LiteralArchiveSquare (itinerary)

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

noncomputable def answer : T := .pair (answerBody recoverCode) .nil

noncomputable def fallback : T := XPrograms.code.BitPublicBackendClock.runRows

noncomputable def runRowsCode : T := mounted fallback answer

theorem prepare : Prepared answer := by
  classical
  intro n raw k A ar F ids x f y big ha hi hf
  obtain ⟨C,ready⟩ := BitYFlag.ready hf
  let volume := fun r : ar.Row => BitYSparse.volume (ar.record r)
  let xs := entries ar ids
  let W := width ar+Finset.univ.sup volume+keyWidths xs+(exponentMass xs).size
  let B := W+k.size+(runRows A ar F ids).2.size
  obtain ⟨U, fields⟩ := Field.finite_fields recover_paid big ha hi ready A B (itinerary k) .nil
  have volumes (r : ar.Row) : volume r≤Finset.univ.sup volume :=
    Finset.le_sup (Finset.mem_univ r)
  refine ⟨B,C,W,U,ready, ⟨?_,?_,?_,?_,?_,?_,?_⟩,fields⟩
  · dsimp only [W]
    omega
  · intro r
    have := volumes r
    dsimp only [volume,W] at *
    omega
  all_goals dsimp only [B,W,xs]; omega

theorem run_rows_rule (ρ : T) :
    Realizes Rule (@runRows) runRowsCode ρ :=
  mounted_rule XPrograms.correct.BitPublicBackendClock.runRows prepare ρ

end BitYReconstruct.Rows
end
#print axioms BitYReconstruct.Rows.run_rows_rule
