module

public import BitYPublicPlanAdapter
public import BitYSparseAuxSchedule

@[expose] public section

/-! Pure schedule constants computed uniformly from the precision
index. The price may depend on that index but never on N. -/
def BitTape.Packing.Scale.constants (k : ℕ) :=
  (BitYSparse.auxScale k,(BitAuxiliaryNumberSchedule.table k).length)

set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
run_meta do YCompile.certify [``BitTape.Packing.Scale.constants]

noncomputable section
namespace BitTape.Packing.Scale
open BitXCode BitYCost

theorem template : ∃ f : T, ∀ k, ∃ i, Call f (num k)
    (.pair (num (BitYSparse.auxScale k)) (num (BitAuxiliaryNumberSchedule.table k).length)) i := by
  obtain ⟨v,_,h⟩ := YPrograms.correct.BitTape.Packing.Scale.constants .nil
  refine ⟨v,fun k => ?_⟩
  obtain ⟨_,e,_,_,rfl,rfl,rfl⟩ := h k _ rfl
  exact BitYPublic.app_call e

def code := Classical.choose template
def fee (k : ℕ) := Classical.choose (Classical.choose_spec template k)
theorem run (k : ℕ) : Call code (num k)
    (.pair (num (BitYSparse.auxScale k)) (num (BitAuxiliaryNumberSchedule.table k).length)) (fee k) :=
  Classical.choose_spec (Classical.choose_spec template k)

end BitTape.Packing.Scale
#print axioms BitTape.Packing.Scale.run
