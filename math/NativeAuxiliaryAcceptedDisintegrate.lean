module

public import NativeAuxiliaryAcceptedTransfer

@[expose] public section

/-! Astra 6.2. Disintegrate the actual accepted rational/root/tape law.
The survivor rate multiplies each original rooted rational weight. -/
noncomputable section
namespace NativeAuxiliaryAcceptedDisintegrate

open Real Finset FiniteExpectation OriginalFieldLaw
open AuxiliaryTaggedEnergy AuxiliaryOriginalMoment NativeAuxiliaryAcceptedMeasure NativeAuxiliaryAcceptedTransfer
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

variable {Ω : Type*} {q M : ℕ} [NeZero q] (E : Experiment Ω q M)

theorem lawMean (a0 : 0<fraction E) (F : Joint (q:=q) Ω→ℝ) :
    (law E).mean F = (avg q M (fun Q t=>E.w Q t*(E.localLaw ⟨Q,t⟩).prob (E.A ⟨Q,t⟩)*
      (onFibre E ⟨Q,t⟩).mean (fun x=>F ⟨⟨Q,t⟩,x⟩))/avg q M E.w)/fraction E := by
  apply (eq_div_iff a0.ne').mpr
  rw [mul_comm]
  change (original E).prob (guard E)*(conditioned (original E) (guard E)).mean F=_
  rw [conditionalIntegral,meanFormula]
  congr 1
  apply le_antisymm <;> apply avgMono <;> intro Q _ t _ <;>
    simp only [mul_assoc,onFibre,conditionalIntegral] <;> exact le_rfl

theorem probability (a0 : 0<fraction E) (T : Joint (q:=q) Ω→Prop) :
    (law E).prob T = (avg q M (fun Q t=>E.w Q t*(E.localLaw ⟨Q,t⟩).prob (E.A ⟨Q,t⟩)*
      (onFibre E ⟨Q,t⟩).prob (fun x=>T ⟨⟨Q,t⟩,x⟩))/avg q M E.w)/fraction E :=
  lawMean E a0 _

theorem support (a0 : 0<fraction E) (x : Joint (q:=q) Ω) (hx : x∈(law E).support) :
    x.1.1∈FifthIncoming.fieldPrimes M ∧ x.1.2∈labels q M x.1.1 ∧ guard E x := by
  unfold law conditioned at hx
  have a0' : 0<(original E).prob (guard E) := a0
  rw [dif_pos a0'] at hx
  have hs := mem_filter.mp (show x∈(original E).support.filter (guard E) from hx)
  have inner := (mem_sigma.mp hs.1).1
  exact ⟨(mem_sigma.mp inner).1,(mem_sigma.mp inner).2,hs.2⟩

end NativeAuxiliaryAcceptedDisintegrate
