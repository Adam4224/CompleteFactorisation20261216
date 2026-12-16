module

public import BitXCursorExecution
public import BitXUncutPrefix

@[expose] public section

/-! The numerical answer of the prefix test is the value of its verified
divisor. Every admitted instruction and fair draw is retained in the path. -/
namespace BitXCursor

open BitEpochCostCutoff (Instruction)
open BitXStop (Path coins)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

variable {σ : Type}

def inspectNat (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    List Bool → Option (Option ℕ) :=
  fun w => (BitXUncut.inspect k N rh grh w).map (fun z => z.1.map Subtype.val)

theorem reference_path (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (big : 16 ≤ M N) (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ)
    {step : σ → Instruction σ ℕ} {entered : List Bool → σ → Prop}
    (body : Inspects step entered (inspectNat k N rh grh)) {s : σ} (start : entered [] s) :
    ∃ B : ℕ, ∀ w : List Bool, B ≤ w.length →
      ∃ a tail tr, BitDirectJoinedPaidAttempt.reference k N rh grh env pool C d w = some (a,tail) ∧
        Path step s tr (a.map Subtype.val) ∧ w = coins tr ++ tail ∧ (coins tr).length ≤ B := by
  obtain ⟨r,agree⟩ := reference_agrees k N rh grh env pool C d
  have exactInspect := BitXUncut.inspect_exact k N rh grh big env pool C d agree
  exact agreeing_path body agree (Option.map Subtype.val) (fun u => by rw [inspectNat,exactInspect]) start

/-- The actual prefix tester bypasses its padded rough branch on a
preliminary divisor, so the path uses no support premise. -/
theorem preliminary_inspected_path (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0 < N)
    {step : σ → Instruction σ ℕ} {entered : List Bool → σ → Prop}
    (body : Inspects step entered (inspectNat k N rh grh)) {s : σ} (start : entered [] s)
    {w tail : List Bool} {d : SmallFactorBranch.Divisor N}
    (seen : BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (some d,tail)) :
    ∃ tr, Path step s tr (some d.val) ∧ w = coins tr ++ tail ∧
      (coins tr).length ≤ PrintedSmallFactorPreliminary.wordBits N := by
  apply preliminary_path body rh grh pos Subtype.val start _ _ seen
  · intro p pending
    rw [BitDirectJoinedPaidAttempt.pre_eq] at pending
    rw [inspectNat,BitXUncut.inspect_pending k N rh grh pos pending]
    rfl
  · intro p a hit
    rw [BitDirectJoinedPaidAttempt.pre_eq] at hit
    rw [inspectNat,BitXUncut.inspect_preliminary k N rh grh pos hit]
    rfl

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.reference_path

set_option linter.hashCommand false in
#print axioms BitXCursor.preliminary_inspected_path
