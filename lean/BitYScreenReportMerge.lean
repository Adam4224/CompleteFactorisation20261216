module

public import BitYScreenReportEmit

@[expose] public section

/-! The fast gate reads the suffix returned by the genus prefix.
The stamped intermediate result is re-extracted at the target
cutoff. No additional trial is needed for that final extraction. -/
noncomputable section
namespace BitYScreenReport
open BitXCode BitYCost BitYPre
open BitYPrivate hiding RReport
open BitYPublic (RRead)
open BitYSource (RReport read reportInput ReportFee ReportSpec reportScale reportWidth ReportPrice)
open BitYScreen (Cheap cheap_merged)
open SmallPart (Tree extract)
open BitCantorPaidTreeBound (potential)
open BitPrivateReportInput (rational combined emit)
open FifthPrintedGateWiring (Report)
open LatePrivateReports (neutral stamp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
variable {N base target a L W G F : ℕ} {bits : List Bool} {ρ x y z : T} {i j k : ℕ}
open FastEllipticMergedReport (mergeTree residualPositive)
open SmallFactorStreamedTrials (transform thenRead)
open BitScreenArithmeticNativeGate (withGenus)
open BitCantorBudgetedTrial (execute)

theorem after_gate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N base target L : ℕ) (pos : 0<a) (bits : List Bool) :
    let g := genusPrefix rh grh base L N pos
    let result := gateCombined rh grh N base target L 0 pos (g bits)
    ∃ v, Within merged (.pair (reportTape result) (.pair merged (num target))) v (projectFee a) ∧
      RRead RReport
        (transform (withGenus rh grh NativeLiteralPrimeTest.test N L base target L g)
          (emit target) bits) v := by
  intro g
  dsimp only
  unfold withGenus transform thenRead
  cases eq : g bits with
  | none =>
    exact ⟨_,(Within.no Within.arg Within.literal).mono (by unfold projectFee; omega),rfl⟩
  | some p =>
    obtain ⟨u,w⟩ := p
    simp only [gateCombined,fastTail]
    cases e : BitScreenArithmeticGate.walkInput rh grh NativeLiteralPrimeTest.test L target L N
        (extract base u).2 (residualPositive base u) w with
    | none =>
      exact ⟨_,(Within.no Within.arg Within.literal).mono (by unfold projectFee; omega),rfl⟩
    | some result =>
      obtain ⟨t,z⟩ := result
      have reached := fast_reached rh grh NativeLiteralPrimeTest.test L target L N _ _ _ _ _ e
      obtain ⟨cheap,h⟩ := cheap_merged base u reached
      exact merged_run pos target N z cheap h

theorem after_simple (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N target L : ℕ) (pos : 0<a) (bits : List Bool) :
    let g := genusPrefix rh grh target L N pos
    ∃ v, Within simple (.pair (treeTape (g bits)) (.pair simple (num target))) v (projectFee a) ∧
      RRead RReport (transform g (emit target) bits) v := by
  intro g
  have h := simple_run (g bits)
    (fun t w e => genus_reached rh grh execute target L N _ pos bits t w e) target
  unfold transform thenRead
  cases eq : g bits with
  | none => rw [eq] at h; exact h
  | some p => obtain ⟨_,_⟩ := p; rw [eq] at h; exact h

end BitYScreenReport
#print axioms BitYScreenReport.after_gate
