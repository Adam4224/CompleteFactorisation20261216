module

public import ReachedInternalLiveDraft
public import BitScreenArithmeticNativeGate

@[expose] public section

/-! The main-source reports use the direct genus and combined cursors at
their supplied integer cutoffs. This includes out-of-range empty reports. -/
namespace BitPrivateReportInput

open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthPrintedGateWiring (Report TreeResult)
open SmallFactorStreamedTrials (Input ret transform)
open BitScreenArithmeticGenusPrefix (Trial ExactTrial)
set_option maxHeartbeats 900000

def emit {a : ℕ} (target : ℕ) (t : SmallPart.Tree a) : Report :=
  (⟨some t, none⟩ : TreeResult a).report target

def empty (a target : ℕ) : Report := (⟨none, none⟩ : TreeResult a).report target

def rational (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N target a : ℕ) : Input Report :=
  if h : 0 < a ∧ a ≤ N^3 then
    transform (BitScreenArithmeticGenusPrefix.run rh grh genus target N.size (N^3) a h.1) (emit target)
  else ret (empty a target)

theorem rational_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (N target a : ℕ) :
    rational rh grh genus N target a = (ReachedFloorTrialDraft.rational rh grh N target a).read := by
  by_cases h : 0 < a ∧ a ≤ N^3
  · simp only [rational, ReachedFloorTrialDraft.rational, dif_pos h,
      BitScreenArithmeticGenusPrefix.run_agrees rh grh genus law,
      SmallFactorStreamedTrials.read_bind, SmallFactorStreamedWalk.agrees]; rfl
  · simp only [rational, ReachedFloorTrialDraft.rational, dif_neg h]; rfl

def combined (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N base target a : ℕ) : Input Report :=
  if h : 0 < a ∧ a ≤ N^3 then
    transform (BitScreenArithmeticNativeGate.withGenus rh grh NativeLiteralPrimeTest.test
      (N^3) N.size base target N.size
      (BitScreenArithmeticGenusPrefix.run rh grh genus base N.size (N^3) a h.1)) (emit target)
  else ret (empty a target)

theorem combined_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (N base target a : ℕ) (ha : 0 < a ∧ a ≤ N^3) :
    combined rh grh genus N base target a =
      ((ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test
        (N^3) N.size base target N.size a ha.1).bind fun t => .done (emit target t)).read := by
  simp only [combined, dif_pos ha, BitScreenArithmeticGenusPrefix.run_agrees rh grh genus law,
    SmallFactorStreamedTrials.read_bind, BitScreenArithmeticGate.combined_agrees]; rfl

theorem top_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N : ℕ) (i : Fin 5) (a : ℕ) :
    combined rh grh genus N (LatePrivateCutoffs.base k N) (NativeLateMainSchedule.childCeiling k N i) a =
      (ReachedFloorTrialDraft.algebraic rh grh k N i a).read := by
  by_cases ha : 0 < a ∧ a ≤ N^3
  · simpa only [ReachedFloorTrialDraft.algebraic, dif_pos ha, emit] using
      combined_eq rh grh genus law N (LatePrivateCutoffs.base k N) (NativeLateMainSchedule.childCeiling k N i) a ha
  · simp only [combined, ReachedFloorTrialDraft.algebraic, dif_neg ha]; rfl

def internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N lower upper i : ℕ) (high : Bool) (a : ℕ) : Input Report :=
  if i ≤ upper then
    if high then combined rh grh genus N (2^lower) (2^i) a
    else rational rh grh genus N (2^i) a
  else ret (empty a (2^i))

theorem internal_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N i : ℕ) (high : Bool) (a : ℕ) :
    internal rh grh genus N (LateInternalGeometry.lower k N) (LateInternalGeometry.upper k N) i high a =
      (ReachedInternalLiveDraft.algebraic rh grh k N i high a).read := by
  by_cases hz : i ≤ LateInternalGeometry.upper k N
  · cases high with
    | false => simpa only [internal, ReachedInternalLiveDraft.algebraic, if_pos hz,
        Bool.false_eq_true, if_false] using rational_eq rh grh genus law N (2^i) a
    | true =>
      by_cases ha : 0 < a ∧ a ≤ N^3
      · simpa only [internal, ReachedInternalLiveDraft.algebraic, if_pos hz, if_true, dif_pos ha, emit] using
          combined_eq rh grh genus law N (2^LateInternalGeometry.lower k N) (2^i) a ha
      · simp only [internal, ReachedInternalLiveDraft.algebraic, if_pos hz, if_true,
          combined, dif_neg ha]; rfl
  · simp only [internal, ReachedInternalLiveDraft.algebraic, if_neg hz]; rfl

end BitPrivateReportInput

set_option linter.hashCommand false in
#print axioms BitPrivateReportInput.internal_eq
