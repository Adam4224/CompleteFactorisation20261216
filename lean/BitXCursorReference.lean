module

public import BitXCursorPreliminary
public import BitXCursorSetup

@[expose] public section

/-! Finite-word comparison for the full reference. The guard and the
preliminary-divisor branch finish without calling the rough reader. -/
noncomputable section
namespace BitXCursor

open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

theorem rough_reference_true (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ)
    (yes : BitPublicAttempt.guard k N = true) :
    BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d =
      (let ready := BitPublicAttempt.guard_iff.mp yes
       letI := ready.neZero
       BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
         (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready)
         ready.2.1 ready.positiveBits env pool ready.widths rh grh C d) := by
  funext w
  rw [BitDirectJoinedPaidAttempt.rough_reference,dite_eq_left yes]

theorem rough_reference_false (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ)
    (no : BitPublicAttempt.guard k N ≠ true) :
    BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d =
      fun w => some (none,w) := by
  funext w
  rw [BitDirectJoinedPaidAttempt.rough_reference,dite_eq_right no]

def afterPre {N : ℕ} (rough : Input (Option (BitSeededFactor.Hit N))) :
    Option (SmallFactorBranch.Divisor N) → Input (Option (BitSeededFactor.Hit N))
  | some hit => fun w => some (some hit,w)
  | none => rough

theorem reference_pos (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ) (pos : 0 < N) :
    BitDirectJoinedPaidAttempt.reference k N rh grh env pool C d =
      fun w => (PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind fun (a,tail) =>
        afterPre (BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d) a tail := by
  funext w
  rw [BitDirectJoinedPaidAttempt.reference,dite_eq_left pos]
  cases PrintedSmallFactorNativeStages.readInput rh grh N pos w with
  | none => rfl
  | some hit =>
    obtain ⟨a,tail⟩ := hit
    cases a <;> rfl

theorem reference_zero (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ) (not_pos : ¬0 < N) :
    BitDirectJoinedPaidAttempt.reference k N rh grh env pool C d = fun w => some (none,w) := by
  funext w
  rw [BitDirectJoinedPaidAttempt.reference,dite_eq_right not_pos]

theorem rough_agrees (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ) :
    ∃ r : Reader (Option (BitSeededFactor.Hit N)),
      Agrees r (BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d) := by
  by_cases yes : BitPublicAttempt.guard k N = true
  · let ready := BitPublicAttempt.guard_iff.mp yes
    let _ := ready.neZero
    obtain ⟨r,h⟩ := seeded_agrees NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
      (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready)
      ready.2.1 ready.positiveBits env pool ready.widths rh grh C d
    exact ⟨r,by simpa only [rough_reference_true k N rh grh env pool C d yes] using h⟩
  · exact ⟨.done none,by simpa only [rough_reference_false k N rh grh env pool C d yes] using
      (done (none : Option (BitSeededFactor.Hit N)))⟩

theorem reference_agrees (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ) :
    ∃ r : Reader (Option (BitSeededFactor.Hit N)),
      Agrees r (BitDirectJoinedPaidAttempt.reference k N rh grh env pool C d) := by
  by_cases pos : 0 < N
  · obtain ⟨rough,hr⟩ := rough_agrees k N rh grh env pool C d
    let next (a : Option (SmallFactorBranch.Divisor N)) : Reader (Option (BitSeededFactor.Hit N)) :=
      match a with
      | none => rough
      | some hit => .done (some hit)
    have preliminary :=
      (PrintedSmallFactorCursor.reader_eq rh grh N pos).trans
        (PrintedSmallFactorNativeStages.actual rh grh N pos).symm
    have next_agrees (a : Option (SmallFactorBranch.Divisor N)) :
        Agrees (next a) (afterPre (BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d) a) := by
      cases a with
      | none => exact hr
      | some hit => exact done (some hit)
    refine ⟨(PrintedSmallFactorCursor.reader rh grh N pos).bind next,?_⟩
    rw [reference_pos k N rh grh env pool C d pos]
    exact bind (of_eq preliminary) next_agrees
  · exact ⟨.done none,by simpa only [reference_zero k N rh grh env pool C d pos] using
      (done (none : Option (BitSeededFactor.Hit N)))⟩

theorem reference_stable (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ) :
    let ref := BitDirectJoinedPaidAttempt.reference k N rh grh env pool C d
    ∃ B : ℕ, ∀ w : List Bool, B ≤ w.length →
      ∃ a tail used, ref w = some (a,tail) ∧ w = used ++ tail ∧ used.length ≤ B ∧
        ∀ rest : List Bool, B ≤ (used ++ rest).length → ref (used ++ rest) = some (a,rest) := by
  obtain ⟨r,hr⟩ := reference_agrees k N rh grh env pool C d
  obtain ⟨B,h⟩ := stable hr
  refine ⟨B,fun w room => ?_⟩
  obtain ⟨a,tail,used,same,split,count,_,replay⟩ := h w room
  exact ⟨a,tail,used,same,split,count,replay⟩

theorem rough_stable (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ) :
    let ref := BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d
    ∃ B : ℕ, ∀ w : List Bool, B ≤ w.length →
      ∃ a tail used, ref w = some (a,tail) ∧ w = used ++ tail ∧ used.length ≤ B ∧
        ∀ rest : List Bool, B ≤ (used ++ rest).length → ref (used ++ rest) = some (a,rest) := by
  obtain ⟨r,hr⟩ := rough_agrees k N rh grh env pool C d
  obtain ⟨B,h⟩ := stable hr
  refine ⟨B,fun w room => ?_⟩
  obtain ⟨a,tail,used,same,split,count,_,replay⟩ := h w room
  exact ⟨a,tail,used,same,split,count,replay⟩

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.reference_stable
