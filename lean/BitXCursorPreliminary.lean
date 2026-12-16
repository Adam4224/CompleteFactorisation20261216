module

public import BitXCursorCore
public import BitDirectJoinedPaidAttempt

@[expose] public section

namespace BitXCursor

open FairStoppedSuffix FairStoppedSuffix.Reader

theorem pre_reader_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0 < N) :
    (PrintedSmallFactorCursor.reader rh grh N pos).read = BitDirectJoinedPaidAttempt.pre rh grh N pos :=
  (PrintedSmallFactorCursor.reader_eq rh grh N pos).trans
    ((PrintedSmallFactorNativeStages.actual rh grh N pos).symm.trans
      (BitDirectJoinedPaidAttempt.pre_eq rh grh N pos).symm)

/-- The preliminary prefix suffices on its own, even when the replacement
    suffix is empty. -/
theorem pre_prefix (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0 < N)
    {w tail : List Bool} {a : Option (SmallFactorBranch.Divisor N)}
    (h : BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (a,tail)) :
    ∃ used, w = used ++ tail ∧ used.length ≤ PrintedSmallFactorPreliminary.wordBits N ∧
      ∀ rest : List Bool, BitDirectJoinedPaidAttempt.pre rh grh N pos (used ++ rest) = some (a,rest) := by
  let r := PrintedSmallFactorCursor.reader rh grh N pos
  have equal : r.read = BitDirectJoinedPaidAttempt.pre rh grh N pos := pre_reader_eq rh grh N pos
  obtain ⟨used,split,count,stop⟩ := read_prefix r ((congrFun equal w).trans h)
  refine ⟨used,split,count.trans (PrintedSmallFactorCursor.depth rh grh N pos),fun rest => ?_⟩
  rw [← equal]
  exact BoundedNativeWord.read_append r used [] a stop rest

theorem pre_total (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0 < N)
    (w : List Bool) (room : PrintedSmallFactorPreliminary.wordBits N ≤ w.length) :
    ∃ a tail, BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (a,tail) := by
  rw [← pre_reader_eq]
  exact SmallFactorStreamedGuarantee.reads _ w ((PrintedSmallFactorCursor.depth rh grh N pos).trans room)

/-- A preliminary divisor bypasses every rough continuation, regardless of
    the support of its setup. -/
theorem pre_divisor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (pos : 0 < N)
    {w tail : List Bool} {d : SmallFactorBranch.Divisor N}
    (h : BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (some d,tail)) :
    ∃ used, w = used ++ tail ∧ used.length ≤ PrintedSmallFactorPreliminary.wordBits N ∧
      ∀ (rest : List Bool) (rough : Input (Option (BitSeededFactor.Hit N))),
        ((BitDirectJoinedPaidAttempt.pre rh grh N pos (used ++ rest)).bind fun (a,last) =>
          match a with
          | some hit => some (some hit,last)
          | none => rough last) = some (some d,rest) := by
  obtain ⟨used,split,count,replay⟩ := pre_prefix rh grh N pos h
  exact ⟨used,split,count,fun rest _ => by rw [replay rest]; rfl⟩

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.pre_divisor
