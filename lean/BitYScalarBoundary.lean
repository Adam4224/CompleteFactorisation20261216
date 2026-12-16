module

public import BitYScalarContinue

@[expose] public section

/-! Reassociate the metered additions so the entire final scalar call
has the input of the counted continuation. Preserve both projections
of the source even when the comparison fails. -/
noncomputable section
namespace BitYScalar
open BitXCode BitYCost BitYPre
open BitXCode (index)
open PrivateChronological (Row)
open BitPublicFinalClock (finish compareRun foldRun)
open BitPublicModularClock (unitTicks)
open NativeMixedLedger (Archive Family)
open LiteralPublicFactorJoin (Factor)
open LiteralSelectedRows (absolute pickRows)
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
variable {N k raw : ℕ}

def settle [NeZero N] (A start prior : ℕ) (z : ZMod N)
    (is : List ℕ) (rows : List (ℕ×Row N)) : Option (Factor N) × ℕ :=
  let reached := foldRun A start is rows
  let paid := prior + reached.2
  match reached.1 with
  | none => (none,paid)
  | some r =>
    if r^2=z^2 then
      let c := compareRun A r z
      (c.1,paid+3*unitTicks A N+c.2)
    else (none,paid+3*unitTicks A N)

theorem settle_tree [NeZero N] (A start prior : ℕ) (z : ZMod N)
    (is : List ℕ) (rows : List (ℕ×Row N)) :
    finishTree (settle A start prior z is rows) = continueTree A start prior z is rows := by
  unfold settle finishTree continueTree
  dsimp only
  cases h : (foldRun A start is rows).1 with
  | none => rfl
  | some r =>
    by_cases eq : r^2=z^2
    · simp only [ite_eq_left eq,checkTree,compareTree,T.left]
    · simp only [ite_eq_right eq,checkTree,optionTree]

def complete {N raw k : ℕ} [NeZero N] (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (start : ℕ) (scalars : List (ℕ×Row N)) (payload : List (ℕ×ZMod 2)) : Option (Factor N) × ℕ :=
  let ids := pickRows archive payload
  let «public» := BitPublicBackendClock.runRows A archive F ids
  let rowCount := archive.privateRows.length+archive.pivotRows.length+1
  let first := 64*(A+1)*(rowCount+payload.length+1)
  match «public».1 with
  | .failed => (none,first+«public».2)
  | .factor d hd => (some ⟨d,hd⟩,first+«public».2)
  | .row z =>
    let privateIDs := absolute archive ids
    settle A start (first+«public».2+128*(A+1)*(ids.length+1)*(rowCount+1)) z privateIDs scalars

theorem complete_exact : @complete = @finish := by
  funext N raw k nz A ar F start xs p
  let _ := nz
  unfold complete finish
  dsimp only
  cases h : (BitPublicBackendClock.runRows A ar F (pickRows ar p)).1 with
  | failed => rfl
  | factor d hd => rfl
  | row z =>
    unfold settle
    dsimp only
    rw [Nat.add_right_comm _ (128*(A+1)*_ * _) (foldRun _ _ _ _).2]
    cases (foldRun A start (absolute ar (pickRows ar p)) xs).1 <;> rfl

end BitYScalar
#print axioms BitYScalar.complete_exact
#print axioms BitYScalar.settle_tree
