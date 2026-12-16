module

public import BitPublicBackendClock

@[expose] public section

/-! Astra 6.2. Preserve the reached chronological scalar join and the
verified final gcd, charging the two stopped branches in their actual order. -/
namespace BitPublicFinalClock

open MainInternalChildLoop (Outcome)
open BitPublicOrderClock (Run)
open BitPublicModularClock (unitTicks natPowerRun natPower_value)
open LiteralPublicFactorJoin (Factor)
open NativeMixedLedger NativeObservedArchive
open LiteralSelectedRows (absolute pickRows)

set_option maxHeartbeats 6800000
set_option maxRecDepth 23000

def selectRun {X : Type} (A : ℕ) : List ℕ→List (ℕ×X)→Run (Option (List (ℕ×X)))
  | [],_ => (some [],A+1)
  | _::_,[] => (none,A+1)
  | i::is,(j,x)::xs =>
    let ticks := 32*(A+1)*(i.size+j.size+1)
    if j=i then
      let next := selectRun A is xs
      (next.1.map ((j,x)::·),ticks+next.2)
    else if j< i then
      let next := selectRun A (i::is) xs
      (next.1,ticks+next.2)
    else (none,ticks)

theorem select_value {X : Type} (A : ℕ) (ids : List ℕ) (rows : List (ℕ×X)) :
    (selectRun A ids rows).1=PrivateChronologicalScalars.select ids rows := by
  induction rows generalizing ids with
  | nil => cases ids <;> rfl
  | cons pair xs ih =>
    obtain ⟨j,x⟩ := pair
    cases ids with
    | nil => rfl
    | cons i is =>
      by_cases h : j=i
      · simp only [selectRun,PrivateChronologicalScalars.select,if_pos h,ih]
      · by_cases z : j< i
        · simp only [selectRun,PrivateChronologicalScalars.select,if_neg h,if_pos z,ih]
        · simp only [selectRun,PrivateChronologicalScalars.select,if_neg h,if_neg z]

def foldRun {N : ℕ} (A start : ℕ) (ids : List ℕ) (rows : List (ℕ×PrivateChronological.Row N)) :
    Run (Option (ZMod N)) :=
  let actual := selectRun A ids rows
  match actual.1 with
  | none => (none,actual.2)
  | some picked =>
    let power := natPowerRun A (start:ZMod N) (ids.length/2)
    let z := (picked.map (fun p=>p.2.scalar)).prod
    (some (power.1*z),actual.2+power.2+(picked.length+ids.length+2)*unitTicks A N)

theorem fold_value {N : ℕ} (A start : ℕ) (ids : List ℕ) (rows : List (ℕ×PrivateChronological.Row N)) :
    (foldRun A start ids rows).1=PrivateChronologicalScalars.scalarFold start ids rows := by
  simp only [foldRun,PrivateChronologicalScalars.scalarFold,select_value,natPower_value]
  cases PrivateChronologicalScalars.select ids rows <;> rfl

def compareRun {N : ℕ} [NeZero N] (A : ℕ) (r z : ZMod N) : Run (Option (Factor N)) :=
  let g := NativePrimeInstructionClock.gcdMeter (r-z).val N
  (PublicCanonicalFactor.check g.1,(g.2+6)*unitTicks A N)

theorem compare_value {N : ℕ} [NeZero N] (A : ℕ) (r z : ZMod N) :
    (compareRun A r z).1=PublicCanonicalFactor.compare r z := by
  simp only [compareRun,PublicCanonicalFactor.compare,PublicCanonicalFactor.diff,
    NativePrimeInstructionClock.gcd_value]

def finish {N raw k : ℕ} [NeZero N] (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (start : ℕ) (scalars : List (ℕ×PrivateChronological.Row N)) (payload : List (ℕ×ZMod 2)) :
    Run (Option (Factor N)) :=
  let ids := pickRows archive payload
  let «public» := BitPublicBackendClock.runRows A archive F ids
  let rowCount := archive.privateRows.length+archive.pivotRows.length+1
  let first := 64*(A+1)*(rowCount+payload.length+1)
  match «public».1 with
  | .failed => (none,first+«public».2)
  | .factor d hd => (some ⟨d,hd⟩,first+«public».2)
  | .row z =>
    let privateIDs := absolute archive ids
    let reached := foldRun A start privateIDs scalars
    let selection := 128*(A+1)*(ids.length+1)*(rowCount+1)
    let paid := first+«public».2+reached.2+selection
    match reached.1 with
    | none => (none,paid)
    | some r =>
      if r^2=z^2 then
        let comparison := compareRun A r z
        (comparison.1,paid+3*unitTicks A N+comparison.2)
      else (none,paid+3*unitTicks A N)

theorem finish_value {N raw k : ℕ} [NeZero N] (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (start : ℕ) (scalars : List (ℕ×PrivateChronological.Row N)) (payload : List (ℕ×ZMod 2)) :
    (finish A archive F start scalars payload).1=
      LiteralCompletedBackend.continuePayload archive F start scalars payload := by
  have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [finish,LiteralCompletedBackend.continuePayload,LiteralPublicFactorJoin.finish,
    BitPublicBackendClock.runRows_value _ hN,fold_value,compare_value]
  cases LiteralArchiveSquare.runRows archive F (pickRows archive payload) with
  | failed => rfl
  | factor d hd => rfl
  | row z =>
    cases PrivateChronologicalScalars.scalarFold start (absolute archive (pickRows archive payload)) scalars with
    | none => rfl
    | some r =>
      by_cases sq : r^2=z^2
      · simp only [if_pos sq]
      · simp only [if_neg sq]

end BitPublicFinalClock

set_option linter.hashCommand false in
#print axioms BitPublicFinalClock.finish_value
