module

public import LiteralFusedFinish
public import LiteralLateFirstReturn

@[expose] public section

/-! Astra 6.2. On the retained-row branch the public phase receives exactly the
suffix left by private capture. Its transition advances the same cursor.
The output projection agrees with the pure continuation at that suffix. -/
namespace ReachedPublicCursor
open LiteralReachedArchive LiteralCompletedBackend LiteralChronologicalBackend
open MainPrivateStoppedDriver MainPrivateScreenScan
open PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainInternalChildLoop NativeObservedArchive NativeMixedLedger
open LateAddressedSlots LateNumericPrivateDriver PrivateWordProduct
open KalaiCompositeRow RamifiedTranslation
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

variable {N raw k : ℕ} [NeZero N] {S : Type*}
abbrev Public (N k : ℕ) := MainInternalChildLoop.Outcome N (Family N k × Payload k)
abbrev Private (N : ℕ) := PrivateChronologicalLinear.Outcome N Records (Halt N)

def finish (shared : ℕ) (what : Private N)
    (next : NativePhysicalPrepared.Returned raw → S → Public N k × S) (s : S) :
    Option (LiteralPublicFactorJoin.Factor N) × S :=
  match what with
  | .factor d _ => (LiteralChronologicalBackend.verify d,s)
  | .exhausted _ => (none,s)
  | .returned _ kept result scalars =>
    match result with
    | .factor d => (some d,s)
    | .exhaustion _ | .invalidNorm => (none,s)
    | .rows =>
      match LiteralReachedArchive.readSlots kept with
      | none => (none,s)
      | some rows =>
        let (reply,rest) := next rows s
        match reply with
        | .factor d h => (some ⟨d,h⟩,rest)
        | .failed => (none,rest)
        | .row (F,pivots,bits) => (continuePayload ⟨rows,pivots⟩ F shared scalars bits,rest)

theorem output (shared : ℕ) (what : Private N)
    (next : NativePhysicalPrepared.Returned raw → S → Public N k × S) (s : S) :
    (finish shared what next s).1 =
      LiteralFusedFinish.finish shared what (fun rows => (next rows s).1) := by
  cases what with
  | factor | exhausted => rfl
  | returned obs kept result scalars =>
    cases result with
    | factor | exhaustion | invalidNorm => rfl
    | rows =>
      cases h : LiteralReachedArchive.readSlots (raw:=raw) kept with
      | none => simp only [finish,LiteralFusedFinish.finish,h]
      | some rows =>
        cases e : next rows s with
        | mk reply rest =>
          cases reply <;> simp [finish,LiteralFusedFinish.finish,h,e]

theorem suffix_on_rows (shared : ℕ) (what : Private N)
    (next : NativePhysicalPrepared.Returned raw → S → Public N k × S) (s : S)
    (obs kept scalars) (h : what=.returned obs kept .rows scalars)
    (rows : NativePhysicalPrepared.Returned raw) (valid : LiteralReachedArchive.readSlots kept=some rows) :
    (finish shared what next s).2 = (next rows s).2 := by
  subst what
  cases e : next rows s with
  | mk reply rest => cases reply <;> simp [finish,valid,e]

def run (draw : S → Option PairCode × S) (screen : PrivateSinglePass.Reply N Records)
    (caps : Caps) (s : S) (next : NativePhysicalPrepared.Returned raw → S → Public N k × S) :=
  let r := LiteralFusedFinish.capture (raw:=raw) draw screen caps s
  finish r.1 r.2.1 next r.2.2

theorem run_output (draw : S → Option PairCode × S) (screen : PrivateSinglePass.Reply N Records)
    (caps : Caps) (s : S) (next : NativePhysicalPrepared.Returned raw → S → Public N k × S) :
    let r := LiteralFusedFinish.capture (raw:=raw) draw screen caps s
    (run draw screen caps s next).1 =
      (LiteralFusedFinish.run draw screen caps s (fun rows => (next rows r.2.2).1)).1 :=
  output _ _ _ _

end ReachedPublicCursor
set_option linter.hashCommand false in
#print axioms ReachedPublicCursor.run_output
set_option linter.hashCommand false in
#print axioms ReachedPublicCursor.suffix_on_rows
