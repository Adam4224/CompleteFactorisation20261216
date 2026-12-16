module

public import LiteralArchiveHalt
public import LiteralPublicPhase

@[expose] public section

/-! Astra 6.2. Auxiliary opening, probes and matrix inputs are supplied
only after a successful private row collection. The initial, chronological
and public-screen proper factors return before invoking that continuation. -/
namespace LiteralArchiveLazy
open LiteralChronologicalBackend LiteralReachedArchive LiteralCompletedBackend
open MainPrivateStoppedDriver NativeMixedLedger NativeObservedArchive PrivateWordProduct
open PhysicalPublicContinuation MainInternalChildLoop
open PrivateCanonicalProduct PrivateChronologicalLinear
set_option maxHeartbeats 6100000
set_option maxRecDepth 18000

def setup {N raw k : ℕ}
    (openAux : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Family N k×PivotRows k))
    (compute : Family N k→PivotRows k→NativePhysicalPrepared.Returned raw→
      MainInternalChildLoop.Outcome N (Payload k))
    (rows : NativePhysicalPrepared.Returned raw) :
    MainInternalChildLoop.Outcome N (Family N k×Payload k) :=
  match openAux rows with
  | .factor d h => .factor d h
  | .failed => .failed
  | .row (F,pivots) =>
    match compute F pivots rows with
    | .factor d h => .factor d h
    | .failed => .failed
    | .row bits => .row (F,bits)

def drive {N raw k : ℕ} [NeZero N] {State : Type*}
    (draw : State→Option PairCode×State)
    (D : KalaiAdaptiveTranscript.Driver ℕ Records (Halt N) raw) (s : State)
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Family N k×Payload k)) :
    Option (LiteralPublicFactorJoin.Factor N) :=
  let r := LiteralChronologicalBackend.remember (N:=N) draw D s
  match r.2.1 with
  | .factor d _ => LiteralChronologicalBackend.verify d
  | .exhausted _ => none
  | .returned _ kept result scalars =>
    match result with
    | .factor d => some d
    | .exhaustion _ | .invalidNorm => none
    | .rows =>
      match LiteralReachedArchive.readSlots kept with
      | none => none
      | some rows =>
        match afterRows rows with
        | .factor d h => some ⟨d,h⟩
        | .failed => none
        | .row (F,pivots,bits) => continuePayload ⟨rows,pivots⟩ F r.1 scalars bits

section Sound
variable {N raw k : ℕ} [NeZero N] {State : Type*}
variable (draw : State→Option PairCode×State)
variable (D : KalaiAdaptiveTranscript.Driver ℕ Records (Halt N) raw) (s : State)
variable (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Family N k×Payload k))

theorem early_private {d used} (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.factor d used)
    (good : KalaiCompositeHalving.proper N d) :
    drive draw D s afterRows=some ⟨d,good⟩ := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]
  simp only [verify,dif_pos good]

theorem early_public {obs kept d scalars}
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept (.factor d) scalars) :
    drive draw D s afterRows=some d := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]

theorem terminal_exhausted {obs kept r scalars}
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept (.exhaustion r) scalars) :
    drive draw D s afterRows=none := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]

theorem terminal_invalid {obs kept scalars}
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept .invalidNorm scalars) :
    drive draw D s afterRows=none := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]

theorem early_auxiliary {obs kept scalars rows d}
    (good : KalaiCompositeHalving.proper N d)
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept .rows scalars)
    (decode : readSlots kept=some rows) (exit : afterRows rows=.factor d good) :
    drive draw D s afterRows=some ⟨d,good⟩ := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]
  dsimp only
  rw [decode]
  dsimp only
  rw [exit]

theorem reached {obs kept scalars rows} (F : Family N k) (ws : PivotRows k) (bits : List (ℕ×ZMod 2))
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept .rows scalars)
    (decode : readSlots kept=some rows) (exit : afterRows rows=.row (F,ws,bits)) :
    drive draw D s afterRows=
      continuePayload ⟨rows,ws⟩ F (remember (N:=N) draw D s).1 scalars bits := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]
  dsimp only
  rw [decode]
  dsimp only
  rw [exit]
end Sound

end LiteralArchiveLazy
set_option linter.hashCommand false in
#print axioms LiteralArchiveLazy.reached
