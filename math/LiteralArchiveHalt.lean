module

public import LiteralChronologicalBackend

@[expose] public section

/-! Astra 6.2. Executable public halt dispatch uses the actual chronological
result and the reached archive. Earlier verified factors return directly. -/
namespace LiteralReachedArchive
open LiteralChronologicalBackend LiteralCompletedBackend
open MainPrivateStoppedDriver NativeMixedLedger NativeObservedArchive PrivateWordProduct
open PhysicalPublicContinuation MainInternalChildLoop
open PrivateCanonicalProduct PrivateChronologicalLinear
set_option maxHeartbeats 3800000
set_option maxRecDepth 13000

def readSlots {raw : ℕ} : List (ℕ×Records)→Option (NativePhysicalPrepared.Returned raw)
  | []=>some []
  | (i,w)::xs =>
    if h : i<raw then (readSlots xs).map (fun q=>(⟨i,h⟩,w)::q) else none

theorem readSlots_exact {raw : ℕ} (rows : NativePhysicalPrepared.Returned raw) :
    readSlots (rows.map (PrivateChronologicalLinear.absolute 0))=some rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    have h : 0+a.1.val<raw := by simpa only [Nat.zero_add] using a.1.isLt
    rw [List.map_cons,PrivateChronologicalLinear.absolute,readSlots,dif_pos h,ih,Option.map_some]
    have pair : ((⟨0+a.1.val,h⟩ : Fin raw),a.2)=a :=
      Prod.ext (Fin.ext (Nat.zero_add _)) rfl
    rw [pair]

abbrev Payload (k : ℕ) := PivotRows k × List (ℕ×ZMod 2)

def drive {N raw k : ℕ} [NeZero N] {State : Type*}
    (F : Family N k) (draw : State→Option PairCode×State)
    (D : KalaiAdaptiveTranscript.Driver ℕ Records (Halt N) raw) (s : State)
    (publicPhase : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Payload k)) :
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
      match readSlots kept with
      | none => none
      | some rows =>
        match publicPhase rows with
        | .failed => none
        | .factor d hd => some ⟨d,hd⟩
        | .row (pivots,bits) => continuePayload ⟨rows,pivots⟩ F r.1 scalars bits


section Branches
variable {N raw k : ℕ} [NeZero N] {State : Type*}
variable (F : Family N k) (draw : State→Option PairCode×State)
variable (D : KalaiAdaptiveTranscript.Driver ℕ Records (Halt N) raw) (s : State)
variable (publicPhase : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Payload k))

/-- Checked chronological early gcd is returned unchanged. -/
theorem early_private {d used} (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.factor d used)
    (good : KalaiCompositeHalving.proper N d) :
    drive F draw D s publicPhase=some ⟨d,good⟩ := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]
  simp only [verify,dif_pos good]

/-- A public numerical factor is returned without starting auxiliary or sparse phases. -/
theorem early_public {obs kept d scalars}
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept (.factor d) scalars) :
    drive F draw D s publicPhase=some d := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]

theorem terminal_exhausted {obs kept reason scalars}
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept (.exhaustion reason) scalars) :
    drive F draw D s publicPhase=none := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]

theorem terminal_invalid {obs kept scalars}
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept .invalidNorm scalars) :
    drive F draw D s publicPhase=none := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]

/-- A proper factor returned while constructing auxiliary pivots likewise wins. -/
theorem early_auxiliary {obs kept scalars rows d}
    (good : KalaiCompositeHalving.proper N d)
    (h : (PrivateChronologicalLinear.execute (N:=N) draw D s).1=.returned obs kept .rows scalars)
    (decode : readSlots kept=some rows) (exit : publicPhase rows=.factor d good) :
    drive F draw D s publicPhase=some ⟨d,good⟩ := by
  have e := congrArg Prod.fst (remember_trace (N:=N) draw D s)
  unfold drive
  dsimp only
  rw [e,h]
  dsimp only
  rw [decode]
  dsimp only
  rw [exit]
end Branches

end LiteralReachedArchive
set_option linter.hashCommand false in
#print axioms LiteralReachedArchive.early_auxiliary
