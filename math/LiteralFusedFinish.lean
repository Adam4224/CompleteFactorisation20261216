module

public import LiteralArchiveLazy
public import PrivateSinglePass
public import PrivateCompletedTape

@[expose] public section

/-! Astra 6.2. The literal finish consumes the returned single-pass
transaction. It carries the shared norm from its one draw and does
not repeat a chronological reduction, a screen, or a retained search. -/
namespace LiteralFusedFinish
open LiteralReachedArchive LiteralCompletedBackend LiteralChronologicalBackend
open MainPrivateStoppedDriver MainPrivateScreenScan
open PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainInternalChildLoop NativeObservedArchive NativeMixedLedger
open LateAddressedSlots LateNumericPrivateDriver PrivateWordProduct
open KalaiCompositeRow RamifiedTranslation
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 5500

def finish {N raw k : ℕ} [NeZero N]
    (shared : ℕ) (what : PrivateChronologicalLinear.Outcome N Records (Halt N))
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Family N k×Payload k)) :
    Option (LiteralPublicFactorJoin.Factor N) :=
  match what with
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
        | .row (F,pivots,bits) => continuePayload ⟨rows,pivots⟩ F shared scalars bits

def capture {N raw : ℕ} {State : Type*}
    (draw : State→Option PairCode×State) (screen : PrivateSinglePass.Reply N Records)
    (caps : Caps) (s : State) :
    ℕ×(PrivateChronologicalLinear.Outcome N Records (Halt N)×State) :=
  let p := draw s
  match p.1 with
  | none => (0,(.exhausted [],p.2))
  | some I =>
    match guard N I.a with
    | some d => (I.a,(.factor d [],p.2))
    | none => (I.a,PrivateSinglePass.body draw screen caps I raw 0 zeroCounts p.2)

def run {N raw k : ℕ} [NeZero N] {State : Type*}
    (draw : State→Option PairCode×State) (screen : PrivateSinglePass.Reply N Records)
    (caps : Caps) (s : State)
    (afterRows : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Family N k×Payload k)) :
    Option (LiteralPublicFactorJoin.Factor N)×State :=
  let r := capture (raw:=raw) draw screen caps s
  (finish r.1 r.2.1 afterRows,r.2.2)

theorem capture_trace {N raw : ℕ} {State : Type*}
    (draw : State→Option PairCode×State)
    (screen : PrivateSinglePass.Reply N Records) (caps : Caps) (s : State) :
    (capture (raw:=raw) draw screen caps s).2=PrivateSinglePass.execute draw screen caps raw s := by
  unfold capture PrivateSinglePass.execute
  dsimp only
  cases (draw s).1 with
  | none => rfl
  | some I =>
    dsimp only
    cases guard N I.a <;> rfl

variable {u v raw k s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (X : Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)

theorem compare {State : Type*} (draw : State→Option PairCode×State) (state : State)
    (I : PairCode) (first : (draw state).1=some I)
    (afterRows : NativePhysicalPrepared.Returned raw→
      MainInternalChildLoop.Outcome (u*v) (Family (u*v) s×Payload s)) :
    run draw (attemptNat X book caps) caps state afterRows =
      (LiteralArchiveLazy.drive draw (numeric X book caps I.a) state afterRows,
        (PrivateChronologicalLinear.execute (N:=u*v) draw (numeric X book caps I.a) state).2) := by
  have e := (capture_trace (raw:=raw) draw (attemptNat X book caps) caps state).trans
    (PrivateSinglePass.agrees X book caps draw state I first)
  have clock := remember_trace (N:=u*v) draw (numeric X book caps I.a) state
  have eq : capture (raw:=raw) draw (attemptNat X book caps) caps state =
      remember (N:=u*v) draw (numeric X book caps I.a) state := by
    apply Prod.ext _ (e.trans clock.symm)
    have a := remember_initial (N:=u*v) draw (numeric X book caps I.a) state I first
    rw [a]
    cases h : guard (u*v) I.a <;> simp only [capture,first,h]
  unfold run
  rw [eq]
  have remaining := congrArg Prod.snd clock
  dsimp only
  rw [remaining]
  rfl

end LiteralFusedFinish
set_option linter.hashCommand false in
#print axioms LiteralFusedFinish.compare
