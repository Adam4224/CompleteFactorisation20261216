module

public import BitTapeValidatePorts
public import BitTapeValidatePhase

@[expose] public section

/-! Reject immediately on a nonzero product or missing first bit.
The binary product is entered only after the chosen bit is projected. -/
namespace BitTape.Validate

inductive PC where
  | field (q : Pass.PC)
  | fieldGate (q : ZeroGate.PC)
  | locate (q : Merge.State)
  | markScan (q : MarkScan.PC)
  | project (q : ProjectTape.PC)
  | binary (q : Pass.PC)
  | binaryGate (q : ZeroGate.PC)
  | exit (q : Exit.PC)
  deriving Fintype, DecidableEq

def start : PC := .field Pass.start
def done : PC := .exit .done

def atDone {Q : Type} [DecidableEq Q] (last : Q) (next : PC) (q : Q) : Option PC :=
  if q = last then some next else none

def onTest (next : Bool → PC) : ZeroGate.PC → Option PC
  | .done ok => some (next ok)
  | _ => none

def onMark (next : Bool → PC) : MarkScan.PC → Option PC
  | .done hit => some (next hit)
  | _ => none

def afterField (ok : Bool) : PC := if ok then .locate .start else .exit .reject
def afterMark (found : Bool) : PC := if found then .project .start else .exit .reject
def afterBinary (ok : Bool) : PC := .exit (if ok then .accept else .reject)

def rule : Rule Stack Cell PC
  | .field q, v => phase ((passPort false).wire Pass.rule) .field (atDone Pass.done (.fieldGate (.key true))) q v
  | .fieldGate q, v => phase (zeroPort.wire ZeroGate.rule) .fieldGate (onTest afterField) q v
  | .locate q, v => phase (locatePort.wire Merge.rule) .locate (atDone .done (.markScan .key)) q v
  | .markScan q, v => phase (markPort.wire MarkScan.rule) .markScan (onMark afterMark) q v
  | .project q, v => phase (projectPort.wire ProjectTape.rule) .project (atDone .done (.binary Pass.start)) q v
  | .binary q, v => phase ((passPort true).wire Pass.rule) .binary (atDone Pass.done (.binaryGate (.key true))) q v
  | .binaryGate q, v => phase (zeroPort.wire ZeroGate.rule) .binaryGate (onTest afterBinary) q v
  | .exit q, v => phase (exitPort.wire Exit.rule) .exit (fun _ => none) q v

theorem stopped : Stopped rule done := by
  intro v
  change phase (exitPort.wire Exit.rule) PC.exit (fun _ => none) .done v = (.exit .done, fun _ => .stay)
  simp only [phase,exitPort.stopped Exit.stopped v]

private theorem atDone_stops {Q : Type} [DecidableEq Q] {P : Rule Stack Cell Q} {q : Q} {r : PC}
    (hp : Stopped P q) : ∀ a y, atDone q r a = some y → Stopped P a := by
  intro a y hit
  by_cases eq : a = q
  · subst a; exact hp
  · simp [atDone,eq] at hit

private theorem onTest_stops (f : Bool → PC) : ∀ q next, onTest f q = some next →
    Stopped (zeroPort.wire ZeroGate.rule) q := by
  intro q next h
  cases q with
  | key | data => cases h
  | done b => exact zeroPort.stopped (ZeroGate.stopped b)

private theorem onMark_stops (f : Bool → PC) : ∀ q next, onMark f q = some next →
    Stopped (markPort.wire MarkScan.rule) q := by
  intro q next h
  cases q with
  | key | find | afterHit | clear => cases h
  | done b => exact markPort.stopped (MarkScan.stopped b)

private theorem follow_stop {Q : Type} [DecidableEq Q] {P : Rule Stack Cell Q} {q q' : Q} {tag : Q → PC}
    {next : PC} {s t : Store Stack Cell} {n : ℕ}
    (mounted : ∀ a v, rule (tag a) v = phase P tag (atDone q' next) a v)
    (stop : Stopped P q') (run : Runs P q s q' t n) : Runs rule (tag q) s next t (n+1) :=
  (lift_run mounted (atDone_stops stop) run).trans (jump mounted (by simp [atDone]) t)

namespace Control
variable {s t : Store Stack Cell} {n : ℕ} {ok : Bool}

theorem field (run : Runs ((passPort false).wire Pass.rule) Pass.start s Pass.done t n) :
    Runs rule start s (.fieldGate (.key true)) t (n+1) :=
  follow_stop (fun _ _ => rfl) ((passPort false).stopped Pass.stopped) run

theorem field_gate (run : Runs (zeroPort.wire ZeroGate.rule) (.key true) s (.done ok) t n) :
    Runs rule (.fieldGate (.key true)) s (if ok then .locate .start else .exit .reject) t (n+1) := by
  have h : ∀ q v, rule (.fieldGate q) v = phase (zeroPort.wire ZeroGate.rule) .fieldGate (onTest afterField) q v :=
    fun _ _ => rfl
  exact (lift_run h (onTest_stops _) run).trans (jump h (q:=.done ok) rfl t)

theorem locate (run : Runs (locatePort.wire Merge.rule) .start s .done t n) :
    Runs rule (.locate .start) s (.markScan .key) t (n+1) :=
  follow_stop (fun _ _ => rfl) (locatePort.stopped Merge.stopped) run

theorem mark_scan (run : Runs (markPort.wire MarkScan.rule) .key s (.done ok) t n) :
    Runs rule (.markScan .key) s (if ok then .project .start else .exit .reject) t (n+1) := by
  have h : ∀ q v, rule (.markScan q) v = phase (markPort.wire MarkScan.rule) .markScan (onMark afterMark) q v :=
    fun _ _ => rfl
  exact (lift_run h (onMark_stops _) run).trans (jump h (q:=.done ok) rfl t)

theorem project (run : Runs (projectPort.wire ProjectTape.rule) .start s .done t n) :
    Runs rule (.project .start) s (.binary Pass.start) t (n+1) :=
  follow_stop (fun _ _ => rfl) (projectPort.stopped ProjectTape.stopped) run

theorem binary (run : Runs ((passPort true).wire Pass.rule) Pass.start s Pass.done t n) :
    Runs rule (.binary Pass.start) s (.binaryGate (.key true)) t (n+1) :=
  follow_stop (fun _ _ => rfl) ((passPort true).stopped Pass.stopped) run

theorem binary_gate (run : Runs (zeroPort.wire ZeroGate.rule) (.key true) s (.done ok) t n) :
    Runs rule (.binaryGate (.key true)) s (.exit (if ok then .accept else .reject)) t (n+1) := by
  have h : ∀ q v, rule (.binaryGate q) v = phase (zeroPort.wire ZeroGate.rule) .binaryGate (onTest afterBinary) q v :=
    fun _ _ => rfl
  exact (lift_run h (onTest_stops _) run).trans (jump h (q:=.done ok) rfl t)

theorem exit {q : Exit.PC} (run : Runs (exitPort.wire Exit.rule) q s .done t n) :
    Runs rule (.exit q) s done t n :=
  lift_run (whole:=rule) (tag:=PC.exit) (route:=fun _ => none) (fun _ _ => rfl) (fun _ _ h => by cases h) run

end Control
end BitTape.Validate
