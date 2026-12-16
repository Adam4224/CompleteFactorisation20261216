module

public import BitTapeDividePorts
public import BitTapeDivideSeek
public import BitTapeDivideCounter
public import BitTapeDivideShift
public import BitTapeDivideCommit
public import BitTapeDivideFinish
public import BitTapeDegree

@[expose] public section

/-! All control of long division is finite, independent of field, degree
and operand lengths. Only the visible counters determine loop duration. -/
namespace BitTape.Divide
set_option maxRecDepth 32000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 6000000

namespace Round
abbrev PC := (Seek.PC ⊕ FieldMul.PC) ⊕ (FieldScale.PC ⊕ Shift.PC) ⊕ (PolyPlus.PC ⊕ Commit.PC)
def start : PC := .inl (.inl .begin)
def done : PC := .inr (.inr (.inr .done))
def rule : Rule Stack Cell PC :=
  chain (chain Seek.rule .done (multPort.wire FieldMul.rule) FieldMul.start) (.inr FieldMul.done)
    (chain (chain (scalePort.wire FieldScale.rule) FieldScale.done Shift.rule .start) (.inr .done)
      (chain (addPort.wire PolyPlus.rule) PolyPlus.done Commit.rule .clear)
      (.inl PolyPlus.start))
    (.inl (.inl FieldScale.start))
theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (chain_stopped _ _ _ Commit.stopped))
end Round

namespace Prepare
abbrev PC := (Degree.PC ⊕ Degree.PC) ⊕ FieldInverse.PC ⊕ Counter.PC ⊕ Pad.PC
def start : PC := .inl (.inl Degree.start)
def done : PC := .inr (.inr (.inr .done))
def rule : Rule Stack Cell PC :=
  chain (chain (aDegreePort.wire Degree.rule) Degree.done
    (bDegreePort.wire Degree.rule) Degree.start) (.inr Degree.done)
    (chain (invertPort.wire FieldInverse.rule) FieldInverse.done
      (chain Counter.rule .done (copyPort.wire Pad.rule) .start)
      (.inl .clear))
    (.inl FieldInverse.start)
theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (chain_stopped _ _ _ (copyPort.stopped Pad.stopped)))
end Prepare

namespace Body
abbrev PC := Replay.While.PC Round.PC ⊕ Finish.PC
def start : PC := .inl Replay.While.start
def done : PC := .inr .done
def iterate := Replay.While.rule (.inl .count) Round.rule Round.start Round.done
theorem iter_stopped : Stopped iterate Replay.While.done := Replay.While.stopped _ _ _ _
def rule : Rule Stack Cell PC := chain iterate Replay.While.done Finish.rule .next
theorem stopped : Stopped rule done := chain_stopped _ _ _ Finish.stopped
end Body

abbrev PC := Prepare.PC ⊕ Body.PC
def start : PC := .inl Prepare.start
def done : PC := .inr Body.done
def rule : Rule Stack Cell PC := chain Prepare.rule Prepare.done Body.rule Body.start
theorem stopped : Stopped rule done := chain_stopped _ _ _ Body.stopped
theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

open BitTape.Field (word poly literal)
open SparseRecoveryCodec (Code PolyTape degree? inverseCode shift plus)
open SparseRecoveryDivision (loop eliminate steps divide)
open SparseRecoveryEuclid (trim)
open SparseBitField (seedWord)
open SparseSequentialBits (prod)
open SparseSolverField (Seed)
variable {k : ℕ}
noncomputable def frame (s : Seed k) (a orig : PolyTape k) (b : PolyTape k) (inv : Code k)
    (d j : ℕ) (x q : PolyTape k) : Mem :=
  { f:=literal (seedWord s), a:=poly a,b:=poly orig,den:=poly b,inv:=word inv,
    count:=marks j, high:=marks (d+j), p:=poly x, q:=poly q }

end BitTape.Divide
#print axioms BitTape.Divide.finite
