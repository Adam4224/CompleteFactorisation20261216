module

public import BitTapeOrderExpandCore
public import BitTapeOrderField
public import BitTapeOrderParams

@[expose] public section

/-! A reached field is specified by the per-proposal components, the
slot key and the still-serialized selected bodies. The expansion phase
needs just one fresh working copy of those bodies. -/
namespace BitTape.Order.Expand
open BitTape.Order.Add (Port)
open BitTape.Order.Stream (L)

abbrev Bank := Option Port

def inner : Link I Bank where
  toSlot
    | .key => some (some .x)
    | .src => some none
    | .dst => some (some .out)
    | _ => none
  fromSlot
    | some .x => some .key
    | none => some .src
    | some .out => some .dst
    | some .y => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro (_|j) i h; · cases h; rfl
                 cases j <;> cases h <;> rfl

def outer : Link Bank Port where
  toSlot i := i
  fromSlot j := some (some j)
  forward := by intro i j h; cases h; rfl
  backward := by intro j i h; cases h; rfl

def block := outer.subcall
  ((Block.copy (some .y) none (by decide)).seq (inner.call rule .start .done stop))

def price (B n : ℕ) := 200*(B+1)*(n+1)

end BitTape.Order.Expand

namespace BitTape.Order.Selected
open BitTape.Order.Lift (Slot Mem put)
open BitYBackend (Focus Rate)
open BitPublicBackendClock (fieldRun)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
variable {k N : ℕ}


def pass : Link Slot Slot where
  toSlot i := if i.val ≤ 7 then some i else none
  fromSlot i := if i.val ≤ 7 then some i else none
  forward := by intro i j h; split at h <;> cases h; split <;> first | contradiction | rfl
  backward := by intro i j h; split at h <;> cases h; split <;> first | contradiction | rfl

def block := (Lift.call Expand.block 8 9 7).seq (pass.subcall Field.block)

noncomputable section

def bodies (x : Focus k N) := Pick.bodies (Pick.Content.body x.call.archive) x.call.ids

def input (x : Focus k N) : Mem :=
  put (put (Field.input x.low (x.call.F.proposal x.slot).A (Field.point x.call.F x.slot) [])
    8 (Params.key x)) 9 (bodies x)

def result (x : Focus k N) :=
  LiteralArchiveSquare.fieldRows x.call.archive x.call.F x.call.ids x.slot

def output (x : Focus k N) : Mem :=
  put (input x) 5 (Answer.result (result x))

def price (N : ℕ) (x : Focus k N) :=
  Expand.price (N.size+1) (bodies x).length + 1 +
  Field.charge N x.low.length (fieldRun 0 x.call.archive x.call.F x.call.ids x.slot).2

end
end BitTape.Order.Selected
#print axioms BitTape.Order.Selected.block
