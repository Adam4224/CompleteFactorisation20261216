module

public import BitTapePreHitMainLoaderData
public import BitTapePreHitMainNormalize
public import BitTapeOrderSelectedCore

@[expose] public section

/-! Dispatch one fully decoded field to the selected-archive block.
Scratch clearing is parallel and leaves the modulus and answer live. -/
namespace BitTape.PreHit.Main.Loader
open BitTape.Order
open BitTape.Order.Height (nat)
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 60000
open BitYBackend (Call Final Focus Rate)
open NativeMixedLedger (FieldSlot slotID)
open Params (entry)
variable {k N : ℕ}

def field : Link Lift.Slot Reg where
  toSlot i :=
    if i=0 then some .modulus else if i=1 then some .arg else if i=2 then some .low
    else if i=5 then some .points else if i=6 then some .lead else if i=8 then some .key
    else if i=9 then some .rows else none
  fromSlot := bank none (some 8) (some 9) (some 0) (some 1) (some 2) (some 6) (some 5)
  forward := by
    intro i j h
    fin_cases i <;> cases h <;> rfl
  backward := by
    intro i j h;cases i <;> cases h <;> rfl

def keep := bank true false true true false false false true

def decode := extract.seq ((field.subcall Selected.block).seq (Sweep.program keep))

noncomputable section
def solved (x : Focus k N) (s : L) :=
  bank s (Params.key x) (rows x) (Params.modulus N) (Params.residue x)
    (Stream.word x.low) (Params.leading x) (Answer.result (Selected.result x))

private theorem before (s k r n m p a : L) (i : Lift.Slot) :
    Lift.put (Lift.put (Lift.put (Lift.put (Lift.put (Lift.put (Lift.put (fun _ => [])
      0 n) 1 m) 2 p) 6 a) 7 []) 8 k) 9 r i = field.get (bank s k r n m p a []) i := by
  by_cases h : i=0∨i=1∨i=2∨i=5∨i=6∨i=8∨i=9
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · push Not at h
    simp [Lift.put,field,Link.get,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.1,h.2.2.2.2.2.2]

private theorem after (s k r n m p a v : L) (i : Lift.Slot) :
    Lift.put (Lift.put (Lift.put (Lift.put (Lift.put (Lift.put (Lift.put (Lift.put (fun _ => [])
      0 n) 1 m) 2 p) 6 a) 7 []) 8 k) 9 r) 5 v i = field.get (bank s k r n m p a v) i := by
  by_cases h : i=0∨i=1∨i=2∨i=5∨i=6∨i=8∨i=9
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · push Not at h
    simp [Lift.put,field,Link.get,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.1,h.2.2.2.2.2.2]

theorem dispatch (x : Focus k N) (s : L)
    (h : Selected.block.Exec (Selected.input x) (Selected.output x) (Selected.price N x)) :
    (field.subcall Selected.block).Exec (opened x s) (solved x s) (Selected.price N x) := by
  apply field.subrun h
  · exact before s (Params.key x) (rows x) (Params.modulus N) (Params.residue x)
      (Stream.word x.low) (Params.leading x)
  · exact after s (Params.key x) (rows x) (Params.modulus N) (Params.residue x)
      (Stream.word x.low) (Params.leading x) (Answer.result (Selected.result x))
  · intro j hj;cases j <;> first | rfl | cases hj

theorem sweep (x : Focus k N) (s : L) :
    (Sweep.program keep).Exec (solved x s) (ready s (rows x) N (Answer.result (Selected.result x)))
      ((entry x).length+1) := by
  have eq : Sweep.retain keep (solved x s) =
      ready s (rows x) N (Answer.result (Selected.result x)) := by
    funext i;cases i <;> rfl
  rw [←eq]
  apply Sweep.exec
  intro i hi
  rw [entry,Params.piece_length]
  cases i <;> first | cases hi; done | simp only [solved,bank]; omega

theorem decode_run (x : Focus k N) (s : L)
    (h : Selected.block.Exec (Selected.input x) (Selected.output x) (Selected.price N x)) :
    decode.Exec (initial x s) (ready s (rows x) N (Answer.result (Selected.result x)))
      (Selected.price N x+2*(entry x).length+7) :=
  ((launch x s).seq ((dispatch x s h).seq (sweep x s))).mono (by omega)

end
end BitTape.PreHit.Main.Loader
#print axioms BitTape.PreHit.Main.Loader.decode_run
