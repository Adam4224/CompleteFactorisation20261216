module

public import BitPublicFinalCursor

@[expose] public section

/-! Prefix-sensitive bit charges for the checked archive reader. Payloads
are retained references. Only the numerical slot address is inspected. -/
namespace BitPrepQuote
open PrivateWordProduct (Records)
open NativePhysicalPrepared (Returned)
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

/-- Integer schedule setup. The degree and auxiliary digit searches are
binary searches. This includes the fixed rational arithmetic, rounding,
and materializing the resulting power of two in binary. -/
def rawCost (k N raw : ℕ) : ℕ := 1048576*(k+N.size+raw.size+32)^8

def indexWidth : List (ℕ × Records) → ℕ
  | [] => 0
  | (i,_)::xs => max i.size (indexWidth xs)

def read (raw : ℕ) : List (ℕ × Records) → Option (Returned raw) × ℕ
  | [] => (some [],8)
  | (i,w)::xs =>
    let fee := 32*(raw.size+i.size+1)
    if h : i < raw then
      let r := read raw xs
      (r.1.map (fun ys => (⟨i,h⟩,w)::ys),fee+r.2)
    else (none,fee)

private theorem read_value (raw : ℕ) (xs : List (ℕ × Records)) :
    (read raw xs).1 = LiteralReachedArchive.readSlots (raw:=raw) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,w⟩ := x
    rw [read,LiteralReachedArchive.readSlots]
    split
    · simp only [ih]
    · rfl

private theorem read_bound (raw : ℕ) (xs : List (ℕ × Records)) :
    (read raw xs).2 ≤ 8 + xs.length*(32*(raw.size+indexWidth xs+1)) := by
  induction xs with
  | nil => simp [read]
  | cons x xs ih =>
    obtain ⟨i,w⟩ := x
    simp only [read,indexWidth,List.length_cons]
    rw [Nat.succ_mul xs.length]
    have step : xs.length*(32*(raw.size+indexWidth xs+1)) ≤
        xs.length*(32*(raw.size+max i.size (indexWidth xs)+1)) := by gcongr; omega
    split <;> dsimp only <;> omega

def slots (k N : ℕ) [NeZero N] (kept : List (ℕ × Records)) :
    Option (Returned (LatePrivateCutoffs.raw k N)) × ℕ :=
  let raw := BitPrivateInitializedSlot.raw k N
  let out := read raw kept
  (out.1.map (cast (congrArg Returned
    (BitPrivateInitializedSlot.raw_eq (Nat.pos_of_ne_zero (NeZero.ne N)) k))),
    rawCost k N raw + out.2)

def slotsCap (k N : ℕ) (kept : List (ℕ × Records)) : ℕ :=
  let raw := BitPrivateInitializedSlot.raw k N
  rawCost k N raw + (8 + kept.length*(32*(raw.size+indexWidth kept+1)))

theorem slots_value (k N : ℕ) [NeZero N] (kept : List (ℕ × Records)) :
    (slots k N kept).1 = BitPublicFinalCursor.readSlotsWith k N kept := by
  simp only [slots,read_value,BitPublicFinalCursor.readSlotsWith]

theorem slots_bound (k N : ℕ) [NeZero N] (kept : List (ℕ × Records)) :
    (slots k N kept).2 ≤ slotsCap k N kept :=
  Nat.add_le_add_left (read_bound _ kept) _

end BitPrepQuote
#print axioms BitPrepQuote.slots_value
#print axioms BitPrepQuote.slots_bound
