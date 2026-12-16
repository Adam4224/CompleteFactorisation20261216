module

public import BitTapeOrderExpandArchive
public import BitTapeOrderSelectedCore

@[expose] public section

/-! One bounded physical pass on a working copy. The key and the
entire retained archive survive even if no point was selected. -/
namespace BitTape.Order.Expand
open NativeMixedLedger (Archive FieldSlot slotID)
open BitTape.Pick.Content (bundle summary view coordinates line body item seq coords atom_bound many factors atoms)
open BitTape.Order.Stream (L record)
open BitTape.Order.Field (points)
open MainInternalRequestLoop (Atom)
open LiteralPhysicalFieldData (copies)

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {raw k : ℕ}

open Pick (bodies)
open BitTape.Order.Add (bank Port)

def tapes (u s out t : L) : Store Bank Cell
  | none => t
  | some i => bank u s out i

theorem exec (A : Archive raw k) (ids : List A.Row) (j : FieldSlot k) (B : ℕ)
    (fit : ∀ i∈ids,∀ r∈A.record i,r.1.2≤B) :
    block.Exec (bank (key j) (bodies (body A) ids) [])
      (bank (key j) (bodies (body A) ids) (answer A ids j))
      (price B (bodies (body A) ids).length) := by
  let l := bodies (body A) ids
  let m := tapes (key j) l [] []
  let t := tapes (key j) l [] l
  let s := tapes (key j) l (answer A ids j) []
  have h := Block.copy_exec (m:=m) (s:=t) (a:=l) (some Port.y) none (by decide)
    rfl rfl rfl (by rintro (_|i) e <;> first | contradiction | rfl)
  have g := inner.invoke (m:=t) (s:=s) stop (run A ids j B fit)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by
      rintro (_|i) e
      · cases e
      cases i <;> first | rfl | cases e)
  apply Block.Exec.mono (outer.subrun (h.seq g) ?_ ?_ ?_)
  · unfold price l; ring_nf;omega
  · rintro (_|i) <;> rfl
  · rintro (_|i) <;> rfl
  · intro i e;cases e

theorem paid (A : Archive raw k) (ids : List A.Row) (j : FieldSlot k) (B : ℕ)
    (fit : ∀ i∈ids,∀ r∈A.record i,r.1.2≤B) :
    block.Paid (bank (bits (Pick.Content.nat.put (slotID j))) (bodies (body A) ids) [])
      (bank (bits (Pick.Content.nat.put (slotID j))) (bodies (body A) ids)
        (points (copies (ids.flatMap (A.fieldRecord j)))))
      (2*price B (bodies (body A) ids).length) :=
  (exec A ids j B fit).paid

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.paid
