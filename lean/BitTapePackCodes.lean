module

public import BitTapePackSerial
public import BitTapePackValid
public import BitTapeGenusWord
public import BitYFlagRow
import all SparseParityRuns

@[expose] public section

/-! The flag tree used between the two preparation scans has
bounded physical size and is already ordered by the column code. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open BitTape.Private
open NativeMixedLedger (Family FieldSlot)
open PrivateWordProduct (Records)
open BitFlagScan (scan peak_spec row)
open BitFlagEmitterProfile (outputCount)
open BitSparseResidentLayout (archiveFlags)
open SparseParityRuns (flags)
open RetainedColumnCodes (code)
open LiteralPublicFlags (emit)
open BitYFlag (Ready privateBody pivotBody rowCost)
open Probe.Cache (flagCode flagTime flagPrice)
variable {k N n B K : ℕ} {F : Family N k}
noncomputable section
namespace Survey

open private sorted_input from SparseParityRuns

def keys (F : Family N k) (j : FieldSlot k) (rs : Records) (priv : Bool) :=
  (flags (code F.probeCount) (emit F j rs priv)).map (code F.probeCount)

def wr (xs : List ℕ) := width (listTree num xs)

theorem strict (j : FieldSlot k) (rs : Records) (priv : Bool) :
    (keys F j rs priv).Pairwise (· < ·) := by
  have h := SparseParityRuns.combined_strict (code F.probeCount)
    (sorted_input (code F.probeCount) (emit F j rs priv))
  exact List.Pairwise.map _ (fun _ _ h=>h) (List.Pairwise.map Prod.fst (fun _ _ h=>h)
    (h.filter (fun p=>decide (p.2≠0))))

theorem repr (j : FieldSlot k) (rs : Records) (priv : Bool) :
    BitYFlag.single F j rs priv = listTree num (keys F j rs priv) := by
  unfold keys BitYFlag.single BitYSparseMount.data
  rw [←BitYSparseMount.vec_map]
  generalize List.map _ _ = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (T.pair (num x)) ih

def limit (B : ℕ) := outputCount B B * (4*(16*B)+2)+1

theorem wr_cap (xs : List ℕ) (h : ∀ x∈xs, x.size≤16*B) :
    wr xs ≤ xs.length * (4*(16*B)+2)+1 := by
  induction xs with
  | nil => simp [wr,listTree]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have t := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    have u := Genus.width_num x
    unfold wr at t ⊢
    rw [show listTree num (x::xs)=.pair (num x) (listTree num xs) from rfl,
      TreeIO.pair_width,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem bound {j : FieldSlot k} {rs : Records} (priv : Bool) (tags : 3 ≤ B)
    (fit : (row F j rs).bits≤B) : wr (keys F j rs priv)≤limit B := by
  have h := (BitFlagArchiveProfile.output_room _ _ _ _ _ _ _ _ tags
    (BitFlagScan.room 0 F j rs priv B tags fit)).2
  rw [BitFlagRows.row_value] at h
  apply le_trans (wr_cap (B:=B) _ ?_)
  · unfold limit keys
    rw [List.length_map]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h.1) 1
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact BitArchiveKeys.code_width _ tags _ (h.2 q hq)

theorem limit_rate {X : ℕ→Type} {p : Cost X} (h : Rate 0 p) :
    Rate 0 (fun N x=>limit (p N x)) := by
  have t := h.right (h.right h)
  have u := (((h.right (h.right (h.add (.c 2)))).add t).add h).add t
  exact (((u.add (.c 3)).right (((Rate.c 4).right ((Rate.c 16).right h)).add (.c 2))).add (.c 1))

end Survey
end
end BitTape.Packing
#print axioms BitTape.Packing.Survey.bound
