module

public import BitTapePackArchiveRun
public import BitTapePackValid
public import BitTapePickStage

@[expose] public section

/-! Use the reached archive invariant to pay for payloads. Physical
record widths are required only on the pre-conversion input tapes. -/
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

open BitYBackend (Final)
open BitPrivateInitializedSlot (raw)
open LateAuxiliarySchedule (base)
open Filter
noncomputable section
variable {k N M : ℕ} {z : Final k N} {ctx : T}

namespace Archive
def reached (z : Final k N) := ∀ i : z.call.archive.Row,
  BitYBackend.Valid N (BitYBackend.bound k N) (z.call.archive.record i)

theorem eventual (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ z : Final k N, reached z := by
  filter_upwards [BitYBackend.Call.reached late] with N h z
  exact (h z.call).2

def W (z : Final k N) := Pick.Stage.width z.call.archive
def room (M : ℕ) (z : Final k N) :=
  M + W z + N.size + 2*(N.size.size+1+BitYBackend.bound k N+1)

theorem key_rate (late : 15≤k) : Rate 0 (fun N (z : Final k N)=>W z) :=
  Chrono.Scalar.width_rate
    ((BitYBackend.Call.rows_rate late).pull (fun N (z : Final k N)=>z.call)) (Final.raw_rate late)

theorem rate (late : 15≤k) {m : Cost (Final k)} (h : Rate 0 m) :
    Rate 0 (fun N z=>room (m N z) z) := by
  have a := (Rate.bits (X:=Final k)).size
  have b := Rate.small (X:=Final k) (BitYBackend.bound_small k)
  exact ((h.add (key_rate late)).add Rate.bits).add
    ((Rate.c 2).left (((a.add (.c 1)).add b).add (.c 1)))

theorem body_le (r : reached z) (M : ℕ) (i : z.call.archive.Row) :
    (Pick.Content.body z.call.archive i).length ≤ room M z := by
  apply (Pick.Content.body_bound _ _).trans
  have b := (r i).1
  unfold room
  omega

theorem fit (z : Final k N) : raw k N ≤ 2^W z :=
  (Chrono.Scalar.capacity z.call.rows (raw k N)).2

theorem kept_walk (v : Valid z ctx M) (r : reached z) :
    Rounds main_code.code (main_code.fee (extra (room M z))) (retained z.call.archive.privateRows)
      (header (W z) N.size) (privatePart (W z) z.call.archive.privateRows)
      (header (W z) N.size) z.call.archive.privateRows.length := by
  apply run_private _ (fit z) (by unfold room;omega) (by unfold room;omega)
    (fun a h=>(v.kept a h).trans (by unfold room;omega))
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact body_le r M (.inl i)

theorem pivot_walk (v : Valid z ctx M) (r : reached z) :
    Rounds pivot_code.code (pivot_code.fee (extra (room M z))) (pivots z.call.archive.pivotRows)
      (header (W z) N.size) (pivotPart (W z) z.call.archive.pivotRows)
      (header (W z) N.size) z.call.archive.pivotRows.length := by
  apply run_pivot _ (by unfold room;omega) (by unfold room;omega)
    (fun a h=>(v.pivots a h).trans (by unfold room;omega))
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact body_le r M (.inr i)

theorem scalar_walk (v : Valid z ctx M) :
    Rounds scalar_code.code (scalar_code.fee (extra (room M z))) (scalars z.scalars)
      (header (W z) N.size) (Chrono.Scalar.table (W z) z.scalars)
      (header (W z) N.size) z.scalars.length := by
  exact run_scalar _ (Nat.pos_of_ne_zero z.call.nz.out) (by unfold room;omega) (by unfold room;omega)
    (fun a h=>(v.scalars a h).trans (by unfold room;omega))
    (fun a h=>(z.indices a h).trans_le (fit z))

end Archive
end
end BitTape.Packing
#print axioms BitTape.Packing.Archive.pivot_walk
#print axioms BitTape.Packing.Archive.scalar_walk
