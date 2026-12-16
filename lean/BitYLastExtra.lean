module

public import BitYLastTally

@[expose] public section

/-! The extra archive scans, absolute lookups and chronological sort
fit under twice the base coefficient, including the binary meters. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (Response RPivots)
open BitYBackend (Rate Cost Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)

variable {k N : ℕ}

open BitYPre (add_apply mul_apply)
open BitYSetup (get)
open LiteralSelectedRows (absolute)


open Filter
open LateAuxiliarySchedule (base)
open BitYProbeCount (access)

def count (z : Final k N) := z.call.rows+1
def debit (z : Final k N) := amount (count z) z.call.payload.length
def absPrice (z : Final k N) :=
  absoluteFee (raw k N) z.call.archive.privateRows.length z.call.ids.length

def extra (z : Final k N) :=
  tallyFee z.call.archive.privateRows.length z.call.archive.pivotRows.length +
  firstFee (count z) z.call.payload.length + tickFee (debit z) (budget z) + absPrice z + 400

theorem measure_rate {X : ℕ→Type} {f : Cost X} {a : ℝ} (h : Rate a f) :
    Rate a (fun N x=>measure (f N x)) :=
  (h.right (((Rate.c 15).left h.size).add (Rate.c 16))).add ((Rate.c 6).widen h.sign)

theorem extra_rate (late : 15≤k) :
    Rate (2*base k) (fun N (z : Final k N)=>extra z) := by
  have c := Rate.c (X:=Final k)
  have rows := (BitYBackend.Call.rows_rate late).pull fun N (z : Final k N)=>z.call
  have left := rows.mono (g:=fun N (z : Final k N)=>z.call.archive.privateRows.length)
    (Eventually.of_forall fun _ _=>Nat.le_add_right _ _)
  have right := rows.mono (g:=fun N (z : Final k N)=>z.call.archive.pivotRows.length)
    (Eventually.of_forall fun _ _=>Nat.le_add_left _ _)
  have p := rows.mono (g:=fun N (z : Final k N)=>z.call.payload.length)
    (Eventually.of_forall fun _ z=>z.dense.le)
  have hi := fun n=>(c n).widen rows.sign
  have n := rows.add (hi 1)
  have s := n.add p
  have t := s.add (hi 1)
  have first := (c (64*(0+1))).left t
  have ticks := ((((c 15).left first.size).add
    ((c 64).left (Final.price late).size)).add (c 1500)).widen rows.sign
  have tall := (((((measure_rate left).add (measure_rate right)).add
    (((c 15).left left.size).widen rows.sign)).add (((c 64).left right.size).widen rows.sign)).add
      (((c 15).left rows.size).widen rows.sign)).add (hi 500)
  have firstRun := (((((measure_rate p).add (((c 15).left n.size).widen rows.sign)).add
    (((c 64).left p.size).widen rows.sign)).add (((c 15).left s.size).widen rows.sign)).add
      (((c 448).left t.size).widen rows.sign)).add (hi 3000)
  have visits := left.right (((c 15).left left.size).add (c 30))
  have ids := Final.ids late
  have look := ((visits.add (hi 500)).add (hi 75)).times ids
  have testFee := ((c 38).left (Final.raw_rate late).size).add (c 50)
  have merge := ((((c 2).left testFee).add ((c 80).left ids.size)).add (c 600)).left ids.size
  have sort := (merge.left ids).add (hi 30)
  have abs := (look.add sort.double).add ((c 150).widen look.sign)
  exact ((((tall.add firstRun).add ticks).double).add abs).add ((c 400).widen look.sign)

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.extra_rate
