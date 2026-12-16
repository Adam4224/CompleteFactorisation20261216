module

public import BitTapePackSurveyRows
public import BitTapeRationalWidth
public import BitTapeRationalPrepare
public import BitTapePreHitMainJoined

@[expose] public section

/-! Rates of the measured quantities from the reached call. Raw
scalar count and sparse occurrence count are charged separately. -/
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

namespace Metrics
variable (late : 15≤k)
open Rational.Build

theorem denom_length (z : Final k N) :
    (Prepare.source z.call.F).length ≤ (N.size+1)*(2*(Live.width z.call+1)) := by
  unfold Prepare.source
  rw [List.length_flatMap]
  refine (BitFlagLists.sum_bound (List.range (N.size+1))
    (f:=fun x=>(stream Pick.Content.nat (z.call.F.denominator x)).length)
    (v:=2*(Live.width z.call+1)) ?_).trans_eq (by rw [List.length_range])
  intro x hx
  have d := Live.denominator_fit z.call x (Nat.le_of_lt_succ (List.mem_range.mp hx))
  simp only [stream,bits,List.length_map]
  exact (Pick.Content.nat_bound _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right d _))

include late

theorem rows : Rate (base k) (fun N (z : Final k N)=>z.call.rows) :=
  (BitYBackend.Call.rows_rate late).pull fun N (z : Final k N)=>z.call

theorem kept : Rate (base k) (fun N (z : Final k N)=>z.call.archive.privateRows.length) :=
  (rows late).mono (Eventually.of_forall fun _ _=>Nat.le_add_right _ _)

theorem pivots : Rate (base k) (fun N (z : Final k N)=>z.call.archive.pivotRows.length) :=
  (rows late).mono (Eventually.of_forall fun _ _=>Nat.le_add_left _ _)

theorem count : Rate (2*base k) (fun N (z : Final k N)=>z.scalars.length) :=
  (Final.raw_rate late).mono (Eventually.of_forall fun _ z=>z.count)

theorem entries : Rate (base k) (fun N (z : Final k N)=>z.call.entries) :=
  (BitYBackend.Call.entries_rate late).pull fun N (z : Final k N)=>z.call

theorem cols : Rate (base k) (fun N (z : Final k N)=>z.call.chart.1) :=
  (BitYBackend.Call.columns_rate late).pull fun N (z : Final k N)=>z.call

theorem marks : Rate 0 (fun N (z : Final k N)=>z.call.mark) :=
  (BitYBackend.Call.mark_rate late).pull fun N (z : Final k N)=>z.call

theorem rational : Rate 0 (fun N (z : Final k N)=>Live.width z.call) :=
  (Live.width_rate late).pull fun N (z : Final k N)=>z.call

theorem denom : Rate 0 (fun N (z : Final k N)=>(Prepare.source z.call.F).length) :=
  (((Rate.bits.add (.c 1)).right ((Rate.c 2).left ((rational late).add (.c 1)))).mono
    (Eventually.of_forall fun _ z=>denom_length z))

theorem peak : Rate 0 (fun N (z : Final k N)=>Survey.room z) := by
  apply (Rate.small (X:=Final k) (BitYBackend.width_small k).peak).mono
  filter_upwards [BitYBackend.Call.peak late] with N h z
  exact h z.call

theorem largest : Rate 0 (fun N (z : Final k N)=>Survey.target z) :=
  (Survey.limit_rate (peak late)).mono (Eventually.of_forall fun _ z=>Survey.target_le z)

theorem measured {m : Cost (Final k)} (h : Rate 0 m) :
    Rate 0 (fun N z=>Survey.scale (m N z) z) := by
  have b := peak late
  have a := Probe.Cache.flag_price (X:=Final k) late
  have t := Probe.Cache.flag_time (X:=Final k) late
  have unit := (t.add (((a.add b).add (.c 2)).pow (BitYSeed.exp BitYFlag.computed))).add (.c 70)
  exact ((h.add (rows late).size).add (Survey.limit_rate b)).add unit

end Metrics
end
end BitTape.Packing
#print axioms BitTape.Packing.Metrics.measured
