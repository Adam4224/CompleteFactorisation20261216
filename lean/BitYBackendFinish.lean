module

public import BitYBackendScalars

@[expose] public section

/-! Price final selection, chronological scalar merge, and guards on
the same public dependency, with the raw class count charged once. -/
namespace BitYBackend
open Filter Real IntegerInputScales
open LateAuxiliarySchedule (base reserve epsilon)
open BitPrivateInitializedSlot (raw)
open BitPublicBackendReserve (selectWidth scalarPrice budget)
open BitPublicFinalClock (finish)
open PrivateChronological (Row)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000

structure Final (k N : ℕ) where
  call : Call k N
  start : ℕ
  scalars : List (ℕ×Row N)
  count : scalars.length≤raw k N
  indices : ∀ x∈scalars,x.1<raw k N
  dense : call.payload.length=call.rows

namespace Final
variable {k : ℕ} (late : 15≤k)
include late

theorem raw_rate : Rate (2*base k) (fun N (_ : Final k N)=>raw k N) := by
  have late' : 12≤k := by omega
  have b := (LateAuxiliarySchedule.baseRange late').1
  have two : (2:ℝ)≤(2^k:ℕ) := by exact_mod_cast Nat.le_self_pow (by omega : k≠0) 2
  have e : epsilon k ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) two
  have r : reserve k ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (by unfold epsilon; positivity) e _
  refine ⟨by linarith,fun η hp=>?_⟩
  have gap : base k+reserve k/4+1077/1375<2*base k+η := by linarith
  filter_upwards [(LatePrivateCutoffs.raw_limit late).eventually (gt_mem_nhds gap),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,eventually_gt_atTop 0] with N h t p
  intro _
  rw [BitPrivateInitializedSlot.raw_eq p]
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (LatePrivateCutoffs.raw_pos k N))).mp
    ((div_lt_iff₀ t).mp h).le

theorem ids : Rate (base k) (fun N (x : Final k N)=>x.call.ids.length) :=
  (Call.ids_rate late).pull fun N (x : Final k N)=>x.call

theorem selection : Rate (2*base k) (fun N (x : Final k N)=>
    scalarPrice 0 N x.call.ids.length x.scalars.length (selectWidth x.call.archive x.scalars)) := by
  have c := Rate.c (X:=Final k)
  have count := (raw_rate late).mono (g:=fun N (x : Final k N)=>x.scalars.length)
    (Eventually.of_forall fun _ x=>x.count)
  have w := (raw_rate late).size.mono
    (g:=fun N (x : Final k N)=>selectWidth x.call.archive x.scalars)
    (Eventually.of_forall fun _ x=>scalar_width _ _ x.indices)
  have h := c (0+1)
  have u := (Call.unit (k:=k)).pull fun N (x : Final k N)=>x.call
  have work := count.right (((c 32).left h).left (((c 2).left w).add (c 1)))
  have len := ids late
  have half := len.mono (g:=fun N (x : Final k N)=>x.call.ids.length/2)
    (Eventually.of_forall fun _ _=>Nat.div_le_self _ _)
  have pow := (((c 3).left half.size).add (c 1)).left u
  have ends := (((c 2).left len).add ((c 2).widen len.sign)).right u
  exact (((h.widen work.sign).add work).add (pow.widen work.sign)).add ends.double

theorem price : Rate (2*base k) (fun N (x : Final k N)=>
    budget 0 x.call.archive x.call.F x.scalars x.call.payload) := by
  have c := Rate.c (X:=Final k)
  have h := c (0+1)
  have u := (Call.unit (k:=k)).pull fun N (x : Final k N)=>x.call
  have rows := (Call.rows_rate late).pull fun N (x : Final k N)=>x.call
  have payload := rows.mono (g:=fun N (x : Final k N)=>x.call.payload.length)
    (Eventually.of_forall fun _ x=>x.dense.le)
  have one := (c 1).widen rows.sign
  have first := ((c 64).left h).left (((rows.add one).add payload).add one)
  have pub := (Call.public_price late).pull fun N (x : Final k N)=>x.call
  have common := (first.double.add pub).add (selection late)
  have pick := (((c 128).left h).left ((ids late).add one)).times ((rows.add one).add one)
  have cmp := (((c 2).left Rate.bits).add (c 8)).left u
  exact ((common.add pick).add (((c 3).left u).widen pub.sign)).add (cmp.widen pub.sign)

theorem charged : Rate (2*base k) (fun N (x : Final k N)=>
    letI := x.call.nz
    (finish 0 x.call.archive x.call.F x.start x.scalars x.call.payload).2) := by
  refine (price late).mono (Eventually.of_forall ?_)
  intro N x
  let _ := x.call.nz
  exact BitPublicBackendReserve.finish_ceiling _ _ _ _ _ _

end Final
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Final.charged
