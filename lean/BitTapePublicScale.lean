module

public import BitTapePublicSpan
public import BitYFlagPaidRate
public import BitYPivotSource
public import BitYPublicMountedRate

@[expose] public section

/-! A single bound for the reports at all reachable levels. Repeating
a frame uses the raw quota. Recursing from it uses the candidate quota. -/
noncomputable section
namespace BitTape.Public
open BitXCode (T num integer residue RL more RN leCode)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open TreeIO (state width)
open BitAuxiliaryNumberSchedule (Frame Schedule mount)
open BitYPublic (RFrame RSchedule)
open BitYPublic.Mounted (interval interval_ok intervalCost quota_ok quotas quotaCost)
open BitPrivateBudgetedRank (Strip)
open AuxiliaryExecutedFrame (Mode)
open ReachedAuxiliarySource (inPrimeInterval)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open Trial.Auxiliary (inside context)
open Private.Source (Dispatched dispatchTree Boundary childRequest)
open Genus (width_num)
open Filter
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 74000
variable {N k W M d q K : ℕ} {S : Schedule} {R : Frame} {m : Mode} {rows : List Frame}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool} {ctx : T}

open LateAuxiliarySchedule (charge base)
open BitAuxiliaryNumberSchedule (mount_value)
open BitYPivot (inverse_rate base_report child_report high high_le le_high)
open BitAuxiliaryPaidReport (reportAllowance)
open LateInternalGatePrices (genus)
open GuardedCantorRecognition (cutoff cutoffBits)
open Real (exp)
variable {X : ℕ→Type}

abbrev plan := BitAuxiliaryNumberSchedule.mount

noncomputable def reports (k N : ℕ) := BitYPivot.high ((BitYPivot.levels k N).map (fun r=>genus r.child))
noncomputable def raw (k N : ℕ) := rawFromInverse (plan k N).inverse N
noncomputable def alg (k N : ℕ) := algebraicCap N (plan k N).inverse

theorem report_le (N y : ℕ) : genus y ≤ (reportAllowance N y)^3 := by
  have a : cutoff y ≤ BitYPrivate.genusScale y N.size :=
    (Nat.le_succ _).trans (Nat.le_add_right _ _)
  apply le_trans _ (Nat.pow_le_pow_left (a.trans (BitYFlagPaid.dominates N y)) 3)
  unfold genus cutoff
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold SmallPart.ceilDiv;omega)

theorem reports_le (hr : R ∈ (plan k N).first::(plan k N).tail) :
    genus R.child ≤ reports k N := le_high _ _ (List.mem_map.mpr ⟨R,hr,rfl⟩)

variable (late : 15≤k)
include late
theorem reports_rate : Rate (X:=X) 0 (fun N _=>reports k N) := by
  have rc : Rate 0 (fun N (x : BitYPivot.Level k N)=>genus x.val.child) :=
    ((child_report late).pow 3).mono (Eventually.of_forall fun N x=>report_le N _)
  refine ⟨le_rfl,fun η pos=>?_⟩
  filter_upwards [rc.bound η pos] with N b
  intro _
  apply Nat.le_floor_iff (Real.exp_pos _).le |>.mp
  apply high_le
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact Nat.le_floor (b ⟨r,hr⟩)

theorem base_rate : Rate (X:=X) 0 (fun N _=>genus (plan k N).base) :=
  ((Rate.small (X:=X) (base_report late)).pow 3).mono
    (Eventually.of_forall fun N _=>report_le N _)

omit late in
theorem repeats_rate : Rate (X:=X) 0 (fun N _=>FifthPrintedRawQuota.repeats N) :=
  (((Rate.c 2).left Rate.bits).add (Rate.c 7)).mono
    (Eventually.of_forall fun N _=>AuxiliaryPrintedWork.repeatsUpper N)

omit late in
theorem cand_rate : Rate (X:=X) 0 (fun N _=>candidateCap N) :=
  (Rate.c 128).left repeats_rate

theorem raw_rate : Rate (X:=X) (charge k) (fun N _=>raw k N) :=
  ((Rate.c 4096).left (cand_rate.add repeats_rate)).left (inverse_rate late X)
theorem alg_rate : Rate (X:=X) (charge k) (fun N _=>alg k N) :=
  ((Rate.c 4096).left (inverse_rate late X)).right repeats_rate

theorem quota_rate : Rate (X:=X) 0 (fun N _=>quotaCost N (plan k N).inverse) :=
  ((Rate.bits.add (inverse_rate late X).size).add (.c 2)).pow BitYPublic.Mounted.quotaPower

omit late in
theorem span_rate {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x=>Field.span (w N x)) :=
  ((((h.add (.c 1)).left (((Rate.c 12).left h).add (.c 6))).add
    ((Rate.c 300).left h)).add (.c 400))

end BitTape.Public
#print axioms BitTape.Public.reports_rate
#print axioms BitTape.Public.raw_rate
