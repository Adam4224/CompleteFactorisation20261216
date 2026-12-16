module

public import BitTapePublicResident
public import BitTapePublicScale
public import BitTapeSupplyBlock
public import BitYPivotDemand
public import BitYFlagSupport
public import LiteralAuxiliaryReachGuard
public import Batteries.Tactic.OpenPrivate
import all BitPublicPivotCursor

@[expose] public section

/-! One envelope for every demand and every slot of the retained demand list.
The raw number of iterations enters this envelope only by its bit length. -/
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

open Probe.Cache (Load packet objectCode cost allowance data)
open BitTape.Opening (limit)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitYProbeCount (access)
open BitPublicPivotCursor (draws auxSlot)
open BitYSetup (Installed σ)
open BitTape.Public.Field (payload)
open BitDenseSeededWatchdog (exactForm)

open LateAuxiliarySchedule (charge base)
open BitAuxiliaryNumberSchedule (mount_value)
open BitYPivot (inverse_rate base_report child_report high high_le le_high)
open BitAuxiliaryPaidReport (reportAllowance)
open LateInternalGatePrices (genus)
open BitYPublic.Plan (mountCost mount_rate)
open BitYSparse (auxBits)
open BitYPivot (len)
variable {X : ℕ→Type}

noncomputable def bound (k N : ℕ) :=
  10*N.size + N.size^3 + 20 + Supply.size k N + auxBits k N + len N +
    (k+1)^2 + (raw k N).size + (alg k N).size + (candidateCap N).size +
    coeffPrice N + formTime k N

theorem form_rate (late : 15≤k) : Rate (X:=X) 0 (fun N _=>formTime k N) :=
  ((Probe.Cache.allowance_rate late).add (Probe.Cache.price late)).add (.c 25)

theorem bound_rate (late : 15≤k) : Rate (X:=X) 0 (fun N _=>bound k N) := by
  have c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have a := (((c 10).left b).add (b.pow 3)).add (c 20)
  have y := ((a.add (Supply.size_rate late)).add (Rate.small (BitYPivot.aux_small k))).add
    (Rate.small BitYSparse.Small.main.row)
  have z := ((((y.add (c ((k+1)^2))).add (raw_rate late).size).add (alg_rate late).size).add
    cand_rate.size)
  exact (z.add ((c 250).left ((b.add (c 1)).pow 2))).add (form_rate late)

theorem active_big (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ R∈BitYPivot.levels k N,
    16 ≤ (plan k N).height*R.width := by
  filter_upwards [LiteralAuxiliaryReachGuard.height (show 12≤k by omega),
    eventually_gt_atTop 0] with N h pos
  intro R hr
  rw [BitYPivot.levels_eq pos] at hr
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
  rw [show plan k N=BitAuxiliaryNumberSchedule.reference k N from mount_value pos]
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2)))

open private actualSupport from BitPublicPivotCursor
namespace Resident
variable [NeZero N] {l : Load k N} {x : l.D.Probes} {u : List Bool}
    (r : Resident l x u) (i : Fin (draws l.D).length)
theorem bad_bound (h : Geometry l i) : (bad i).natAbs.size ≤ N.size^3+1 := by
  have eq : F i=(l.D.P (auxSlot l.D i)).form :=
    exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok (auxSlot l.D i)
  obtain ⟨a,b⟩ := h
  rw [eq] at b
  have d := (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans a
  have v := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size
    (l.D.P (auxSlot l.D i)) l.D.large d b)
  rw [Nat.size_pow] at v
  unfold bad
  rw [l.sound,(RoughReachedSetupData.numbers_exact _ _).1]
  exact v

omit [NeZero N] in
theorem bounded (late : 15≤k) : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {l : Load k N} {x : l.D.Probes}
    {u : List Bool} (r : Resident l x u) (short : u.length≤limit k N) i (ok : Geometry l i),
    (r.field i ok).Bound (bound k N) := by
  filter_upwards [BitYPivot.parameters late,Probe.fields_small late,active_big late,
    eventually_gt_atTop 0] with N geom geo big pos
  intro nz l x u r short i ok
  have size := Supply.ctx_size l x geo short
  have gh := Nat.size_le_size geom.1
  have base := Nat.size_le_size geom.2.1
  have pair := actualSupport l.D i
  have range := BitYFlagPhysical.ranges pair.1 pair.2
  have eh : LateAuxiliarySchedule.fieldHeight k N = (plan k N).height := by
    rw [show plan k N=BitAuxiliaryNumberSchedule.reference k N from mount_value pos];rfl
  rw [eh] at range
  have form := ok.1
  have bad := bad_bound i ok
  have lt : i.val<N.size := lt_of_lt_of_eq i.isLt (show (draws l.D).length=N.size from List.length_ofFn)
  have idx := width_num i.val
  have si := Field.size_self i.val
  have depth : (plan k N).tail.length≤(k+1)^2 :=
    (Nat.le_succ _).trans (BitAuxiliaryQuotation.depth k N)
  constructor
  · unfold bound;omega
  · change auxiliaryIndex k N+2≤_;unfold bound;omega
  · change width (T.pair (packet l x u) (num i.val))≤_
    rw [TreeIO.pair_width];unfold bound;omega
  · exact range.1.trans (gh.trans (by unfold bound;omega))
  · exact range.2.trans (gh.trans (by unfold bound;omega))
  · exact bad.trans (by unfold bound;omega)
  · exact bad
  · change coeffPrice N≤_;unfold bound;omega
  · change N.size≤_;unfold bound;omega
  · exact gh.trans (by unfold bound;omega)
  · exact base.trans (by unfold bound;omega)
  · intro R mem
    obtain ⟨a,b,c⟩ := geom.2.2 ⟨R,mem⟩
    exact ⟨(Nat.size_le_size a).trans (by unfold bound;omega),c.trans (by unfold bound;omega),
      (Nat.size_le_size b).trans (by unfold bound;omega)⟩
  · exact big
  · exact depth.trans (by unfold bound;omega)
  · change (raw k N).size≤_;unfold bound;omega
  · change (alg k N).size≤_;unfold bound;omega
  · unfold bound;omega

end Resident
end BitTape.Public
#print axioms BitTape.Public.Resident.bounded
#print axioms BitTape.Public.bound_rate
