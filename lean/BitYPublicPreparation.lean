module

public import BitYPublicDemand
public import BitYPublicSlots
public import BitYPivotEstimate

@[expose] public section

/-! Rate of the actual slot guard and the actual demand program on a
retained log from capture. The quadratic ordered-set construction is
included in the same coefficient as the quadratic sparse solve. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSparseMount BitYSparseCode
open LiteralLatePivotPhase (snapshot)
open RetainedPivotQueue (occurrences)
open BitPublicDemandClock (structural keyWidth select)
open BitPublicPivotDebit (needed)

open Filter Real IntegerInputScales
open BitYBackend (Rate)
open BitYPivot (Request)
open LateAuxiliarySchedule (base reserve)
open BitAuxiliaryNumberSchedule (mount)
open scoped Topology

variable {k : ℕ} (late : 15 ≤ k)
include late

theorem demands_rate : Rate (2*base k)
    (fun N (x : Request k N) => Demand.bill (mount k N) x.log) := by
  have c := Rate.c (X:=Request k)
  have n := Request.lengths late
  have w := Request.key_rate late
  have one := fun b => (c b).widen n.sign
  have walk := ((c 60).left (Request.links_rate late)).add (one 8)
  have filter := (n.right (((c 38).left w).add (c 90))).add (one 6)
  have put := (n.right (((c 76).left w).add (c 140))).add (one 32)
  have sort := (n.times put).add (one 6).double
  exact (((walk.add filter).double).add sort).add (one 40).double

theorem raw_rate : Rate (2*base k)
    (fun N (_ : Request k N) => LatePrivateCutoffs.raw k N) := by
  have b := (LateAuxiliarySchedule.baseRange (by omega : 12≤k)).1
  have two : (2:ℝ)≤(2^k:ℕ) := by exact_mod_cast Nat.le_self_pow (by omega : k≠0) 2
  have e : LateAuxiliarySchedule.epsilon k ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) two
  have r : reserve k ≤ (1/2:ℝ)^2 := pow_le_pow_left₀
    (by unfold LateAuxiliarySchedule.epsilon; positivity) e _
  refine ⟨by linarith,fun η hp=>?_⟩
  have gap : base k+reserve k/4+1077/1375<2*base k+η := by linarith
  filter_upwards [(LatePrivateCutoffs.raw_limit late).eventually (gt_mem_nhds gap),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N h t
  intro _
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (LatePrivateCutoffs.raw_pos k N))).mp
    ((div_lt_iff₀ t).mp h).le

theorem slots_rate : Rate (base k)
    (fun N (x : Request k N) => Slots.price (LatePrivateCutoffs.raw k N) x.log.length) := by
  have c := Rate.c (X:=Request k)
  have n := Request.rows_rate late
  exact (n.right (((c 38).left (raw_rate late).size).add (c 85))).add ((c 8).widen n.sign)

theorem prepare_rate : Rate (2*base k) (fun N (x : Request k N) =>
    Slots.price (LatePrivateCutoffs.raw k N) x.log.length + Demand.bill (mount k N) x.log + 12) :=
  ((slots_rate late).double.add (demands_rate late)).add
    ((Rate.c 12).widen (demands_rate late).sign)

end BitYPublic
#print axioms BitYPublic.prepare_rate
