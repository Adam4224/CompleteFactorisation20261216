module

public import Batteries.Tactic.OpenPrivate
public import ReachedEveryProbeTable
public import BitEpochCostRates
public import PrintedScheduleCoefficient
public import MainPrivatePrefixRate
public import LateInternalOverhead
import all MainPrivatePrefixRate

@[expose] public section

/-! Astra 6.2. Count the class sampler bits on the executed branch of the
factor-valued private plan. Screen and public-reader draws have separate
budgets. A failed or short class draw is included in the count. -/
noncomputable section
namespace BitClassTraffic
open FairCursorLaw
open ReachedVerifiedFactorOutput (OutputPlan)
open BoundedNativeWord (Local)
open BoundedClassWord (horizon polynomial)
open KalaiOuterAcceptance (scale)
open LatePrivateCutoffs (raw)
open Filter Real IntegerInputScales
open scoped Topology

def traffic {α β : Type} (draw : Cursor (Option α)) :
    {n : ℕ} → OutputPlan α β n → List Bool → ℕ
  | _,.stop _,_ => 0
  | _,.flip l r,w => match w with
    | [] => 0
    | false::t => traffic draw l t
    | true::t => traffic draw r t
  | _,.ask next,w =>
    let (value,rest) := draw w
    (w.length-rest.length)+value.elim 0 (fun x=>traffic draw (next x) rest)

theorem reached {α β : Type} {n H : ℕ} (draw : Cursor (Option α)) (loc : Local draw H)
    (plan : OutputPlan α β n) (w : List Bool) : traffic draw plan w≤n*H := by
  induction plan generalizing w with
  | stop => exact Nat.zero_le _
  | flip l r left right =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons b t => cases b <;> first | exact left t | exact right t
  | @ask n next ih =>
    have spend : w.length-(draw w).2.length≤H := by
      by_cases room : H≤w.length
      · have h := (loc w room).1
        omega
      · omega
    cases out : draw w with
    | mk value rest =>
      rw [out] at spend
      dsimp only at spend
      simp only [traffic,out,Nat.succ_mul]
      cases value with
      | none => simpa only [Option.elim,add_zero] using spend.trans (Nat.le_add_left H (n*H))
      | some x => exact (Nat.add_le_add spend (ih x rest)).trans_eq (Nat.add_comm _ _)

/-- The actual plan for a returned field and probe table, with the
class-precision parameter determined before those random choices. -/
theorem table {k N n m : ℕ} [NeZero N] (D : LateOpenedProbePayoff.Data k N n m)
    (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ) (bits : List Bool) :
    let L := ReachedEveryProbeTable.classBudget k N
    let p := ReachedVerifiedFactorOutput.plan (ReachedEveryProbeTable.slot D out rh grh C d)
      (ReachedEveryProbeTable.caps D out) (ReachedEveryProbeTable.publicReader D out rh grh)
    traffic (ReachedEveryProbeTable.classDraw rh grh k N) p bits≤(raw k N+1)*horizon (scale N) L :=
  reached _ (BoundedClassWord.actual rh grh N _) _ bits

private theorem poly_mono {K r K' r' : ℕ} (k : K≤K') (h : r≤r') :
    polynomial K r≤polynomial K' r' := by
  dsimp only [polynomial]
  gcongr

open private scale_le from MainPrivatePrefixRate

theorem precision {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,BoundedClassVector.precisionBits (scale N) (raw k N+1)≤40*(N.size+1) := by
  have kp : 0<(LatePrivateCutoffs.rawQ k:ℝ) := by
    rw [LatePrivateCutoffs.rawValue]
    have b := (NativeLateMainSchedule.tightBase late).1
    have z := LatePrivateCutoffs.zetaPos k
    linarith only [b,z]
  filter_upwards [BitEpochCostRates.clock_le_input _ kp] with N small
  have step : raw k N+1≤2^(N.size+1)-1 := by
    change raw k N≤N at small
    have big := Nat.lt_size_self N
    have two := Nat.one_le_pow N.size 2 (by decide)
    rw [pow_succ]
    omega
  have bits : (raw k N+1).size≤N.size+1 := Nat.size_le.mpr (by
    have p : 0<(2:ℕ)^(N.size+1) := Nat.pow_pos (by decide)
    omega)
  have cost := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (19+4*scale N)))
  unfold BoundedClassVector.precisionBits
  have fit := scale_le N
  omega

private theorem input_polynomial (b : ℕ) :
    polynomial (b+2) (40*(b+1)) ≤ 10^25*(b+1)^14 := by
  unfold polynomial
  apply Int.ofNat_le.mp
  push_cast
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem horizon_polynomial {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,
      horizon (scale N) (ReachedEveryProbeTable.classBudget k N)≤10^25*(N.size+1)^14 := by
  filter_upwards [precision late] with N prec
  exact (BoundedClassWord.budget _ _).trans
    ((poly_mono (scale_le N) prec).trans (input_polynomial _))

open LateAuxiliarySchedule (base reserve epsilon du)

/-- One fixed polynomial in the binary input length can be paid at every
raw class draw, including every rejection, with a strict exponent margin. -/
theorem raw_work {k : ℕ} (late : 15≤k) (C : ℝ) (cp : 0<C) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((raw k N:ℝ)+1)*(C*((N.size:ℝ)+1)^d) ≤
      exp ((PrintedScheduleCoefficient.pivot k-1/10)*H N) := by
  let a := base k+reserve k/4+1077/1375
  have width : a+1/100+1/100≤PrintedScheduleCoefficient.pivot k-1/10 := by
    have b := (NativeLateMainSchedule.tightBase late).1
    have ep : 0<epsilon k := by unfold LateAuxiliarySchedule.epsilon; positivity
    have extra : 0≤4*du k*(epsilon k)^3 := by
      unfold LateAuxiliarySchedule.du
      exact mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (by norm_num)
          ((by norm_num : (0:ℝ)≤96149971/100000000).trans b)) (by norm_num))) (pow_nonneg ep.le _)
    dsimp only [a,PrintedScheduleCoefficient.pivot,LateAuxiliarySchedule.charge]
    linarith only [b,ep,extra,LatePrivateCutoffs.zetaPos k]
  have below := (LatePrivateCutoffs.raw_limit late).eventually
    (gt_mem_nhds (show a<a+1/100 by linarith))
  filter_upwards [below,LateInternalOverhead.polynomial (1/100) (2*C) (by norm_num)
    (by positivity) d,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N h small hp
  have rp : 0<(raw k N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have one : (1:ℝ)≤raw k N := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp rp)
  have cap : (raw k N:ℝ)≤exp ((a+1/100)*H N) :=
    (log_le_log_iff rp (exp_pos _)).mp (by rw [log_exp]; exact ((div_lt_iff₀ hp).mp h).le)
  calc
    _ ≤ (raw k N:ℝ)*(2*C*((N.size:ℝ)+1)^d) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr one)
        (show 0≤C*((N.size:ℝ)+1)^d by positivity)]
    _ ≤ _ := mul_le_mul cap small (by positivity) (exp_pos _).le
    _ = exp ((a+1/100+1/100)*H N) := by rw [←exp_add]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right width hp.le)

/-- On every path of the initialized private phase the class samplers'
total draw count satisfies the exponent bound, including failed draws. -/
theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] (n m : ℕ) (D : LateOpenedProbePayoff.Data k N n m)
      (out : D.Probes) (C d : ℕ) (bits : List Bool),
      let p := ReachedVerifiedFactorOutput.plan (ReachedEveryProbeTable.slot D out rh grh C d)
        (ReachedEveryProbeTable.caps D out) (ReachedEveryProbeTable.publicReader D out rh grh)
      (traffic (ReachedEveryProbeTable.classDraw rh grh k N) p bits:ℝ)≤
        exp ((PrintedScheduleCoefficient.pivot k-1/10)*H N) := by
  filter_upwards [horizon_polynomial late,raw_work late (10^25) (by positivity) 14] with N h rate
  intro _ n m D out C d bits
  have bound := (table D out rh grh C d bits).trans (Nat.mul_le_mul_left _ h)
  apply le_trans _ rate
  exact_mod_cast bound

end BitClassTraffic
