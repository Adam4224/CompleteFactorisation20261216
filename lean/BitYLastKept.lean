module

public import BitYSparseLog
public import BitYLastSlots
public import BitYPublicPlanRate
public import BitYPublicPreparation

@[expose] public section

/-! Bound the eager slot scan on every returned private result.
There is no assumption that the log decoded or that the public
phase actually runs. -/
namespace BitYLast
open LateOpenedProbePayoff (Data)
open ReachedEveryProbeTable (caps)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPrivateInitializedSlot (columns)
open BitYSparse (run_valid slot_reply privateTrial Valid)
open LateAuxiliarySchedule (base reserve epsilon)
open BitYBackend (Rate Cost)
open Filter Real IntegerInputScales
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))

include known in
theorem kept_bound (pos : 0<N) (bits : List Bool) {shared obs kept scalars halt}
    (hit : (BitPrivatePaidPublic.capture D a rh grh pos bits).1 =
      some (shared,.returned obs kept halt scalars)) :
    kept.length ≤ (caps D out).rows := by
  let fuel := BitPrivateInitializedSlot.raw k N
  let draw := KalaiBinaryClassCursor.accepted rh grh N (BitPrivateCachedOutput.drawLimits N fuel)
  let cap := BitPrivateInitializedSlot.caps k N (columns k N n m a)
  let screen : BitPrivateDirectDriver.Screen N := fun _=>BitPrivatePaidScreen.mount D a rh grh pos
  have valid := run_valid (privateTrial D rh grh a) draw screen cap
    (fun _ c t x y z h=>slot_reply pos cap (BitPrivatePaidScreen.gate rh grh k N)
      D.z.val.1.1 D.z.val.1.2 (privateTrial D rh grh a) c t x z y h) fuel bits
    (shared,.returned obs kept halt scalars) hit
  simp only [Valid,zero_add] at valid
  have capEq : cap=caps D out := by
    unfold cap
    rw [BitPrivateInitializedSlot.columns_eq pos D out a known,BitPrivateInitializedSlot.caps_eq pos]
  rw [capEq] at valid
  exact valid.1

omit [NeZero N] in
theorem fee_mono {i j : ℕ} (h : i≤j) :
    fee k N i ≤ fee k N j := by
    unfold fee BitYPublic.Slots.price
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ h) le_rfl)) le_rfl

variable {X : ℕ → Type}


theorem raw_rate (late : 15≤k) : Rate (2*base k) (fun N (_ : X N)=>BitPrivateInitializedSlot.raw k N) := by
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


theorem fee_rate (late : 15≤k) {l : Cost X} (r : Rate (base k) l) :
    Rate (base k) (fun N x=>fee k N (l N x)) := by
  have c := Rate.c (X:=X)
  have a := (BitYPublic.Plan.raw_rate (X:=X) k).widen r.sign
  have b := (r.right (((c 38).left (raw_rate late).size).add (c 85))).add ((c 8).widen r.sign)
  exact (a.add b).add ((c 300).widen r.sign)

end
end BitYLast
#print axioms BitYLast.kept_bound
#print axioms BitYLast.fee_rate
