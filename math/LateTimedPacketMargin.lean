module

public import LateSharpPacketRate
public import LateStoppedInput
public import BalancedPrimeSquareFinish

@[expose] public section

/-! Astra 6.2. Pay for capped prime and offset proposals at their true
survival rate. The original inverse-genus constant persists on the
stopped packet run, including early verified gcds. -/
noncomputable section
namespace LateTimedPacketMargin
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open NativeLateMainJointLaw (Tape law accepted)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (AuxDraw)
open LateOpenedProbePayoff (Data netFloor)
open LateUniformOpenedProbes (trip)
open OriginalPhysicalSetupPool (physical)
open MainPrivateGenusLimit (Rough squareMapCard)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open NativeMixedLedger (FieldSlot)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxRecDepth 22400
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 6000

theorem packet {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : TargetTriples c)
    (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃widths,(13671/65536:ℝ)/(squareMapCard (u*v):ℝ)≤LateStoppedFactorRate.probability S T large jp env pool widths (fun p=>decide p.Prime) := by
  filter_upwards [LateOriginalFactorRate.setupContribution late rh grh lpp cp models probePos source,
    LateSharpPacketRate.live late rh] with N factor survive
  intro odd rough u v hu hv nz eq
  subst N
  intro cop n m dn dm S T large jp env pool
  obtain ⟨w,native⟩:=factor odd rough u v rfl cop n m dn dm S T large jp env pool
  refine ⟨w,?_⟩
  let N:=u*v
  have kp : 0<(squareMapCard N:ℝ):=Nat.cast_pos.mpr
    (MainPrivateGenusLimit.squareMapCard_positive (KalaiCompositeRow.positive (u:=u) (v:=v)))
  have fn : 0≤netFloor N:=by
    unfold netFloor LateOpenedProbeMask.netFloor
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) kp.le)
  have nonneg : 0≤netFloor N*(7/8):=mul_nonneg fn (by norm_num)
  have enough : (13671/65536:ℝ)/(squareMapCard N:ℝ)=(31/32)*(netFloor N*(7/8)) := by
    unfold netFloor LateOpenedProbeMask.netFloor
    field_simp [kp.ne'] <;> ring
  exact (enough.le.trans (mul_le_mul survive native nonneg ((by norm_num : (0:ℝ)≤31/32).trans survive))).trans
    (LateStoppedFactorRate.attached S T large jp env pool w (fun p=>decide p.Prime) (fun _=>decide_eq_true_iff))

/-- On rough integers any exponentially small time debit fits the *exact*
strict margin between the stopped packet contribution and the claimed odds. -/
theorem debit {δ : ℝ} (hp : 0<δ) :
    ∀ᶠ N : ℕ in atTop, Rough N →
      exp (-(δ*H N)) ≤ (2819/327680:ℝ)/(squareMapCard N:ℝ) := by
  have half : 0<δ/2:=half_pos hp
  filter_upwards [MainPrivateGenusLimit.eventualCap half,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log (327680/2819)/(δ/2)),
    eventually_gt_atTop (0:ℕ)] with N bound room pos
  intro rough
  have kp : 0<(squareMapCard N:ℝ) := Nat.cast_pos.mpr (MainPrivateGenusLimit.squareMapCard_positive pos)
  have large : (327680/2819:ℝ) ≤ exp ((δ/2)*H N) := by
    have r := (div_le_iff₀ half).mp room
    exact (exp_log (by norm_num : (0:ℝ)<327680/2819)).symm.le.trans (exp_le_exp.mpr (by linarith only [r]))
  have ep : 0<exp ((δ/2)*H N):=exp_pos _
  have f : (327680/2819:ℝ)*(squareMapCard N:ℝ)≤exp (δ*H N) := by
    calc
      _ ≤ exp ((δ/2)*H N)*exp ((δ/2)*H N) :=
        mul_le_mul large (bound rough) kp.le ep.le
      _ = _ := by rw [←exp_add];congr 1;ring
  rw [exp_neg,inv_eq_one_div]
  apply (div_le_div_iff₀ (exp_pos _) kp).mpr
  linarith only [f]

theorem after_debit {N : ℕ} {stopped timeout timed : ℝ}
    (mass : (13671/65536:ℝ)/(squareMapCard N:ℝ) ≤ stopped)
    (price : timeout ≤ (2819/327680:ℝ)/(squareMapCard N:ℝ))
    (comparison : stopped-timeout ≤ timed) : 1/(5*(squareMapCard N:ℝ)) ≤ timed := by
  apply le_trans _ ((sub_le_sub mass price).trans comparison)
  rw [←sub_div,show (13671/65536:ℝ)-2819/327680=1/5 by norm_num,div_div]

end LateTimedPacketMargin
set_option linter.hashCommand false in
#print axioms LateTimedPacketMargin.packet
set_option linter.hashCommand false in
#print axioms LateTimedPacketMargin.debit
