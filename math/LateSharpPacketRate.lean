module

public import LateStoppedFactorRate
public import LateStoppedInput
public import BalancedPrimeSquareFinish

@[expose] public section

/-! Astra 6.2. Pay for capped prime and offset proposals at their true
survival rate. The original inverse-genus constant persists on the
stopped packet run, including early verified gcds. -/
noncomputable section
namespace LateSharpPacketRate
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
open FastEllipticPublished (PublishedTriples)
open NativeMixedLedger (FieldSlot)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxRecDepth 22400
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 6000

theorem live {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,(31/32:ℝ)≤LatePacketSurvival.survival k N := by
  filter_upwards [LatePacketSurvival.original late rh,OriginalRationalFieldCap.tupleBudget 1 zero_lt_one,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 32)] with N bound cost H
  have small : ((N.size:ℝ)+1)*PhysicalRationalEpochRate.slotPrice N≤1/32 := by
    simp only [PhysicalRationalEpochRate.slotPrice,one_mul] at cost ⊢
    apply cost.trans
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (exp_log (by norm_num : (0:ℝ)<32)).symm.le.trans (exp_le_exp.mpr H)
  linarith only [bound.1,small]

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c cProbe : ℝ} (cp : 0<c) (models : PublishedTriples c)
    (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀(S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃widths,1/(5*(squareMapCard (u*v):ℝ))≤LateStoppedFactorRate.probability S T large jp env pool widths (fun p=>decide p.Prime) := by
  filter_upwards [LateOriginalFactorRate.setupContribution late rh grh lpp cp models.target probePos source,
    live late rh] with N factor survive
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
  have enough : 1/(5*(squareMapCard N:ℝ))≤(31/32)*(netFloor N*(7/8)) := by
    unfold netFloor LateOpenedProbeMask.netFloor
    calc
      _ = (1/5:ℝ)/(squareMapCard N:ℝ) := by field_simp [kp.ne']
      _ ≤ ((31/32:ℝ)*((1-1/64)*(7/8)/4))/(squareMapCard N:ℝ) := div_le_div_of_nonneg_right (by norm_num) kp.le
      _ = _ := by
        field_simp [kp.ne'] <;> ring
  exact (enough.trans (mul_le_mul survive native nonneg ((by norm_num : (0:ℝ)≤31/32).trans survive))).trans
    (LateStoppedFactorRate.attached S T large jp env pool w (fun p=>decide p.Prime) (fun _=>decide_eq_true_iff))
end LateSharpPacketRate
set_option linter.hashCommand false in
#print axioms LateSharpPacketRate.actual
