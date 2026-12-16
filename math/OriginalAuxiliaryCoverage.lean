module

public import OriginalAuxiliaryPool
public import RetainedPivotBudget

@[expose] public section

/-! Astra 6.2. Simultaneous clean-source coverage by the physical
auxiliary proposals. The union covers every prime before the requests
are chosen. Setup rejection and probe supply are priced separately. -/
noncomputable section
namespace OriginalAuxiliaryCoverage
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthIncomingPublic
open FifthWindowCase AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryPrintedFieldSupply
open OriginalAuxiliaryPool
open PrivateVirtualUniform (indicator)
open scoped Classical Topology
set_option maxRecDepth 16500
set_option maxHeartbeats 4500000

def allowed (N : ℕ) := (Icc 1 (alphabet mainD 1024 N)).filter Nat.Prime

def bad {n : ℕ} (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (p : ℕ) (a : FieldDraw) : Prop :=
  AuxiliaryCleanSource.failed first N p f (fun q=>status N f rest q.val) a.1 a.2.1 a.2.2

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=degree d N →
    (∀q : ℕ,q.Prime → q≤alphabet mainD 1024 N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2)),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) b) (large : 64≤N.size),
    pool (AuxiliaryActualRootLaw.sampler N large) (height d N) (n+2) N.size
      (fun xs=>indicator (∃p∈allowed N,∀x∈xs,bad N base.form p x))≤exp (-H N) := by
  have heightTop := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [AuxiliaryPrintedFieldSupply.original rh grh,RetainedPivotBudget.capacity,
    heightTop.eventually_ge_atTop 32,heightTop.eventually AuxiliaryFieldGeometry.priceSmall,
    Dtop.eventually_ge_atTop 2] with N price room big small d2
  intro n deg rough b mo ir bd base large
  let M:=height d N
  let u:=AuxiliaryActualRootLaw.sampler N large
  have m32 : 32≤M := big
  have env : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le m32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh m32 small)
  have dp : 0<D N := (by norm_num : (0:ℝ)<2).trans_le d2
  have bound : (D N)^(-1:ℝ)≤1/(2:ℝ) := by
    rw [rpow_neg dp.le,rpow_one,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) d2
  have cost (p : ℕ) (h : p∈allowed N) : one u M (n+2) (fun x=>indicator (bad N base.form p x))≤1/(2:ℝ) := by
    have key : p∈(Icc 1 (alphabet mainD 1024 N)).filter Nat.Prime := h
    obtain ⟨inBox,prime⟩ := mem_filter.mp key
    exact (price n p deg prime (mem_Icc.mp inBox).2 rough b mo ir bd base large).trans bound
  have all := simultaneous u M (n+2) (allowed N) env N.size (bad N base.form) (1/2) cost
  have cap : (allowed N).card≤FifthOwnRationalPopulation.rationalCutoff N := by
    have count := Finset.card_filter_le (Icc 1 (alphabet mainD 1024 N)) (fun p : ℕ=>p.Prime)
    simpa only [allowed,Nat.card_Icc,Nat.add_sub_cancel] using! count
  apply all.trans
  rw [one_div,inv_pow,←div_eq_mul_inv,exp_neg,←one_div]
  apply (div_le_div_iff₀ (by positivity) (exp_pos _)).mpr
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (exp_nonneg (H N))).trans room
end OriginalAuxiliaryCoverage
