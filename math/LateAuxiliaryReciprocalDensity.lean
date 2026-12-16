module

public import PhysicalLateAuxiliaryCalibration
public import Batteries.Tactic.OpenPrivate
public import LateAuxiliaryExecutionArithmetic
public import AuxiliaryNativeWeights
import all AuxiliaryNativeWeights

@[expose] public section

/-! Astra 6.2. The actual late auxiliary divided count has a polynomial
reference price at any incoming modulus and any full parent octave. -/
noncomputable section
namespace LateAuxiliaryReciprocalDensity
open Filter Finset Real IntegerInputScales FifthIncoming 
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint LateAuxiliarySchedule
open LateAuxiliaryWindow LateAuxiliaryDensity PhysicalPointTest
open AuxiliaryNativeWeights (site)
open private floorReference from AuxiliaryNativeWeights
open scoped Topology Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 21500

def anchor (j : ℕ) (R : Row) (N q : ℕ) : ℝ :=
  let M := fieldHeight j N
  let V := widthAt j R N
  outer (du j) N q (M*V) V 0

def scalar (j : ℕ) (R : Row) (N q : ℕ) : ℝ :=
  FixedContentBand.dens (exponent j R N) ⌊anchor j R N q⌋₊ 1

theorem anchorDiv (j : ℕ) (R : Row) (N q : ℕ) : anchor j R N q=anchor j R N 1/(q:ℝ) := by
  simp only [anchor,outer,Nat.cast_one,div_one]

theorem anchorNonneg (j : ℕ) (R : Row) (N q : ℕ) : 0≤anchor j R N q := by
  unfold anchor outer
  positivity

theorem divided (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q p l : ℕ,0<q → q≤childAt j R N →
    0<p → p≤parentAt j R N → 0<l → l≤parentAt j R N → p≤2*l → l≤2*p →
    FixedContentBand.dens (exponent j R N) ⌊anchor j R N q⌋₊ p≤(D N)^(132:ℝ)*scalar j R N l := by
  obtain ⟨v,radial⟩ := RadialReferenceCharge.scalar rh
  let C:=exp (160*8192+1)
  have dp := (scalePos late R).2.1
  have md : 0<mainD := by norm_num [mainD]
  filter_upwards [PhysicalLateAuxiliaryCalibration.radial rh late row 1 v (by norm_num),
    LateAuxiliaryOuterComparison.boundedParent rh late row,atBox rh late row 0 1 zero_lt_one,
    LateAuxiliaryWindow.scales late row,LateAuxiliaryExecutedSchedule.widths late,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 128,
    Dtop.eventually_ge_atTop (max 4 (max (exp 4) C)),geometry,
    (AuxiliaryRationalReference.alphTop mainD 2048 md (by norm_num)).eventually_ge_atTop 2]
    with N radialAt compare atPoint scales shape Mp Hwide large geo two
  intro q p l qp qcap pp ph lp lh pl lP
  let M := fieldHeight j N
  let V := widthAt j R N
  let h := M*V
  let u := site M V Mp (Nat.pow_pos (by decide))
  let X := anchor j R N 1
  let Xq := anchor j R N q
  let x := ⌊Xq⌋₊
  let Y := childAt j R N
  let e := exponent j R N
  have pcap := scales.2.2.2.2.1
  have qY : q≤alphabet mainD 2048 N := qcap.trans ((shape R row).2.2.2.2.le.trans pcap)
  have one : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have atAnchor (k p : ℕ) (kp : 0<k) (kc : k≤alphabet mainD 2048 N)
      (pp : 0<p) (pc : p≤alphabet mainD 2048 N) :=
    atPoint k p kp kc pp pc u (anchor j R N k)
      (by rw [rpow_zero,mul_one];exact div_le_self (anchorNonneg j R N k) (by norm_num)) le_rfl
  have x2 : 2≤x := (atAnchor q 2 qp qY (by decide) two).2.1
  have xp : 0<x := (by decide : 0<2).trans_le x2
  have Xq0 := anchorNonneg j R N q
  have xle : (x:ℝ)≤Xq := Nat.floor_le Xq0
  have X0 := anchorNonneg j R N 1
  have form : Xq=X/(q:ℝ) := anchorDiv j R N q
  have leX : Xq≤X := by rw [form];exact div_le_self X0 (Nat.one_le_cast.mpr qp)
  have near : X/(2*(Y:ℝ)^(1:ℝ))≤(x:ℝ) := by
    rw [rpow_one,mul_comm (2:ℝ),←div_div]
    have yq : X/(Y:ℝ)≤Xq := by
      rw [form]
      exact div_le_div_of_nonneg_left X0 (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr qcap)
    have x1 : (1:ℝ)≤x := Nat.one_le_cast.mpr xp
    exact (div_le_div_of_nonneg_right yq (by norm_num)).trans (by linarith only [Nat.lt_floor_add_one Xq,x1])
  have r := radialAt 1 h V l x 0 (by decide) one u.pos u.low u.high u.left u.right u.t0 u.t1 lp lh near (xle.trans leX)
  have bits : 64≤e := by
    have byLog : (24/25:ℝ)*H N≤(e:ℝ)*log 2 := by
      simpa only [OriginalUniformSignedScales.levelY,Nat.cast_pow,Nat.cast_ofNat,log_pow,e] using scales.1
    have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have narrow := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg e)
    exact_mod_cast (show (64:ℝ)≤e by linarith only [byLog,narrow,Hwide])
  have rw₀ := radial e ⌊X⌋₊ x l (32*((1:ℝ)+1)*L N) bits r.1 xp r.2
  have comp := compare q l p u u qp qY lp (lh.trans pcap) pp (ph.trans pcap) lP pl
  change FixedContentBand.dens e x p≤C*FixedContentBand.dens e x l at comp
  have rhs := (atAnchor l 1 lp (lh.trans pcap) (by decide) one).1
  have old : FixedContentBand.dens e ⌊X⌋₊ l≤scalar j R N l := by
    dsimp only [scalar]
    rw [anchorDiv j R N l]
    exact floorReference e l X (by rw [←anchorDiv j R N l];exact rhs)
  have dp := zero_lt_one.trans_le geo.1
  have d4 : 4≤D N := (le_max_left _ _).trans large
  have dlog := log_le_log (exp_pos 4) ((le_max_left _ _).trans ((le_max_right _ _).trans large))
  rw [log_exp] at dlog
  have capC : C≤D N := (le_max_right _ _).trans ((le_max_right _ _).trans large)
  have LL : L N≤2*log (D N) := by
    change log (2*D N)≤2*log (D N)
    rw [log_mul (by norm_num) dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((by norm_num : (2:ℝ)≤4).trans d4)]
  have sat : C*exp (4+32*((1:ℝ)+1)*L N)≤(D N)^(132:ℝ) := by
    apply (mul_le_mul_of_nonneg_right capC (exp_pos _).le).trans
    conv_lhs => arg 1; rw [←exp_log dp]
    rw [←exp_add,rpow_def_of_pos dp,exp_le_exp]
    linarith only [dlog,LL,log_nonneg geo.1]
  have target0 : 0≤scalar j R N l := refNonneg (.ordinary (e:=e)) ⌊anchor j R N l⌋₊ h
  calc
    _ ≤ C*FixedContentBand.dens e x l := comp
    _ ≤ C*(exp (4+32*((1:ℝ)+1)*L N)*scalar j R N l) :=
      mul_le_mul_of_nonneg_left (rw₀.trans (mul_le_mul_of_nonneg_left old (exp_pos _).le)) (exp_pos _).le
    _ = (C*exp (4+32*((1:ℝ)+1)*L N))*scalar j R N l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right sat target0

end LateAuxiliaryReciprocalDensity
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReciprocalDensity.divided
