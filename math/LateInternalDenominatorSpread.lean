module

public import LateInternalBandReference
import all LateInternalDenominator

@[expose] public section

/-! Astra 6.2. Same-denominator relative accuracy is paired with a
uniform two-sided comparison across the whole denominator interval. -/
noncomputable section
namespace LateInternalDenominatorSpread
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule LateInternalGeometry LateInternalEndpoint
open LateInternalAnchors (dividedAnchors)
open NativeLateMainDenominator (outer)
open LateInternalDenominator (edge refSite)
open LateInternalBandReference (weight)
open AuxiliaryOuterReferences (Site)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open FifthOwnRationalPopulation (rootScale scaleTop)
open FifthHighBoxes (E)
open AuxiliaryDenominatorBand (parentRate)
open private floorFactor from LateInternalDenominator
open scoped Classical Topology BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

theorem realRatio {k N e q b b' : ℕ} (bd : b≤2*b') :
    edge k N e q b≤(2:ℝ)^(mainDegree N-1)*edge k N e q b' := by
  let T := 8*(N.size:ℝ)^11*(sigma k N:ℝ)*(M N*width k N e:ℕ)*
    ‖EvaluationPlane.row (mainDegree N) 0‖/(q:ℝ)
  have T0 : 0≤T := by dsimp only [T];positivity
  have p := pow_le_pow_left₀ (Nat.cast_nonneg b : (0:ℝ)≤b) (by exact_mod_cast bd : (b:ℝ)≤2*(b':ℝ)) (mainDegree N-1)
  rw [mul_pow] at p
  have out := mul_le_mul_of_nonneg_left p T0
  dsimp only [T] at out
  unfold edge outer
  exact (by convert out using 1 <;> push_cast <;> ring)

theorem acrossParent (rh : RiemannHypothesis) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(e q p : ℕ) (v w : Site (M N) (width k N e)),
      lower k N≤e → e≤upper k N → cut k N e≤e →
      0<q → q≤2^e → 0<p → p≤2^e →
      let f:=cut k N e
      let A:=⌊edge k N e q v.b⌋₊
      let B:=⌊edge k N e q w.b⌋₊
      dens f B p≤exp 161*dens f A p := by
  filter_upwards [dividedAnchors late rh 0 (by norm_num),cutBounds late,PhysicalOuterComparison.compare rh 1 (by norm_num),
    MainInternalPhysicalScale.bounds,scaleTop.eventually_gt_atTop 0] with N anchors cuts near bounds ap
  intro e q p v w lo hi step qp qc pp pc f A B
  have bLe (u v : Site (M N) (width k N e)) : u.b≤2*v.b := by
    have bb : (u.b:ℝ)≤(width k N e:ℝ) := Nat.cast_le.mpr u.right
    exact_mod_cast (show (u.b:ℝ)≤2*(v.b:ℝ) by linarith only [bb,v.left])
  have per (u : Site (M N) (width k N e)) := by
    let r := refSite u
    have L := anchors e q r.h r.b p r.t (edge k N e q u.b) lo hi step qp qc r.pos r.high
      r.left r.right r.t0 r.t1 pp pc (by rw [rpow_zero,mul_one];exact div_le_self (by unfold outer;positivity) (by norm_num)) le_rfl
    exact L
  have a := per v
  have b := per w
  change 0<A ∧ p≤A ∧ rootScale N≤10*index f A p ∧ index f A p≤_ ∧ _ at a
  change 0<B ∧ p≤B ∧ rootScale N≤10*index f B p ∧ index f B p≤_ ∧ _ at b
  let d := mainDegree N
  let C : ℝ := 2^(d-1)
  have C0 : 0≤C := by positivity
  have P : 0<d := by dsimp only [d];exact ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have AC : (A:ℝ)≤(2*C)*B := floorFactor a.1 b.1 C0 (realRatio (bLe v w))
  have BC : (B:ℝ)≤(2*C)*A := floorFactor b.1 a.1 C0 (realRatio (bLe w v))
  have lim : log (2*C)≤rootScale N := by
    dsimp only [C]
    rw [log_mul (by norm_num) (pow_pos (by norm_num : (0:ℝ)<2) _).ne',log_pow,Nat.cast_sub P,Nat.cast_one]
    have d0 : (0:ℝ)≤d := Nat.cast_nonneg _
    have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) d0
    have v := bounds.degreeHigh
    change (d:ℝ)≤(8301/10000:ℝ)*rootScale N at v
    linarith only [u,v,ap]
  have A0 : 0<(A:ℝ) := Nat.cast_pos.mpr a.1
  have B0 : 0<(B:ℝ) := Nat.cast_pos.mpr b.1
  have r1 := log_le_log (div_pos A0 B0) ((div_le_iff₀ B0).mpr AC)
  have r2 := log_le_log (div_pos B0 A0) ((div_le_iff₀ A0).mpr BC)
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have q : |log (((A:ℝ)/p)/((B:ℝ)/p))|≤rootScale N := by
    rw [show ((A:ℝ)/p)/((B:ℝ)/p)=(A:ℝ)/B by field_simp [p0.ne',B0.ne']]
    apply abs_le.mpr
    constructor
    · have inv := log_inv ((B:ℝ)/A)
      rw [inv_div] at inv
      rw [inv]
      exact neg_le_neg (r2.trans lim)
    · exact r1.trans lim
  have r := cuts e step hi
  have yEq : levelY f=E f := by simp [levelY,E,log_pow]
  have ax : index f A p≤3*rootScale N := a.2.2.2.1.trans
    (mul_le_mul_of_nonneg_right (by norm_num) ap.le)
  exact (near f A B p p pp a.2.1 pp b.2.1 a.2.2.1 ax (by rw [yEq];exact r.1) (by rw [yEq];exact r.2.1)
    (by simpa only [one_mul] using q)).trans_eq (by norm_num)

theorem across (rh : RiemannHypothesis) {k : ℕ} (late : 15≤k) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) (v w : Site (M N) (width k N e))
      (o : Mode e (cut k N e) ω ω0),
      lower k N≤e → e≤upper k N → cut k N e≤e → 0<q → q≤2^e →
      weight k N e q o.ask w.b≤exp 161*weight k N e q o.ask v.b := by
  filter_upwards [acrossParent rh late] with N each
  intro e q v w o lo hi he qp qc
  unfold weight
  rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion,mul_sum]
  apply sum_le_sum
  intro p pm
  obtain ⟨pp,pc⟩ := o.parentBounds pm
  have out := each e q p v w lo hi he qp qc pp pc
  exact (mul_le_mul_of_nonneg_left out (parentRate o.ask 1 p pm)).trans_eq (by ring)

end LateInternalDenominatorSpread
#print axioms LateInternalDenominatorSpread.across
