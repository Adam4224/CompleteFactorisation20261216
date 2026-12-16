module

public import AuxiliaryDividedAnchors
public import AuxiliaryFixedCenter

@[expose] public section

/-! Astra 6.2. Common hypotheses for both axes and for every parent
in a complete band on the actual auxiliary schedule. -/
noncomputable section
namespace AuxiliarySignedScales
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryPrintedEndpoint
open AuxiliaryDividedAnchors OriginalUniformSignedScales OriginalMainCalibration
open scoped Topology Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def parentExp (R : Row) := bits (parentD R) (value R.parent)

theorem scales {R : Row} (row : R∈table) : ∀ᶠ N : ℕ in atTop,
    let Y := levelY (exponent R N)
    let V := alphabet d (value R.width) N
    let M := height d N
    (24/25:ℝ)*H N≤Y ∧ Y≤workScale N ∧
    (1:ℝ)≤degree d N ∧ (degree d N:ℝ)≤2048*rootScale N ∧
    parentCap R N≤alphabet mainD 2048 N ∧
    (∀p : ℕ,0<p → p≤parentCap R N → log (p:ℝ)≤7*Y) ∧
    (∀k : ℕ,0<k → k≤2*V^2 → log (k:ℝ)≤10*Y ∧ k≤N) ∧ M*V≤N := by
  let E := value R.width
  let T := value R.child
  let A := value R.parent
  have r := realRow row
  have h := ratioBounds row
  have beta := alphabetScale (childD R) T (posDegree R).1 r.2.1
  have alpha := alphabetScale (parentD R) A (posDegree R).2 r.2.2.1
  have vs := alphabetScale d E constants.1 r.1
  have convertScale : (24/25:ℝ)<T := by change 24/25<value R.child;linarith only [h.2.2.1]
  have scale4 := alpha.eventually_lt (beta.const_mul 7)
    (h.2.2.2.1.trans (mul_lt_mul_of_pos_right (by norm_num : (4:ℝ)<7) r.2.1))
  have log2Cost : Tendsto (fun N=>log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have vgap : (0:ℝ)+2*E<10*T := by
    have z := mul_lt_mul_of_pos_left h.2.2.2.2 (by norm_num : (0:ℝ)<2)
    change 2*E<2*(2*T) at z;linarith only [z,r.2.1]
  have scale10 := (log2Cost.add (vs.const_mul 2)).eventually_lt (beta.const_mul 10) vgap
  have degree2 := (ActualFieldDegree.scale constants.1).1.eventually (gt_mem_nhds
    (show d<2 by norm_num [d,delta,units,OneNorm.Auxiliary.scale,OneNorm.Auxiliary.degreeScale]))
  have m := AuxiliaryFieldGeometry.heightTop d constants.1
  have vwork := AuxiliaryCroppedDensity.cutoffWork d E constants.1 r.1
  have Ywork := AuxiliaryCroppedDensity.cutoffWork (childD R) T (posDegree R).1 r.2.1
  filter_upwards [beta.eventually (lt_mem_nhds convertScale),Ywork.eventually (gt_mem_nhds zero_lt_one),
    degree2,compare (posDegree R).2 r.2.2.1 constants.2.2.1 (by norm_num : (0:ℝ)<2048)
      (r.2.2.2.1.trans_lt (by norm_num)),scale4,scale10,
    AuxiliaryFieldGeometry.logHeightBound d constants.1,
    vwork.eventually (gt_mem_nhds zero_lt_one),m.eventually_ge_atTop 2,geometry,
    scaleTop.eventually_ge_atTop (max 11 (1/d+2)),timeTop.eventually_gt_atTop 0,
    workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N yl yh dg parent ph kh vheight
      vsmall mp geo aBig hp wp np
  intro Y V M
  have yp : (24/25:ℝ)*H N≤Y := ((lt_div_iff₀ hp).mp yl).le
  have yw : Y≤workScale N := ((div_lt_iff₀ wp).mp yh).le.trans_eq (one_mul _)
  have xp : 0<rootScale N := (by norm_num : (0:ℝ)<11).trans_le ((le_max_left _ _).trans aBig)
  have du : (degree d N:ℝ)≤2048*rootScale N := ((div_lt_iff₀ xp).mp dg).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤2048) xp.le)
  have d1 : (1:ℝ)≤degree d N := Nat.one_le_cast.mpr ((by decide : 1≤3).trans (rounding _).2.1)
  have pl : log (parentCap R N:ℝ)≤7*Y := by
    change log (parentCap R N:ℝ)/H N<7*(Y/H N) at ph
    rw [←mul_div_assoc] at ph
    exact ((div_lt_div_iff_of_pos_right hp).mp ph).le
  have kl : log 2+2*log (V:ℝ)≤10*Y := by
    change log 2/H N+2*(log (V:ℝ)/H N)<10*(Y/H N) at kh
    rw [←mul_div_assoc,←add_div,←mul_div_assoc] at kh
    exact ((div_lt_div_iff_of_pos_right hp).mp kh).le
  have id : rootScale N*workScale N=log (N:ℝ) := ShortDescent.workIdentity N
    (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le mp)
  have Nr : 0<(N:ℝ) := Nat.cast_pos.mpr np
  refine ⟨yp,yw,d1,du,parent,fun p pp ple=>(log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr ple)).trans pl,?_,?_⟩
  · intro k kp bound
    have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
    have qbound : (k:ℝ)≤2*(V:ℝ)^2 := by exact_mod_cast bound
    have t := log_le_log kr qbound
    rw [log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ Vp.ne'),log_pow] at t
    have kprice : log (k:ℝ)≤10*Y := t.trans kl
    refine ⟨kprice,Nat.cast_le.mp ((log_le_log_iff kr Nr).mp ?_)⟩
    rw [←id]
    exact kprice.trans ((mul_le_mul_of_nonneg_left yw (by norm_num : (0:ℝ)≤10)).trans
      (mul_le_mul_of_nonneg_right ((by norm_num : (10:ℝ)≤11).trans ((le_max_left _ _).trans aBig)) wp.le))
  · apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    apply (log_le_log_iff (mul_pos Mp Vp) Nr).mp
    rw [log_mul Mp.ne' Vp.ne',←id]
    have z := ((div_lt_iff₀ wp).mp vsmall).le
    have value : log (M:ℝ)+log (V:ℝ)≤(1/d+2)*workScale N := by
      change log (V:ℝ)≤1*workScale N at z
      have upper : log (M:ℝ)≤(1/d+1)*workScale N := vheight.2.2
      linarith only [z,upper]
    exact value.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans aBig) wp.le)

theorem priced {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p P Q r : ℕ,0<q → 0<p → 0<P → q≤alphabet mainD 2048 N →
    P≤alphabet mainD 2048 N → Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
    ∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
       (alphabet d (value R.width) N) Q r s,∀K : ℝ,0<K → K≤8*(alphabet d (value R.width) N:ℝ)^2 →
    (workScale N+rootScale N*levelY (exponent R N))/10≤
      15*log (AuxiliaryPointDensity.radius d N q Q r v)-
      33*log (((FifthSourceUnit.step Q r v).natAbs:ℝ)*K)-15*log (P:ℝ) := by
  let T := value R.child
  have tr := ratioBounds row
  have tl := tr.2.2.1
  have r := (lt_div_iff₀ (realRow row).2.1).mp tr.1
  change 2*T<1/d+d*value R.width at r
  have num : 33/d<24 := by norm_num [d,delta,units,OneNorm.Auxiliary.scale,OneNorm.Auxiliary.degreeScale]
  have room : (T+2)/10<15*d*value R.width-18/d := by
    change (96/100:ℝ)<T at tl
    have first : (T+2)/10<30*T-24 := by linarith only [tl]
    have second := sub_lt_sub (mul_lt_mul_of_pos_left r (by norm_num : (0:ℝ)<15)) num
    calc
      (T+2)/10 < 30*T-24 := first
      _ = 15*(2*T)-24 := by ring
      _ < 15*(1/d+d*value R.width)-33/d := second
      _ = _ := by ring
  have b := alphabetScale (childD R) T (posDegree R).1 (realRow row).2.1
  filter_upwards [AuxiliarySpectralReserve.axisFromBound row room,b.eventually (gt_mem_nhds (lt_add_one T)),
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0] with N law upper hn xn
  intro q p P Q r qp pp Pp qcap Pcap hQ hr s v hv K Kp Kcap
  have z := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hn).mp upper).le xn.le
  let Y := levelY (exponent R N)
  change rootScale N*Y≤rootScale N*((T+1)*H N) at z
  have a : (workScale N+rootScale N*Y)/10≤((T+2)/10)*workScale N := by
    change (rootScale N*H N+rootScale N*Y)/10≤((T+2)/10)*(rootScale N*H N)
    linarith only [z]
  exact a.trans (law q p P Q r qp pp Pp qcap Pcap hQ hr s v hv K Kp Kcap)

end AuxiliarySignedScales
#print axioms AuxiliarySignedScales.scales
#print axioms AuxiliarySignedScales.priced
