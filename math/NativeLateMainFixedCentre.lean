module

public import NativeLateMainFixedSite
public import NativeLateMainFixedCount
public import NativeLateMainFixedPopulation

@[expose] public section

/-! Astra 6.2. The denominator sum for a fixed tag and its exact
relative comparison with the physical scalar-density sum. -/
noncomputable section
namespace NativeLateMainFixedCentre

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards)
open NativeLateMainGeometry (childExponent)
open NativeLateMainFixedCount
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainDenominator (siteClose referenceSite cap pointRadius dividedAnchors atSite outerLog)
open MainRoutedSchedule (Tagged)
open scoped Classical BigOperators Topology
set_option maxRecDepth 21000
set_option maxHeartbeats 2800000

def shift (N : ℕ) : ℝ := 2*OriginalScalarScoreTypical.delta N

private theorem enclosure {m d z S C η : ℝ}
    (mp : 0<m) (dp : 0<d) (c0 : 0≤C) (e0 : 0≤η) (eh : η≤1/2)
    (zm : |z-m*d|≤η*(m*d)) (sm : |S-C*d|≤η*(C*d)) :
    (m*d)/2≤z ∧ z≤2*(m*d) ∧ |S/z-C/m|≤4*η*(C/m) := by
  have r0 := mul_pos mp dp
  have l := (abs_le.mp zm).1
  have h := (abs_le.mp zm).2
  have v := mul_le_mul_of_nonneg_right eh r0.le
  have low : (m*d)/2≤z := by linarith only [l,v]
  have high : z≤2*(m*d) := by linarith only [h,v,r0.le]
  have zp := (half_pos r0).trans_le low
  refine ⟨low,high,?_⟩
  have change : S/z-C/m=(m*(S-C*d)+C*(m*d-z))/(m*z) := by field_simp [mp.ne',zp.ne'];ring
  rw [change,abs_div,abs_of_pos (mul_pos mp zp)]
  apply (div_le_iff₀ (mul_pos mp zp)).mpr
  have a := abs_add_le (m*(S-C*d)) (C*(m*d-z))
  rw [abs_mul,abs_mul,abs_of_pos mp,abs_of_nonneg c0,abs_sub_comm (m*d) z] at a
  have w := add_le_add (mul_le_mul_of_nonneg_left sm mp.le) (mul_le_mul_of_nonneg_left zm c0)
  have eq : 4*η*(C/m)*(m*z)=(4*η*C)*z := by field_simp [mp.ne']
  rw [eq]
  have y := mul_le_mul_of_nonneg_left low (show 0≤4*η*C by positivity)
  linarith only [a,w,y,show m*(η*(C*d))+C*(η*(m*d))=4*η*C*(m*d/2) by ring]

private theorem summedReference (B : Finset ℕ) (F : ℕ→ℝ) (n M d ε : ℝ)
    (hn : 0≤n) (hm : 0<M) (h : ∀b∈B,|F b-d|≤ε*d) :
    |n*(∑b∈B,F b)/M-n*(B.card:ℝ)/M*d|≤ε*(n*(B.card:ℝ)/M*d) := by
  have h0 : 0≤n/M := div_nonneg hn hm.le
  have z : (∑ b∈B,F b)-(B.card:ℝ)*d=∑b∈B,(F b-d) := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have k : |(∑ b∈B,F b)-(B.card:ℝ)*d|≤(B.card:ℝ)*(ε*d) := by
    rw [z]
    have e := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=B) h)
    simpa only [sum_const,nsmul_eq_mul] using e
  rw [show n*(∑b∈B,F b)/M-n*(B.card:ℝ)/M*d=(n/M)*((∑b∈B,F b)-(B.card:ℝ)*d) by ring,
    abs_mul,abs_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_left k h0).trans_eq (by ring)
theorem pointwise {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (p : ℕ),Tagged N i p →
    let V:=sourceWidth k N i
    let m:=reference (y N) (M N) V p
    let c:=centre k N i p
    let d:=NativeLateMainDenominator.density k N i 1 V
    let C:=fun Q r=>(rationalPoints k N i p Q r).card
    let S:=densitySum k N i p
    let e:=shift N
    0<m ∧ exp (-(4/5:ℝ)*H N)≤d ∧ m*d/2≤c ∧ c≤2*(m*d) ∧
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      0≤S Q r ∧ S Q r≤2*d*(C Q r:ℝ) ∧
      |S Q r/c-(C Q r:ℝ)/m|≤4*e*((C Q r:ℝ)/m)) := by
  filter_upwards [NativeLateMainOwn.originalPopulation late rh,siteClose late rh,actualGuards late,
    dividedAnchors late rh 0 (by norm_num),IntegerInputScales.geometry,FifthOwnSeparated.coefficientPrices]
    with N pop close valid anchor geo sizes
  intro i p tag V m c d C S e
  have mp : 0<m := (pop i p tag).1
  obtain ⟨pp,s,band,pt⟩:=tag
  let g:=valid i s band
  have Vp : 0<V := Nat.pow_pos (by decide)
  have qY : 1≤childCeiling k N i := Nat.pow_pos (by decide)
  let a := referenceSite g V (div_le_self (Nat.cast_nonneg V) (by norm_num)) le_rfl
  have Xp := (outerLog (k:=k) (t:=a.t) sizes.1 a.pos Vp (by decide : 0<(1:ℕ))).1
  have dref : exp (-(4/5:ℝ)*H N)≤d := (anchor i 1 a.h a.b 1 a.t (atSite 1 a)
    (by decide) qY a.pos a.high a.left a.right a.t0 a.t1 (by decide) (Nat.pow_pos (by decide))
    (by rw [rpow_zero,mul_one];exact div_le_self Xp.le (by norm_num)) le_rfl).2.2.2.2
  have dp := (exp_pos _).trans_le dref
  have ep : 0≤e:=by
    change 0≤2*((D N)^(-(1/4:ℝ))/16)
    exact mul_nonneg (by norm_num) (div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num))
  have eh : e≤1/2:=by
    have z := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
    change 2*((D N)^(-(1/4:ℝ))/16)≤1/2
    linarith only [z]
  have atB (b : ℕ) (hb : b∈dens V) :
      |NativeLateMainDenominator.density k N i 1 b-d|≤e*d:=by
    have h := (denominatorData hb).2.1
    have low : (V:ℝ)/2≤b := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast (show V≤b*2 by omega))
    exact (close i 1 (by decide) qY (referenceSite g b low (denominatorLe hb)) a).2
  let n : ℝ := (nums (y N) (M N) V p).card
  let nD : ℝ := (dens V).card
  have M0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le g.fieldLarge)
  have mw : m=n*nD/(M N:ℝ) := rfl
  have cw : c=n*(∑b∈dens V,NativeLateMainDenominator.density k N i 1 b)/(M N:ℝ) := rfl
  have mz : |c-m*d|≤e*(m*d) := by
    rw [cw,mw]
    exact summedReference (dens V) (NativeLateMainDenominator.density k N i 1) n (M N:ℝ) d e (Nat.cast_nonneg _) M0 atB
  have base := enclosure mp dp (show (0:ℝ)≤0 by rfl) ep eh mz (S:=0) (by simp)
  refine ⟨mp,dref,base.1,base.2.1,?_⟩
  intro Q hQ r hr
  let P := rationalPoints k N i p Q r
  have atV (v : ℕ×ℕ) (hv : v∈P) :
      0≤atPoint k N i Q r v ∧ |atPoint k N i Q r v-d|≤e*d := by
    have vd : FifthChildAlgebra.PointData 1 (2*MainRoutedRational.lowEdge s) (M N) V Q r (0:ZMod 1) v := by
      with_reducible exact @NativeLateMainFixedSite.pointData k N p Q r s i g pp pt hQ hr v hv
    have both := close i 1 (by decide) qY (AuxiliaryEnvelopeAtPoint.site vd) a
    refine ⟨?_,both.2⟩
    unfold atPoint NativeLateMainProxyMoment.density
    exact PhysicalPointTest.refNonneg (.ordinary : PhysicalPointTest.Request (childExponent k N i))
      ⌊pointRadius k N 1 Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs
  have ck : |S Q r-(C Q r:ℝ)*d|≤e*((C Q r:ℝ)*d) := by
    change |(∑v∈P,atPoint k N i Q r v)-(P.card:ℝ)*d|≤_
    rw [show (P.card:ℝ)*d=(∑_v∈P,d) by simp only [sum_const,nsmul_eq_mul],←sum_sub_distrib]
    have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=P) (fun v hv=>(atV v hv).2))
    exact h.trans_eq (by simp only [sum_const,nsmul_eq_mul,C,P];ring)
  have S0 : 0≤S Q r:=sum_nonneg (fun v hv=>(atV v hv).1)
  have Smax : S Q r≤2*d*(C Q r:ℝ) := by
    have h := mul_le_mul_of_nonneg_right eh (mul_nonneg (Nat.cast_nonneg (C Q r)) dp.le)
    nlinarith only [(abs_le.mp ck).2,h,mul_nonneg (Nat.cast_nonneg (C Q r)) dp.le]
  exact ⟨S0,Smax,(enclosure mp dp (Nat.cast_nonneg (C Q r)) ep eh mz ck).2.2⟩

end NativeLateMainFixedCentre
