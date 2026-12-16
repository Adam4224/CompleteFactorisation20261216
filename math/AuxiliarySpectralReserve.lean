module

public import AuxiliaryClosePairs
public import MainInternalSpectralPair

@[expose] public section

/-! Astra 6.2. The lattice period, the Gaussian outer radius and an
extra prime division are paid on the same actual auxiliary point. -/
noncomputable section
namespace AuxiliarySpectralReserve
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryPrintedEndpoint
open FifthChildAlgebra
open scoped Topology Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

theorem widths : table.all (fun r=>decide (96*OneNorm.Auxiliary.scale<100*r.width))=true := by decide

theorem reserves {R : Row} (row : R∈table) : 8<15*d*value R.width-18/d := by
  have h := of_decide_eq_true (List.all_eq_true.mp widths R row)
  have w : (96:ℝ)*OneNorm.Auxiliary.scale<100*(R.width:ℝ) := by exact_mod_cast h
  have lw : (96/100:ℝ)<value R.width := by
    unfold value units
    push_cast
    apply (lt_div_iff₀ (by norm_num [OneNorm.Auxiliary.scale] : (0:ℝ)<OneNorm.Auxiliary.scale)).mpr
    linarith only [w]
  have c := mul_lt_mul_of_pos_left lw (mul_pos (by norm_num : (0:ℝ)<15) constants.1)
  have a : 8<15*d*(96/100)-18/d := by norm_num [d,delta,units,OneNorm.Auxiliary.scale,OneNorm.Auxiliary.degreeScale]
  linarith only [a,c]

def envelope (δ E : ℝ) (N : ℕ) :=
  15*(center δ E N-cost δ 2049 N)-
  33*(log (height δ N:ℝ)+3*log (alphabet δ E N:ℝ)+log 8)-15*(2049*H N)

theorem envelopeLimit {δ E : ℝ} (dp : 0<δ) (ep : 0<E) :
    Tendsto (fun N=>envelope δ E N/workScale N) atTop (𝓝 (15*δ*E-18/δ)) := by
  have vl := (alphabetScale δ E dp ep).mul timeFraction
  rw [mul_zero] at vl
  have vl' : Tendsto (fun N=>log (alphabet δ E N:ℝ)/workScale N) atTop (𝓝 0) := by
    apply vl.congr'
    filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    change (log (alphabet δ E N:ℝ)/H N)*(H N/workScale N)=_
    field_simp [hp.ne']
  have hl := heightScale δ dp
  have c := (workTop.inv_tendsto_atTop.const_mul (log 8))
  have z := (((centerScale δ E dp ep).sub (costScale δ 2049 dp)).const_mul 15).sub
    (((hl.add (vl'.const_mul 3)).add c).const_mul 33)
  have t := z.sub ((timeFraction.const_mul 2049).const_mul 15)
  simp only [mul_zero,sub_zero,add_zero] at t
  have eqn : 15*(1/δ+δ*E)-33*(1/δ)=15*δ*E-18/δ := by ring
  rw [eqn] at t
  exact t.congr fun N=>by dsimp only [envelope,Pi.inv_apply];ring

theorem axisFromBound {R : Row} (row : R∈table) {u : ℝ} (reserve : u<15*d*value R.width-18/d) :
    ∀ᶠ N : ℕ in atTop,∀q p P Q r : ℕ,0<q → 0<p → 0<P → q≤alphabet mainD 2048 N →
    P≤alphabet mainD 2048 N → Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
    ∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
       (alphabet d (value R.width) N) Q r s,∀K : ℝ,0<K → K≤8*(alphabet d (value R.width) N:ℝ)^2 →
    u*workScale N≤15*log (AuxiliaryPointDensity.radius d N q Q r v)-
       33*log (((FifthSourceUnit.step Q r v).natAbs:ℝ)*K)-15*log (P:ℝ) := by
  let E := value R.width
  have ep := (realRow row).1
  have env := (envelopeLimit constants.1 ep).eventually (lt_mem_nhds reserve)
  filter_upwards [env,AuxiliaryPointDensity.cap mainD 2048 constants.2.2.1 (by norm_num),
    eventually_gt_atTop (0:ℕ),workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0]
    with N lower cap np wp hp
  intro q p P Q r qp pp Pp qcap Pcap hQ hr s v hv K Kp Kcap
  let M := height d N
  let V := alphabet d E N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := AuxiliaryPointDensity.radius d N q Q r v
  have vv : PointData q (M*V) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physical s pp hQ hr hv)
  have mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have vp : 0<V := Nat.pow_pos (by decide)
  have h0 : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have heq : h=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [show h=(FifthSourceUnit.step Q r v).natAbs from rfl,stepHeight vv,Int.natAbs_mul];rfl
  have hc : M*V≤8*h := by rw [heq];have z := vv.heightLower;omega
  have hlow : (M:ℝ)*(V:ℝ)/8≤h := (div_le_iff₀ (by norm_num)).mpr (by
    have z : (M:ℝ)*(V:ℝ)≤8*(h:ℝ) := by exact_mod_cast hc
    linarith only [z])
  have hu : (h:ℝ)≤(M:ℝ)*V := by exact_mod_cast stepBound vv
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have bb := endpoint (δ:=d) (E:=E) (p:=1) np mp qp (by decide) h0 hlow hu bL (denominatorLe vv.denominator) t0
    (t1.trans (by norm_num)) (cap q qp qcap) (by simp only [Nat.cast_one,log_one];positivity)
  simp only [show (2048:ℝ)+1=2049 by norm_num,Nat.cast_one] at bb
  change 0<X/(1:ℝ) ∧ |log (X/(1:ℝ))-center d E N|≤cost d 2049 N at bb
  simp only [div_one] at bb
  have xl := (abs_le.mp bb.2).1
  have mr : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  have vr : 0<(V:ℝ) := Nat.cast_pos.mpr vp
  have hK := log_le_log (mul_pos (Nat.cast_pos.mpr h0) Kp)
     (mul_le_mul hu Kcap Kp.le (mul_nonneg mr.le vr.le))
  rw [log_mul (mul_pos mr vr).ne' (mul_pos (by norm_num) (pow_pos vr 2)).ne',
    log_mul mr.ne' vr.ne',log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ vr.ne'),log_pow] at hK
  have bl := (lt_div_iff₀ wp).mp lower
  change u*workScale N<envelope d E N at bl
  unfold envelope at bl
  change u*workScale N≤15*log X-33*log ((h:ℝ)*K)-15*log (P:ℝ)
  change u*workScale N<15*(center d E N-cost d 2049 N)-
    33*(log (M:ℝ)+3*log (V:ℝ)+log 8)-15*(2049*H N) at bl
  have pc := cap P Pp Pcap
  norm_num only [Nat.cast_ofNat] at hK
  linarith only [bl,pc,xl,hK]

theorem axis {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p P Q r : ℕ,0<q → 0<p → 0<P → q≤alphabet mainD 2048 N →
    P≤alphabet mainD 2048 N → Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
    ∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
       (alphabet d (value R.width) N) Q r s,∀K : ℝ,0<K → K≤8*(alphabet d (value R.width) N:ℝ)^2 →
    8*workScale N≤15*log (AuxiliaryPointDensity.radius d N q Q r v)-
       33*log (((FifthSourceUnit.step Q r v).natAbs:ℝ)*K)-15*log (P:ℝ) := axisFromBound row (reserves row)

end AuxiliarySpectralReserve
#print axioms AuxiliarySpectralReserve.axis
