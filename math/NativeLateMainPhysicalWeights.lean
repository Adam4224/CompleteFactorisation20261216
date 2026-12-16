module

public import NativeLateMainAnchors
public import NativeLateMainSaddleShift
public import MainRoutedMarked
public import AuxiliaryEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. The physical routed late-main density attached to one
denominator agrees with the actual point density up to the scalar shift
error. Its normalized weights have one fixed bounded range. -/
noncomputable section
namespace NativeLateMainDenominator

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainGeometry
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (rootScale scaleTop workScale timeTop)
open FifthHighBoxes (E)
open MainRoutedRational (lowEdge)
open MainRoutedSchedule (Bands)
open AuxiliaryOuterReferences (Site)
open FixedContentBand
open scoped Classical BigOperators Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000

def atSite {k N : ℕ} {i : Fin 5} (q : ℕ) (v : Site (M N) (sourceWidth k N i)) :=
  outer k N q v.h v.b v.t

private theorem floorLog {X : ℝ} (x0 : 0<⌊X⌋₊) :
    log X-log 2≤log (⌊X⌋₊:ℝ) ∧ log (⌊X⌋₊:ℝ)≤log X := by
  have h : 0<(⌊X⌋₊:ℝ) := Nat.cast_pos.mpr x0
  have h1 : 1≤(⌊X⌋₊:ℝ) := Nat.one_le_cast.mpr x0
  have xp : 0<X := by
    by_contra! h
    exact x0.ne' (Nat.floor_of_nonpos h)
  have b : X≤2*(⌊X⌋₊:ℝ) := by linarith only [h1,Nat.lt_floor_add_one X]
  have g := log_le_log xp b
  rw [log_mul (by norm_num) h.ne'] at g
  exact ⟨by linarith only [g],log_le_log h (Nat.floor_le xp.le)⟩

private theorem logRatioBound {k N q : ℕ} {i : Fin 5} (large : 64≤N.size) (qp : 0<q)
    (u v : Site (M N) (sourceWidth k N i))
    (u0 : 0<⌊atSite q u⌋₊) (v0 : 0<⌊atSite q v⌋₊) :
    log ((⌊atSite q u⌋₊:ℝ)/(⌊atSite q v⌋₊:ℝ))≤8+2*(mainDegree N:ℝ) := by
  let d := mainDegree N
  let V := sourceWidth k N i
  have dp : 0<d := ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have vu : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pu : 0<(u.b:ℝ) := (half_pos vu).trans_le u.left
  have pv : 0<(v.b:ℝ) := (half_pos vu).trans_le v.left
  have bL : (u.b:ℝ)≤2*(v.b:ℝ) := by
    have uH : (u.b:ℝ)≤V := Nat.cast_le.mpr u.right
    linarith only [uH,v.left]
  have bl := log_le_log pu bL
  rw [log_mul (by norm_num) pv.ne'] at bl
  have log2 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have bu : log (u.b:ℝ)-log (v.b:ℝ)≤1 := by linarith only [bl,log2]
  have hr : (u.h:ℝ)≤8*(v.h:ℝ) := by
    have n : (u.h:ℝ)≤(M N:ℝ)*(V:ℝ) := by exact_mod_cast u.high
    linarith only [n,v.low]
  have hLog := log_le_log (Nat.cast_pos.mpr u.pos) hr
  rw [log_mul (by norm_num) (Nat.cast_pos.mpr v.pos).ne'] at hLog
  have bv := mul_le_mul_of_nonneg_left bu (Nat.cast_nonneg (d-1): (0:ℝ)≤((d-1:ℕ):ℝ))
  have rowU := FifthHighEndpoint.rowUpper dp u.t0 u.t1
  have rowL := FifthHighEndpoint.rowLower dp v.t
  have pR := zero_lt_one.trans_le (FifthHighEndpoint.rowLower dp u.t)
  have logU := (log_le_log pR rowU).trans (log_le_sub_one_of_pos (Nat.cast_pos.mpr dp))
  have logL := log_nonneg rowL
  have C : ((d-1:ℕ):ℝ)≤d := Nat.cast_le.mpr (Nat.sub_le _ _)
  have A := (outerLog (k:=k) (t:=u.t) large u.pos (Nat.cast_pos.mp pu) qp).2
  have B := (outerLog (k:=k) (t:=v.t) large v.pos (Nat.cast_pos.mp pv) qp).2
  change log (atSite q u)=_ at A
  change log (atSite q v)=_ at B
  have X := (floorLog u0).2
  have Z := (floorLog v0).1
  rw [log_div (Nat.cast_pos.mpr u0).ne' (Nat.cast_pos.mpr v0).ne']
  dsimp only [d] at C bv logU logL
  linarith only [A,B,X,Z,bv,hLog,logU,logL,log2,C,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
    show ((mainDegree N-1:ℕ):ℝ)*(log (u.b:ℝ)-log (v.b:ℝ))=
      ((mainDegree N-1:ℕ):ℝ)*log (u.b:ℝ)-((mainDegree N-1:ℕ):ℝ)*log (v.b:ℝ) by ring]

theorem siteClose {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (q : ℕ),
      0<q → q≤childCeiling k N i →
      ∀u v : Site (M N) (sourceWidth k N i),
      let a := dens (childExponent k N i) ⌊atSite q u⌋₊ 1
      let b := dens (childExponent k N i) ⌊atSite q v⌋₊ 1
      0<b ∧ |a-b|≤2*OriginalScalarScoreTypical.delta N*b := by
  filter_upwards [dividedAnchors late rh 0 (by norm_num),NativeLateMainSaddleShift.shifted rh 16 (by norm_num),
    NativeLateMainGeometry.actual late,MainInternalPhysicalScale.bounds,geometry,
    scaleTop.eventually_ge_atTop 200,InputDegreeScale.sizeTop.eventually_ge_atTop 64] with
    N bounds shift geom phys g big large
  intro i q qp qc u v dA dB
  let e := childExponent k N i
  let a := rootScale N
  let Y := E e
  let A := ⌊atSite q u⌋₊
  let B := ⌊atSite q v⌋₊
  have info (s : Site (M N) (sourceWidth k N i)) := by
    let X := atSite q s
    have w := (outerLog (k:=k) (t:=s.t) large s.pos (by
      have bp : (sourceWidth k N i:ℝ)/2≤s.b := s.left
      exact Nat.cast_pos.mp ((half_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0<sourceWidth k N i))).trans_le bp)) qp).1
    exact bounds i q s.h s.b 1 s.t X qp qc s.pos s.high s.left s.right s.t0 s.t1
      (by decide) (Nat.pow_pos (by decide)) (by
        change X/(2*(((2^e:ℕ):ℝ)^(0:ℝ)))≤X
        rw [rpow_zero,mul_one]
        exact div_le_self w.le (by norm_num)) le_rfl
  have U := info u
  have V := info v
  have dAp : 0<dA := (exp_pos _).trans_le U.2.2.2.2
  have dBp : 0<dB := (exp_pos _).trans_le V.2.2.2.2
  let δ := OriginalScalarScoreTypical.delta N
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) (by norm_num)
  have δh : δ≤1/2 := (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    ((rpow_le_one_of_one_le_of_nonpos g.1 (by norm_num : -(1/4:ℝ)≤0)).trans (by norm_num))
  have Yold : OriginalUniformSignedScales.levelY e=Y := by dsimp only [OriginalUniformSignedScales.levelY,Y,E]; simp [log_pow]
  have yl : H N≤20*Y := by
    have t : 200*H N≤workScale N := mul_le_mul_of_nonneg_right big
      (mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) (zero_le_one.trans g.2.1))
    have w := (geom i).childLarge
    change workScale N/200≤Y at w
    have a0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) (zero_le_one.trans g.2.1)
    linarith only [t,w,a0]
  have yu : Y≤20*workScale N := by
    have z := (geom i).childSmall
    have w : 0≤workScale N := mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _)
      (mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) (zero_le_one.trans g.2.1))
    change Y≤_ at z
    linarith only [z,w]
  have yw : workScale N≤200*Y := by
    have z := (geom i).childLarge
    change workScale N/200≤Y at z
    linarith only [z]
  have pA : 0<A := U.1
  have pB : 0<B := V.1
  have bound (u v : Site (M N) (sourceWidth k N i)) :
      log ((⌊atSite q u⌋₊:ℝ)/(⌊atSite q v⌋₊:ℝ))≤16*a := by
    have r := logRatioBound large qp u v (info u).1 (info v).1
    have al : (200:ℝ)≤a := big
    have d := phys.degreeHigh
    change (mainDegree N:ℝ)≤(8301/10000:ℝ)*a at d
    linarith only [d,r,al]
  have price (U V : ℕ) (hp : 0<V) (hUV : V≤U)
      (h1 : a≤10*index e U 1) (h2 : index e U 1≤2*a)
      (logBound : log ((U:ℝ)/V)≤16*a)
      (p1 : 0<dens e V 1) (p2 : 0<dens e U 1) :
      |dens e V 1-dens e U 1|≤δ*dens e U 1 := by
    have a0 : 0≤a := by dsimp only [a];linarith only [big]
    exact shift e U V 1 hp hUV (by decide) (by linarith only [h1,a0]) (by linarith only [h2,a0])
      (Yold.symm ▸ yl) (Yold.symm ▸ yu) (Yold.symm ▸ yw) logBound p1 p2
  refine ⟨dBp,?_⟩
  rcases le_total A B with ab|ba
  · have h := price B A pA ab V.2.2.1 V.2.2.2.1 (bound v u) dAp dBp
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [δ0]) dBp.le)
  · have h := price A B pB ba U.2.2.1 U.2.2.2.1 (bound u v) dBp dAp
    change |dB-dA|≤δ*dA at h
    have lo := neg_le_of_abs_le h
    have pay := mul_le_mul_of_nonneg_right δh dAp.le
    have up : dA≤2*dB := by linarith only [lo,pay]
    rw [abs_sub_comm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left up δ0).trans_eq (by ring))

def referenceSite {k N : ℕ} {i : Fin 5} (g : Gates k N i s)
    (b : ℕ) (lo : (sourceWidth k N i:ℝ)/2≤b) (hi : b≤sourceWidth k N i) :
    Site (M N) (sourceWidth k N i) where
  h := M N*sourceWidth k N i
  b := b
  t := 0
  pos := Nat.mul_pos ((by decide : 0<32).trans_le g.fieldLarge) ((by decide : 0<32).trans_le g.widthLarge)
  low := by rw [Nat.cast_mul]; exact div_le_self (by positivity) (by norm_num)
  high := le_rfl
  left := lo
  right := hi
  t0 := le_rfl
  t1 := zero_le_one

theorem weights {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      0<cap k N i q.val ∧ ∀b∈childDenominators (sourceWidth k N i),
        (1/4:ℝ)≤normalizedWeight k N i q.val b ∧ |normalizedWeight k N i q.val b|≤1 := by
  filter_upwards [siteClose late rh,actualGuards late,geometry] with N close guard geo
  intro i s hs q hq
  let V := sourceWidth k N i
  let g := guard i s hs
  let d := density k N i q.val V
  let t := referenceSite g V (div_le_self (Nat.cast_nonneg V) (by norm_num)) le_rfl
  have cp := (close i q.val (incomingData q).1.pos hq t t).1
  have dp : 0<d := cp
  have capPos : 0<cap k N i q.val := mul_pos (by norm_num) dp
  refine ⟨capPos,?_⟩
  intro b hb
  have bL : (V:ℝ)/2≤b := by
    have h := (denominatorData hb).2.1
    have z : (V:ℝ)≤2*(b:ℝ) := by exact_mod_cast (show V≤2*b by omega)
    linarith only [z]
  let u := referenceSite g b bL (denominatorLe hb)
  have h := (close i q.val (incomingData q).1.pos hq u t).2
  change |density k N i q.val b-d|≤2*OriginalScalarScoreTypical.delta N*d at h
  have dr := (rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0))
  have δ : 2*OriginalScalarScoreTypical.delta N≤1/2 := by
    unfold OriginalScalarScoreTypical.delta
    linarith only [dr]
  have changeB := mul_le_mul_of_nonneg_right δ dp.le
  have lower : d/2≤density k N i q.val b := by linarith only [(abs_le.mp h).1,changeB]
  have upper : density k N i q.val b≤2*d := by linarith only [(abs_le.mp h).2,changeB,dp.le]
  have Wp : 0≤normalizedWeight k N i q.val b := div_nonneg ((half_pos dp).le.trans lower) capPos.le
  rw [abs_of_nonneg Wp]
  constructor
  · apply (le_div_iff₀ capPos).mpr
    change (1/4:ℝ)*(2*d)≤_
    linarith only [lower]
  · apply (div_le_iff₀ capPos).mpr
    rw [one_mul]
    exact upper

theorem pointClose {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,
      ∀v∈sourcePoints q.val (y N) (M N) (sourceWidth k N i) (lowEdge s) Q r t,
        |dens (childExponent k N i) ⌊pointRadius k N q.val Q r v⌋₊ 1-density k N i q.val v.2|≤
          (2*OriginalScalarScoreTypical.delta N)*density k N i q.val v.2 := by
  filter_upwards [siteClose late rh,actualGuards late] with N close guard
  intro i s hs q hq Q hQ r hr t v hv
  let V := sourceWidth k N i
  let P := lowEdge s
  let g := guard i s hs
  have near : v∈childBox q.val (2*P) (M N) V Q r t := MainRoutedMarked.sourceSubset g.tagAboveSmooth hQ hr t hv
  have info : FifthChildAlgebra.PointData q.val (2*P) (M N) V Q r t v :=
    FifthChildAlgebra.pointData t hQ hr near
  let u := AuxiliaryEnvelopeAtPoint.site info
  let t := referenceSite g v.2 u.left u.right
  exact (close i q.val (incomingData q).1.pos hq u t).2

end NativeLateMainDenominator
