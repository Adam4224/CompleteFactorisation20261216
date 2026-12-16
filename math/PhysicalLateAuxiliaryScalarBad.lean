module

public import PhysicalLateAuxiliarySignedPair
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Data.Nat.Size
public import AuxiliaryScalarBad
import all AuxiliaryScalarBad

@[expose] public section

/-! Astra 6.2. All scalar exceptions on the original coefficient tape of the generated limiting rows. -/
noncomputable section
namespace PhysicalLateAuxiliaryScalarBad
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra GaussianFibres
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open LateAuxiliarySchedule LateAuxiliaryWindow
open OriginalMainCalibration OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open AuxiliaryFiniteTransfer (finite ideal)
open AuxiliarySquareExpansion (mass)
open OriginalMainScalarBad (test rate)
open private scalarObservation from AuxiliaryScalarBad
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 5700000

theorem original {idx : ℕ} (late : 12≤ idx) {R : Row} (row : R∈table idx) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q r : ℕ) [NeZero q],n+2=fieldDegree idx N → 0<p →
    (q=1 ∨ q.Prime ∧ baseCut idx N≤q) → LateAuxiliaryDensity.requests idx R N q p →
    Q∈fieldPrimes (fieldHeight idx N) → r∈offsets (fieldHeight idx N) →
    ∀(B₂ : Polynomial (ZMod 2)) (base : FifthIncomingPublic.BaseFamily N n (fieldHeight idx N) B₂),
    ∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
    ∀v∈AuxiliaryTaggedPoints.points q p (baseCut idx N) (fieldHeight idx N)
      (widthAt idx R N) Q r s,
    let f := base.form Q r
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X := AuxiliaryPointDensity.radius (du idx) N q Q r v
    0<mass (Q:=Q) (r:=r) N f s ∧
    finite (Q:=Q) (r:=r) N f s (fun c=>test N h X (FifthChildPointCase.value q Q r f v c))≤
      53*exp (-rate N) := by
  obtain ⟨bp,dp,_⟩:=LateAuxiliaryDensity.scalePos late R
  have du2 : du idx<2:=by unfold du;linarith only [(baseRange late).2]
  have hRow:=LateAuxiliaryRows.all late R row
  have wp:=(bp.trans_le hRow.childLower).trans hRow.room
  filter_upwards [AuxiliaryScalarBad.widthPrice,OnePointAtInput.badMass,PhysicalAuxiliaryBaseCenter.center (du idx) dp du2,
    PhysicalLateAuxiliarySpectrum.priced late row,PhysicalLateAuxiliaryScaleBounds.actual late row,LateAuxiliaryDensity.requestCaps late row,
    PhysicalAuxiliaryLatticeTail.room (du idx) R.width dp wp,LateAuxiliaryRootLaw.guards late,
    LateAuxiliaryRootLaw.finite late,OriginalSignedRootTape.precisionRate 1 (by norm_num),
    (AuxiliaryRationalReference.alphTop mainD (base idx) (by norm_num [mainD]) bp).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,IntegerInputScales.powers 12,geometry,
    IntegerInputScales.schedule 2,eventually_gt_atTop (0:ℕ)]
    with N setup model centers spec scales caps noiseRoom guard transfer precision qmin big powers geo sched np
  intro n q p Q r inst deg pp kind req hQ hr B₂ base s adm v hv f h X
  let M := fieldHeight idx N
  let V := widthAt idx R N
  let y := baseCut idx N
  let σ := noise N
  let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let T := X/(8*(N.size:ℝ)^11)
  let R₀ := 4*(N.size:ℝ)^11
  let z := OriginalMainProxyRadial.threshold N X
  let F := fun c=>test N h X (FifthChildPointCase.value q Q r f v c)
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)

  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have bU := denominatorLe vv.denominator
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vv.below
  have qp := NeZero.pos q
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qY := (caps q p qp pp req).2.1
  have P1 : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have K1 : (1:ℝ)≤8*(V:ℝ)^2 := by
    have z : (1:ℝ)≤(V:ℝ)^2 := one_le_pow₀ (n := _) (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)))
    linarith only [z]
  have spectral := spec q p 1 Q r qp pp (by decide) qY P1 hQ hr s v hv 1 zero_lt_one K1
  change (workScale N+rootScale N*levelY (exponent idx R N))/10≤15*log X-33*log ((h:ℝ)*1)-15*log ((1:ℕ):ℝ) at spectral
  simp only [Nat.cast_one,log_one,mul_zero,sub_zero,mul_one] at spectral
  have Y0 : 0≤levelY (exponent idx R N) := (mul_nonneg (by norm_num) H0).trans scales.1
  have ay : 0≤rootScale N*levelY (exponent idx R N) :=
    mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) Y0
  have lh := log_nonneg (Nat.one_le_cast.mpr hp)
  have spread : workScale N/150≤log X-log (h:ℝ) := by linarith only [spectral, ay, lh]
  have j0 : 0<N.size := (by decide : 0<2000).trans_le big
  have jr : 0<(N.size:ℝ) := Nat.cast_pos.mpr j0
  have sp : 1≤(σ:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have Sr : 0<S := by
    dsimp only [S,FifthSourceIdealPair.scalarWidth]
    exact mul_pos (zero_lt_one.trans_le sp) (mul_pos (pow_pos (Nat.cast_pos.mpr vb) _)
      (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have Xeq : X=8*(N.size:ℝ)^11*(S*(h:ℝ)/q) := by
    dsimp only [X,AuxiliaryPointDensity.radius,outer,S,FifthSourceIdealPair.scalarWidth]
    rw [show degree (du idx) N=n+2 from deg.symm,show n+2-1=n+1 by omega]
    ring
  have Xp : 0<X := Xeq ▸ mul_pos (mul_pos (by norm_num) (pow_pos jr _))
    (div_pos (mul_pos Sr (Nat.cast_pos.mpr hp)) qr)
  have Teq : T=S*(h:ℝ)/q := by
    dsimp only [T]
    rw [Xeq]
    field_simp [jr.ne'] <;> ring
  have ⟨_Tp,Th,grid,trim⟩ := setup h X hp Xp spread
  let degSmall := (guard q qp qY).2.1

  have bnoise : (v.2:ℝ)≤(σ:ℝ)/(2*N.size) := by
    have Vp : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have hroot : (2:ℝ)≤sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have vbound : (v.2:ℝ)≤(V:ℝ)^2 := (Nat.cast_le.mpr bU).trans (le_self_pow₀ Vp (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jr)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right vbound (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot jr.le) (by positivity)
      _ ≤ _ := noiseRoom
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun k=>⟨k.1,qmin.trans_le k.2⟩)
  obtain ⟨R,rq,rh₀,rf,equality⟩ := scalarObservation (N:=N) f s vv qKind adm
  have rh : R.h.natAbs=h := by
    change _=(FifthSourceUnit.step Q r v).natAbs
    rw [rh₀,FifthSourceUnit.step,Int.natAbs_neg]
  have Tc : PhysicalScalarException.width R S=T := by
    dsimp only [PhysicalScalarException.width]
    rw [←Int.cast_abs,←Nat.cast_natAbs,rh,rq,Int.cast_natCast,Teq]
  obtain ⟨anchor,digits,bits,_eval,_poly⟩ := base.valid Q hQ r hr
  have cent : |(R.F:ℝ)/(R.q:ℝ)|≤X/2 := by
    rw [rq,rf,Int.cast_natCast]
    change |(FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) v:ℝ)/q|≤X/2
    rw [FifthSourcePairCase.evaluate,deg]
    exact centers q (max y p) V Q r (base.c Q r) (base.e Q r) s v qp hQ hr vv (by simpa only [←show n+2=degree (du idx) N from deg] using anchor) (by simpa only [←show n+2=degree (du idx) N from deg] using digits) bits
  have cover : |(R.F:ℝ)/(R.q:ℝ)|+R₀*T≤X := by
    have eq : R₀*T=X/2 := by dsimp only [R₀,T];field_simp [jr.ne'] <;> ring
    linarith only [cent,eq]
  have Jp := jr
  have oneJ : (1:ℝ)≤N.size := Nat.one_le_cast.mpr j0

  have jL : (L N)^12≤N.size := by
    have la := zero_lt_one.trans_le geo.2.1
    have p := log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr (Nat.lt_size_self N).le)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at p
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have ln : log (N:ℝ)≤(N.size:ℝ) := p.trans (by nlinarith only [lg,Jp.le])
    have da : rootScale N≤D N := by
      change (D N)^(1/3:ℝ)≤D N
      nth_rw 2 [←rpow_one (D N)]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have dJ : D N≤N.size := (div_le_iff₀ la).mpr (by
      have h := le_mul_of_one_le_right Jp.le geo.2.1
      exact ln.trans h)
    exact powers.trans (da.trans dJ)
  have rad : rate N≤Real.pi*R₀^2/2 := by
    have l := jL.trans (le_self_pow₀ oneJ (by decide : (22:ℕ)≠0))
    have p : 1≤Real.pi := by linarith only [Real.pi_gt_three]
    have q := mul_le_mul_of_nonneg_right p (pow_nonneg Jp.le 22)
    have id : R₀^2=16*(N.size:ℝ)^22 := by dsimp only [R₀];rw [mul_pow,←pow_mul];norm_num
    rw [id]
    have L0 : 0≤(L N)^12 := pow_nonneg (by linarith only [sched.2.1]) _
    dsimp only [rate]
    linarith only [l,q,L0]
  have jr' : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  obtain ⟨s2,sg⟩ := OriginalMainScalarBad.smoothing jr' (deg.symm ▸ degSmall)
    (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) (Nat.cast_pos.mpr vb) bnoise
  obtain ⟨u,w,bez⟩ := vv.primitive.isCoprime
  have z0 : 0≤z := by dsimp only [z,OriginalMainProxyRadial.threshold];positivity
  have raw := model R n (v.1:ℤ) (v.2:ℤ) u w σ R₀ z X (Int.natCast_pos.mpr vb) bez sp (by positivity) z0
  simp only [Int.cast_natCast] at raw
  change _ → _ → 2≤PhysicalScalarException.width R S/(R.h.natAbs:ℝ) →
    exp (4*(L N)^16)*(R.h.natAbs:ℝ)≤PhysicalScalarException.width R S →
    z/PhysicalScalarException.width R S≤exp (-((L N)^16/2)) → _ →
    |(R.F:ℝ)/(R.q:ℝ)|+R₀*PhysicalScalarException.width R S≤X → _ at raw
  rw [Tc,rh] at raw
  have bound := raw s2 sg Th grid trim rad cover
  have eq := equality (test N h X)
  change ideal (Q:=Q) (r:=r) N f s F=_ at eq
  simp_rw [OriginalMainScalarBad.observation] at eq
  have rawBound : ideal (Q:=Q) (r:=r) N f s F≤52*exp (-rate N) :=
    (le_abs_self _).trans (eq ▸ bound)
  have data := transfer n q Q r deg qY qKind f s adm F (fun x=>by
    dsimp only [F,test,PhysicalScalarException.test]
    split <;> norm_num)
  have mp : 0<mass (Q:=Q) (r:=r) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) qr)).trans_le data.1
  have rounded := precision q qp (guard q qp qY).2.2.1 (exp (-H N)) (by rw [neg_mul,one_mul])
  have loss : 16*(q:ℝ)*exp (-(N.size:ℝ)^10)≤exp (-rate N) := by
    apply rounded.trans
    have p := rpow_le_one_of_one_le_of_nonpos geo.1 (by
      have z := sched.2.2.2.2.1
      linarith only [z] : -8*B N≤0)
    refine (mul_le_of_le_one_right (sq_nonneg _) p).trans ?_

    have L1 : 1≤L N := by linarith only [sched.2.1]
    have P := (pow_le_pow_right₀ L1 (by decide : 12≤16)).trans sched.2.2.2.2.2.2.1
    have Q : 0≤(L N)^12 := pow_nonneg (zero_le_one.trans L1) _
    rw [pow_two,←exp_add,exp_le_exp]
    dsimp only [rate]
    linarith only [P,Q]
  have dif := (abs_le.mp data.2.2).2
  change finite (Q:=Q) (r:=r) N f s F-ideal (Q:=Q) (r:=r) N f s F≤_ at dif
  refine ⟨mp,?_⟩
  change finite (Q:=Q) (r:=r) N f s F≤_
  linarith only [rawBound,dif,loss]

end PhysicalLateAuxiliaryScalarBad
#print axioms PhysicalLateAuxiliaryScalarBad.original
