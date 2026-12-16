module

public import OriginalScalarScoreTypical
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The original finite rooted field pays the small-score
and two radial exceptions on the actual one-point progression. -/
noncomputable section
namespace OriginalMainScalarBad

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalSignedRootTape
open OriginalMainLocalCount FifthChildAlgebra ScalarConditioned GaussianFibres
open FifthOwnRationalPopulation (rootScale workScale scaleTop)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def test (N h : ℕ) (X : ℝ) (m : ℕ) : ℝ :=
  PhysicalScalarException.test h (IntegerPhaseDenominator.z N) (OriginalScalarScoreTypical.smallScore N)
    (OriginalMainProxyRadial.threshold N X) X (m:ℤ)

def rate (N : ℕ) : ℝ := (L N)^12/20000

theorem width : ∀ᶠ N : ℕ in atTop,∀ (e q h b : ℕ) (θ t : ℝ),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
    0<h → h≤M N*internalWidth N e → (internalWidth N e:ℝ)/2≤b →
    b≤ internalWidth N e → 0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let T := X/(8*(N.size:ℝ)^11)
    let Λ := (L N)^16
    0<T ∧ 0<X ∧ 2≤T/(h:ℝ) ∧ exp (4*Λ)*(h:ℝ)≤T ∧
      OriginalMainProxyRadial.threshold N X/T≤exp (-(Λ/2)) := by
  filter_upwards [MainInternalSpectral.margin,cutBounds,outerRange,OriginalMainProxyRadial.sizePrice,
    Ltop.eventually_ge_atTop 1000,IntegerInputScales.schedule 2,
    scaleTop.eventually_ge_atTop 2000,eventually_gt_atTop (0:ℕ),MainInternalRational.boxExcess]
    with N spectral cut outer size large sch ax np excess
  intro e q h b θ t elo ehi θp θU ne qp qU hp hV bL bU t0 t1 X T Λ
  have ⟨Xp,_,_⟩ := outer e q h b θ t elo ehi θp θU ne qp qU hp hV bL bU t0 t1
  obtain ⟨Y0,_,_⟩ := cut e θ θp ne ehi
  let a := rootScale N
  let V := internalWidth N e
  let W := workScale N
  let Y := logCut N e θ
  have hR : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Tp : 0<T := div_pos Xp (by positivity)
  have HL : Λ≤H N := sch.2.2.2.2.2.2.1
  have L1 : 1≤L N := by linarith only [large]
  have L2 : (L N)^2≤Λ := pow_le_pow_right₀ L1 (by decide)
  have huge : 1000*L N≤Λ := (mul_le_mul_of_nonneg_right large (zero_le_one.trans L1)).trans
    (by simpa only [pow_two] using L2)
  have Λ0 : 0≤Λ := (mul_nonneg (by norm_num) (zero_le_one.trans L1)).trans huge
  have H0 := Λ0.trans HL
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qSq : (q:ℝ)≤(V:ℝ)^2 := (log_le_log_iff qR (pow_pos Vp 2)).mp (by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    have h := excess e q qp qU
    change (979/1000:ℝ)*H N≤2*log (V:ℝ)-log (q:ℝ) at h
    linarith only [h,H0])
  have kFit : (1:ℝ)≤8*(V:ℝ)^2/q := (le_div_iff₀ qR).mpr (by linarith only [qSq,sq_nonneg (V:ℝ)])
  have sp := spectral e q h b 1 θ t 1 elo ehi θp ne qp qU hp hV bL bU t0 t1
    (by decide) (Nat.pow_pos (by decide)) zero_lt_one kFit
  simp only [Nat.cast_one,one_mul,mul_one,log_one,mul_zero,sub_zero] at sp
  have Wx : 2000*Λ≤W := by
    have p := mul_le_mul_of_nonneg_right ax H0
    change 2000*H N≤W at p
    exact (mul_le_mul_of_nonneg_left HL (by norm_num)).trans p
  have aY : 0≤a*Y := mul_nonneg (by linarith only [ax]) ((mul_nonneg (by norm_num : (0:ℝ)≤24/25) H0).trans Y0)
  have lh : 0≤log (h:ℝ) := log_nonneg (Nat.one_le_cast.mpr hp)
  change (W+a*Y)/10≤15*log X-33*log (h:ℝ) at sp
  have spread : W/150≤log X-log (h:ℝ) := by linarith only [sp,aY,lh]
  have jlog := (log_le_iff_le_exp j0).mpr size
  have log8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have hr : (h:ℝ)/T≤exp (-(4*Λ)) := (log_le_iff_le_exp (div_pos hR Tp)).mp (by
    dsimp only [T]
    rw [log_div hR.ne' Tp.ne',log_div Xp.ne' (by positivity : 8*(N.size:ℝ)^11≠0),
      log_mul (by norm_num : (8:ℝ)≠0) (pow_pos j0 11).ne',log_pow]
    push_cast
    linarith only [spread,jlog,log8,Wx,huge,large])
  have half : exp (-(4*Λ))≤(1/2:ℝ) := by
    rw [←exp_log (by norm_num : (0:ℝ)<1/2),exp_le_exp,
      log_div one_ne_zero (by norm_num : (2:ℝ)≠0),log_one]
    have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [huge,large,log2]
  have two : 2≤T/(h:ℝ) := (le_div_iff₀ hR).mpr (by
    have r := (div_le_iff₀ Tp).mp (hr.trans half)
    linarith only [r])
  have cap : exp (4*Λ)*(h:ℝ)≤T := by
    have z := (div_le_iff₀ Tp).mp hr
    rw [exp_neg,inv_mul_eq_div] at z
    have v := (le_div_iff₀ (exp_pos (4*Λ))).mp z
    simpa only [mul_comm] using v
  have zr : OriginalMainProxyRadial.threshold N X/T≤exp (-(Λ/2)) := by
    have eq : OriginalMainProxyRadial.threshold N X/T=32*(N.size:ℝ)^11*exp (-Λ) := by
      apply (div_eq_iff Tp.ne').mpr
      dsimp only [T,Λ,OriginalMainProxyRadial.threshold]
      field_simp [j0.ne'] <;> ring
    rw [eq,←exp_log (by norm_num : (0:ℝ)<32),←exp_log (pow_pos j0 11),←exp_add,←exp_add,log_pow,exp_le_exp]
    push_cast
    have l32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    linarith only [jlog,huge,large,l32]
  exact ⟨Tp,Xp,two,cap,zr⟩

theorem smoothing {n j : ℕ} (big : 2000≤(j:ℝ)) (small : n+2≤j)
    {a b σ : ℝ} (a0 : 0≤a) (ab : a≤b) (bp : 0<b) (vb : b≤σ/(2*j)) :
    let s := σ/sqrt (a^2+b^2)
    2≤s ∧ log (1024*((n+1:ℕ)+1:ℝ))≤Real.pi*s^2 := by
  intro s
  have jp : (0:ℝ)<j := by linarith only [big]
  have rootPos := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos bp))
  have bound : sqrt (a^2+b^2)≤2*b := by
    apply (sqrt_le_iff).mpr
    refine ⟨by linarith only [bp],?_⟩
    nlinarith only [pow_le_pow_left₀ a0 ab 2,sq_nonneg b]
  have vb' := (le_div_iff₀ (by positivity : (0:ℝ)<2*j)).mp vb
  have sLow : (j:ℝ)≤s := (le_div_iff₀ rootPos).mpr (by
    nlinarith only [vb',mul_le_mul_of_nonneg_left bound jp.le])
  have nn : (n:ℝ)+2≤j := by exact_mod_cast small
  have lp := log_le_sub_one_of_pos (show 0<1024*((n+1:ℕ)+1:ℝ) by positivity)
  have js := pow_le_pow_left₀ jp.le sLow 2
  have pi := le_mul_of_one_le_left (sq_nonneg s) (by linarith only [pi_gt_three] : 1≤Real.pi)
  have jp2 := mul_le_mul_of_nonneg_right big jp.le
  refine ⟨(by linarith only [big] : (2:ℝ)≤j).trans sLow,?_⟩
  push_cast at lp ⊢
  nlinarith only [nn,js,jp2,pi,lp,jp.le]

theorem observation (N h : ℕ) (X : ℝ) (u : ℤ) :
    test N h X u.natAbs=PhysicalScalarException.test h (IntegerPhaseDenominator.z N)
      (OriginalScalarScoreTypical.smallScore N) (OriginalMainProxyRadial.threshold N X) X u := by
  have n : (u.natAbs:ℤ).natAbs=u.natAbs := rfl
  have a : |((u.natAbs:ℤ):ℝ)|=|(u:ℝ)| := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg u.natAbs),Nat.cast_natAbs,Int.cast_abs]
  unfold test PhysicalScalarException.test PhysicalScalarException.event
  rw [n,a]

theorem original :
    ∀ᶠ N : ℕ in atTop,∀ (n e q y : ℕ) [Fact q.Prime],n+2=mainDegree N →
    baseBits N≤e → e≤firstBits N → 2<q → q≤2^e → ∀θ : ℝ,0<θ → θ≤69/20 → next N e θ≤e →
    ∀(A : BaseFamily N n) (Q : ℕ),Q∈fieldPrimes (M N) →
    ∀r : ℕ,r∈offsets (M N) → ∀s : ZMod q,admissible q Q r s →
    ∀v∈childBox q y (M N) (internalWidth N e) Q r s,
    let f := fieldForm A Q r
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X := ShortScorePhysicalWidth.outer N q h v.2 ((v.1:ℝ)/v.2)
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    0<finiteMass N.size σ E ∧ finiteMean N.size σ E
      (fun a => test N h X (FifthChildPointCase.value q Q r f v a))≤53*exp (-rate N) := by
  filter_upwards [width,OnePointAtInput.badMass,OriginalMainNearTape.transfer,
    OriginalMainRootedResidual.actualCenter,FifthChildAlgebra.actualRanges,FifthOwnSeparated.coefficientPrices,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,IntegerInputScales.powers 12,geometry,
    IntegerInputScales.schedule 2,eventually_gt_atTop (0:ℕ)]
    with N setup model tape centers ranges coeff big powers geo sched np
  intro n e q y prime deg elo ehi q2 qU θ θp θU ne A Q hQ r hr s hs v hv f h X σ E
  let V := internalWidth N e
  let t := (v.1:ℝ)/v.2
  let B := A Q hQ r hr
  have vd : PointData q y (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v hv
  let R := FifthChildAnyModulus.scalarRoot f q2 hs vd
  let S := FifthSourceIdealPair.scalarWidth n v σ
  let T : ℝ := X/(8*(N.size:ℝ)^11)
  let R₀ := 4*(N.size:ℝ)^11
  let z := OriginalMainProxyRadial.threshold N X
  let F := fun a : Fin (n+2)→ℤ => test N h X (FifthChildPointCase.value q Q r f v a)
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vd).ne'
  have hV := stepBound vd
  have bU := denominatorLe vd.denominator
  have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
  have t1' : t≤1 := t1.trans (by norm_num)
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vd.below
  obtain ⟨_Tp,Xp,Th,grid,trim⟩ := setup e q h v.2 θ t elo ehi θp θU ne prime.out.pos qU hp hV bL bU t0 t1'
  have z0 : 0≤z := mul_nonneg (mul_nonneg (by norm_num) Xp.le) (exp_pos _).le
  obtain ⟨rq,rh,rf,_,_⟩ := OriginalMainScalarObservation.actual f q2 hs vd
  change R.q=(q:ℤ) at rq
  change R.h.natAbs=h at rh
  change R.F=FieldIncidences.evaluation f v at rf
  have jpos : 0<N.size := (by decide : 0<2000).trans_le big
  have Jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr jpos
  have oneJ : (1:ℝ)≤N.size := Nat.one_le_cast.mpr jpos
  have Tc : PhysicalScalarException.width R S=T := by
    dsimp only [PhysicalScalarException.width,S,FifthSourceIdealPair.scalarWidth,T]
    rw [←Int.cast_abs,←Nat.cast_natAbs,rq,rh,Int.cast_natCast]
    dsimp only [X,ShortScorePhysicalWidth.outer]
    rw [←deg,show n+2-1=n+1 by omega]
    field_simp [Jp.ne',(Nat.cast_pos.mpr prime.out.pos : (0:ℝ)<q).ne']
    ring
  have fB : f=B.form := fieldForm_at A hQ hr
  have cent : |(R.F:ℝ)/(R.q:ℝ)|≤X/2 := by
    rw [rq,rf,Int.cast_natCast,fB]
    exact centers n q y Q r V B.c B.b s v deg prime.out.pos hQ hr vd B.anchor B.digits B.bits
  have cover : |(R.F:ℝ)/(R.q:ℝ)|+R₀*T≤X := by
    have eq : R₀*T=X/2 := by dsimp only [R₀,T];field_simp [Jp.ne'] <;> ring
    linarith only [cent,eq]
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
  have Vb : v.2≤parentV N := bU.trans ((widthRange elo ehi).2.trans ranges.widthHigh)
  have nSmall : n+2≤N.size := by rw [deg];exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have jr : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  have sp : (1:ℝ)≤σ := Nat.one_le_cast.mpr coeff.2.2.1
  obtain ⟨s2,sg⟩ := smoothing jr nSmall (Nat.cast_nonneg v.1)
    (Nat.cast_le.mpr vd.below.le) (Nat.cast_pos.mpr vb) (FifthOwnProxyLaw.sigmaBound Vb jr)
  obtain ⟨u,w,bez⟩ := vd.primitive.isCoprime
  have raw := model R n (v.1:ℤ) (v.2:ℤ) u w σ R₀ z X (Int.natCast_pos.mpr vb) bez sp (by positivity) z0
  simp only [Int.cast_natCast] at raw
  change _ → _ → 2≤PhysicalScalarException.width R S/(R.h.natAbs:ℝ) →
    exp (4*(L N)^16)*(R.h.natAbs:ℝ)≤PhysicalScalarException.width R S →
    z/PhysicalScalarException.width R S≤exp (-((L N)^16/2)) → _ →
    |(R.F:ℝ)/(R.q:ℝ)|+R₀*PhysicalScalarException.width R S≤X → _ at raw
  rw [Tc,rh] at raw
  have bound := raw s2 sg Th grid trim rad cover
  have eq := OriginalMainScalarObservation.rootLaw (σ:=(σ:ℝ)) f q2 hs vd (test N h X)
  change FibreWeights.conditioned (CoefficientLaw.raw σ) id E F=_ at eq
  simp_rw [observation] at eq
  have rawBound : FibreWeights.conditioned (CoefficientLaw.raw σ) id E F≤52*exp (-rate N) :=
    (le_abs_self _).trans (eq ▸ bound)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have trans := tape n q Q r deg q2 qY f s hs F (fun a => by
    dsimp only [F,test,PhysicalScalarException.test]
    split <;> norm_num)
  have Epos : 0<finiteMass N.size σ E :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr prime.out.pos))).trans_le trans.1
  have debt : (exp (-H N))^2≤exp (-rate N) := by
    have L1 : 1≤L N := by linarith only [sched.2.1]
    have P := (pow_le_pow_right₀ L1 (by decide : 12≤16)).trans sched.2.2.2.2.2.2.1
    have Q : 0≤(L N)^12 := pow_nonneg (zero_le_one.trans L1) _
    rw [pow_two,←exp_add,exp_le_exp]
    dsimp only [rate]
    linarith only [P,Q]
  have dif := (abs_le.mp trans.2.2).2
  change finiteMean N.size σ E F-FibreWeights.conditioned (CoefficientLaw.raw σ) id E F≤_ at dif
  refine ⟨Epos,?_⟩
  change finiteMean N.size σ E F≤_
  linarith only [rawBound,dif,debt]

end OriginalMainScalarBad
#print axioms OriginalMainScalarBad.original
