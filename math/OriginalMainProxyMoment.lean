module

public import OriginalMainProxyRadial
public import Mathlib.Data.Nat.Size
public import OriginalMainScalarObservation
public import OriginalMainPhysicalVolume
public import OriginalUniformBandMix

@[expose] public section

/-! Astra 6.2. The clipped score has a bounded mean square at the true
physical observation, on the original finite field tape and its affine root. -/
noncomputable section
namespace OriginalMainProxyMoment

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalSignedRootTape
open OriginalUniformBandMix FifthChildAlgebra PhysicalPointTest ScalarConditioned GaussianFibres
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

def strip (z : ℝ) (m : ℕ) : ℝ := if (m:ℝ)≤z then 1 else 0

theorem stripBounds (z : ℝ) (m : ℕ) : 0≤strip z m ∧ strip z m≤1 := by
  unfold strip
  split <;> norm_num

theorem modelStrip (R : Root) (S z : ℝ) :
    let T := FifthSourceIdealPair.dividedWidth R S
    let h := R.h.natAbs
    let c := FifthSourceIdealPair.center R
    FibreWeights.mean (R.gaussianWeight S) (fun j => strip z (R.value j).natAbs)=
      GaussianContent.prob R.x₀ h T c (GaussianProxyMoment.low R.x₀ h z) := by
  intro T h c
  rw [OriginalMainScalarObservation.oriented R S (fun u => strip z u.natAbs)]
  unfold FibreWeights.mean GaussianContent.prob
  rw [_root_.tsum_subtype]
  congr 1
  apply tsum_congr
  intro i
  have s : i∈GaussianProxyMoment.low R.x₀ h z ↔
      ((PhysicalCentralRows.physical R.x₀ h i).natAbs:ℝ)≤z := by
    change |((GaussianContent.value R.x₀ h i:ℤ):ℝ)|≤z ↔ _
    rw [Nat.cast_natAbs,Int.cast_abs]
    rfl
  change GaussianContent.w R.x₀ h T c i * strip z (PhysicalCentralRows.physical R.x₀ h i).natAbs =
    (GaussianProxyMoment.low R.x₀ h z).indicator (GaussianContent.w R.x₀ h T c) i
  by_cases a : i∈GaussianProxyMoment.low R.x₀ h z
  · simp only [Set.indicator_of_mem a,strip,if_pos (s.mp a),mul_one]
  · simp only [Set.indicator_of_notMem a,strip,if_neg (fun B => a (s.mpr B)),mul_zero]

theorem idealStrip {n q y M V Q r : ℕ} [Fact q.Prime] {σ : ℝ} (sp : 1≤σ)
    (f : FieldIncidences.Form (n+2)) (q2 : 2<q) {s : ZMod q} (hs : admissible q Q r s)
    {v : ℕ×ℕ} (hv : PointData q y M V Q r s v)
    (fine : FifthSourceIdealPair.scalarError v σ<1)
    (factor : (1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)≤2)
    (z : ℝ) (z0 : 0≤z) :
    let R := FifthChildAnyModulus.scalarRoot f q2 hs hv
    let S := FifthSourceIdealPair.scalarWidth n v σ
    let T := FifthSourceIdealPair.dividedWidth R S
    let h := R.h.natAbs
    0<T → thetaError (T/h)≤1/2 →
    FibreWeights.conditioned (CoefficientLaw.raw σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun a => strip z (FifthChildPointCase.value q Q r f v a))≤4*((h:ℝ)/T+2*z/T) := by
  intro R S T h Tp flat
  let F := fun u : ℤ => strip z u.natAbs
  have range (u : ℤ) : 0≤F u ∧ F u≤1 := stripBounds _ _
  have Fn (u : ℤ) : |F u|≤1 := by rw [abs_of_nonneg (range u).1];exact (range u).2
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt hv.below
  obtain ⟨a,b,bez⟩ := hv.primitive.isCoprime
  have cap := R.conditionedLaw n (v.1:ℤ) (v.2:ℤ) a b (Int.natCast_pos.mpr vb) bez sp F Fn
  simp only [Int.cast_natCast] at cap
  have C := cap fine
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
    R.allowed (fun j => F (R.divide j))|≤
    |FibreWeights.mean (R.gaussianWeight S) (fun i => F (R.value i))|+_*
      FibreWeights.mean (R.gaussianWeight S) (fun i => |F (R.value i)|) at C
  simp_rw [abs_of_nonneg (range _).1] at C
  rw [OriginalMainScalarObservation.rootLaw f q2 hs hv (strip z)]
  have model := modelStrip R S z
  change FibreWeights.mean (R.gaussianWeight S) (fun j => F (R.value j))=_ at model
  rw [model] at C
  let c := FifthSourceIdealPair.center R
  let p := GaussianContent.prob R.x₀ h T c (GaussianProxyMoment.low R.x₀ h z)
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
    R.allowed (fun j => F (R.divide j))|≤|p|+_ *p at C
  have p0 : 0≤p := div_nonneg (tsum_nonneg fun _ => (exp_pos _).le) (tsum_nonneg fun _ => (exp_pos _).le)
  rw [abs_of_nonneg p0] at C
  have two : p+((1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
      (1-FifthSourceIdealPair.scalarError v σ)^(n+1)-1)*p≤2*p := by
    calc
      _ = ((1+FifthSourceIdealPair.scalarError v σ)^(n+1)/
        (1-FifthSourceIdealPair.scalarError v σ)^(n+1))*p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right factor p0
  have small := GaussianProxyMoment.strip R.x₀ h (Int.natAbs_pos.mpr R.hn) T c z Tp z0 flat
  exact (le_abs_self _).trans (C.trans (two.trans ((mul_le_mul_of_nonneg_left small (by norm_num)).trans_eq (by ring))))

theorem prices :
    ∀ᶠ N : ℕ in atTop,∀ (e q h b : ℕ) (θ t : ℝ), baseBits N≤e → e≤firstBits N →
    0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e → 0<h → h≤M N*internalWidth N e → h≤N →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let T : ℝ := X/(8*(N.size:ℝ)^11)
    let z := OriginalMainProxyRadial.threshold N X
    0<T ∧ 2≤T/(h:ℝ) ∧
    4*((h:ℝ)/T+2*z/T)+(exp (-H N))^2≤exp (-(18000*L N)) ∧
    2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
  filter_upwards [MainInternalSpectral.margin,cutBounds,outerRange,OriginalMainProxyRadial.sizePrice,
    Ltop.eventually_ge_atTop 10000000, IntegerInputScales.schedule 2,
    scaleTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ),MainInternalRational.boxExcess]
    with N spectral cut outer size large sch a1 np excess
  intro e q h b θ t elo ehi θp θU ne qp qU hp hV hN bL bU t0 t1 X T z
  have ⟨Xp,_,_⟩ := outer e q h b θ t elo ehi θp θU ne qp qU hp hV bL bU t0 t1
  obtain ⟨Y0,_,_⟩ := cut e θ θp ne ehi
  have hR : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Tp : 0<T := div_pos Xp (by positivity)
  have bpos : 0<b := by
    by_contra! bb
    have vpos : 0< internalWidth N e := by
      by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero] at hV;omega
    have b0 : (b:ℝ)=0 := by exact_mod_cast Nat.eq_zero_of_le_zero bb
    have vp : 0<(internalWidth N e:ℝ) := Nat.cast_pos.mpr vpos
    linarith only [half_pos vp,bL,b0]
  have V1 : (1:ℝ)≤ internalWidth N e := Nat.one_le_cast.mpr (bpos.trans_le bU)
  have HL : (L N)^16≤H N := sch.2.2.2.2.2.2.1
  have H0 : 0≤H N := (pow_nonneg (le_of_lt (show 0<L N by linarith only [large])) 16).trans HL
  have Vp : 0<(internalWidth N e:ℝ) := zero_lt_one.trans_le V1
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qSq : (q:ℝ)≤(internalWidth N e:ℝ)^2 := (log_le_log_iff qR (pow_pos Vp 2)).mp (by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    have a := excess e q qp qU
    linarith only [a,H0])
  have kFit : (1:ℝ)≤8*(internalWidth N e:ℝ)^2/q := (le_div_iff₀ qR).mpr (by
    linarith only [qSq,sq_nonneg (internalWidth N e:ℝ)])
  have sp := spectral e q h b 1 θ t 1 elo ehi θp ne qp qU hp hV bL bU t0 t1
    (by decide) (Nat.pow_pos (by decide)) zero_lt_one kFit
  simp only [Nat.cast_one,one_mul,mul_one,log_one,mul_zero,sub_zero] at sp
  have L1 : 1≤L N := by linarith only [large]
  have L2 : (L N)^2≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
  have huge : 10000000*L N≤(L N)^16 := (mul_le_mul_of_nonneg_right large (zero_le_one.trans L1)).trans
    (by simpa only [pow_two] using L2)
  have Wbig : 10000000*L N≤workScale N := (huge.trans HL).trans (le_mul_of_one_le_left H0 a1)
  have aY : 0≤rootScale N*logCut N e θ := mul_nonneg (zero_le_one.trans a1)
    ((mul_nonneg (by norm_num : (0:ℝ)≤24/25) H0).trans Y0)
  have lh : 0≤log (h:ℝ) := log_nonneg (Nat.one_le_cast.mpr hp)
  change _≤15*log X-33*log (h:ℝ) at sp
  have spread : workScale N/150≤log X-log (h:ℝ) := by linarith only [sp,aY,lh]
  have jlog := (log_le_iff_le_exp j0).mpr size
  have log8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have eH : (exp (-H N))^2≤exp (-(19000*L N)) := by
    rw [pow_two,←exp_add,exp_le_exp]
    linarith only [HL,huge,L1]
  have hr : (h:ℝ)/T≤exp (-(19000*L N)) := (log_le_iff_le_exp (div_pos hR Tp)).mp (by
    dsimp only [T]
    rw [log_div hR.ne' Tp.ne',log_div Xp.ne' (by positivity : 8*(N.size:ℝ)^11≠0),
      log_mul (by norm_num : (8:ℝ)≠0) (pow_pos j0 11).ne',log_pow]
    push_cast
    linarith only [spread,jlog,log8,Wbig,L1])
  have half : exp (-(19000*L N))≤(1/2:ℝ) := by
    rw [←exp_log (by norm_num : (0:ℝ)<1/2),exp_le_exp,
      log_div one_ne_zero (by norm_num : (2:ℝ)≠0),log_one]
    have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [L1,log2]
  have two : 2≤T/(h:ℝ) := (le_div_iff₀ hR).mpr (by
    have r := (div_le_iff₀ Tp).mp (hr.trans half)
    linarith only [r])
  have zr : z/T≤32*exp (-(19000*L N)) := by
    have eq : z/T=32*(N.size:ℝ)^11*exp (-(L N)^16) := by
      dsimp only [z,T,OriginalMainProxyRadial.threshold]
      field_simp [show X ≠ 0 from Xp.ne',j0.ne'] <;> ring
    rw [eq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [←exp_log (pow_pos j0 11),←exp_add,log_pow,exp_le_exp]
    push_cast
    linarith only [jlog,huge,L1]
  have debt : 261*exp (-(19000*L N))≤exp (-(18000*L N)) := by
    rw [←exp_log (by norm_num : (0:ℝ)<261),←exp_add,exp_le_exp]
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<261)
    linarith only [lg,L1]
  have hh : (h.size:ℝ)≤exp (3*L N) := (Nat.cast_le.mpr (Nat.size_le_size hN)).trans size
  have cap : 2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (exp_pos _).le).trans
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add,exp_le_exp]
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [lg,L1]
  have addDebt : 4*((h:ℝ)/T+2*z/T)+(exp (-H N))^2≤261*exp (-(19000*L N)) := by
    rw [mul_div_assoc (2:ℝ) z T]
    linarith only [hr,zr,eH]
  exact ⟨Tp,two,addDebt.trans debt,cap⟩

theorem rootMeanScale {d : ℕ} (j σ : ℕ) (E : Set (Fin d→ℤ))
    (c : ℝ) (f : (Fin d→ℤ)→ℝ) :
    finiteMean j σ E (fun a => c*f a)=c*finiteMean j σ E f := by
  have mask : E.indicator (fun a => c*f a)=(fun a => c*E.indicator f a) := by
    funext a
    by_cases h : a∈E <;> simp [Set.indicator,h]
  unfold finiteMean
  rw [mask]
  change FifthOwnFieldCount.finiteMean σ j d (fun a => c*E.indicator f a)/finiteMass j σ E=_
  rw [FifthOwnFieldCount.meanScale,mul_div_assoc]
  rfl

theorem rootMeanAdd {d : ℕ} (j σ : ℕ) (E : Set (Fin d→ℤ)) (f g : (Fin d→ℤ)→ℝ) :
    finiteMean j σ E (fun a => f a+g a)=finiteMean j σ E f+finiteMean j σ E g := by
  have mask : E.indicator (fun a => f a+g a)=(fun a => E.indicator f a+E.indicator g a) := by
    funext a
    by_cases h : a∈E <;> simp [Set.indicator,h]
  unfold finiteMean
  rw [mask]
  change FifthOwnFieldCount.finiteMean σ j d (fun a => E.indicator f a+E.indicator g a)/finiteMass j σ E=_
  rw [FifthOwnFieldCount.meanAdd,add_div]
  rfl

theorem point (rh : RiemannHypothesis) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q y Q r : ℕ) [Fact q.Prime],n+2=mainDegree N →
    baseBits N≤e → e≤firstBits N → 2<q → q≤2^e → ∀ θ : ℝ,0<θ → θ≤69/20 → next N e θ≤e →
    Q∈fieldPrimes (M N) → r∈offsets (M N) → ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),
    admissible q Q r s → ∀v∈childBox q y (M N) (internalWidth N e) Q r s,
    ∀o : Mode e (next N e θ) ω ω0,
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X := ShortScorePhysicalWidth.outer N q h v.2 ((v.1:ℝ)/v.2)
    let d := ref o.ask ⌊X⌋₊ h
    finiteMean N.size σ E
      (fun a => (OriginalMainProxyRadial.read N h o.ask X (FifthChildPointCase.value q Q r f v a))^2)≤65*d^2 := by
  filter_upwards [OriginalMainProxyRadial.near rh ω ω0,OriginalMainProxyCap.point rh ω ω0,prices,
    OriginalMainNearTape.transfer,OriginalMainPhysicalVolume.integerSize,FifthChildAlgebra.actualRanges,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 2000]
    with N near cap calibration tape integer ranges coeff big
  intro n e q y Q r prime deg elo ehi q2 qU θ θp θU ne hQ hr f s hs v hv o σ E h X d
  let V := internalWidth N e
  let t := (v.1:ℝ)/v.2
  have vd : PointData q y (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v hv
  let R := FifthChildAnyModulus.scalarRoot f q2 hs vd
  let S := FifthSourceIdealPair.scalarWidth n v σ
  let T : ℝ := X/(8*(N.size:ℝ)^11)
  let z := OriginalMainProxyRadial.threshold N X
  let A := fun a : Fin (n+2)→ℤ => OriginalMainProxyRadial.read N h o.ask X (FifthChildPointCase.value q Q r f v a)
  let B := fun a : Fin (n+2)→ℤ => strip z (FifthChildPointCase.value q Q r f v a)
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vd).ne'
  have hV := stepBound vd
  have bU := denominatorLe vd.denominator
  have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
  have t1' : t≤1 := t1.trans (by norm_num)
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vd.below
  have Vpos : 0<V := vb.trans_le bU
  have kcap : 1≤2*V^2 := by have z : 0<V^2 := Nat.pow_pos Vpos;omega
  have hN := (integer e h 1 θ elo ehi θp θU ne hp hV (by decide) kcap).1
  have ⟨Tp,Th,paid,poly⟩ := calibration e q h v.2 θ t elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1'
  have z0 : 0≤z := by
    have Xp : 0<X := by
      change 0<X/(8*(N.size:ℝ)^11) at Tp
      have k := (lt_div_iff₀ (show (0:ℝ)<8*(N.size:ℝ)^11 by positivity)).mp Tp
      simpa only [zero_mul] using k
    exact mul_nonneg (mul_nonneg (by norm_num) Xp.le) (exp_pos _).le
  obtain ⟨rq,rh,_,_,_⟩ := OriginalMainScalarObservation.actual f q2 hs vd
  change R.q=(q:ℤ) at rq
  change R.h.natAbs=h at rh
  have jpos : 0<N.size := (by decide : 0<2000).trans_le big
  have Tc : FifthSourceIdealPair.dividedWidth R S=T := by
    dsimp only [S,FifthSourceIdealPair.dividedWidth,FifthSourceIdealPair.scalarWidth,T]
    rw [rq,rh,Int.cast_natCast]
    dsimp only [X,ShortScorePhysicalWidth.outer]
    rw [←deg,show n+2-1=n+1 by omega]
    field_simp [(Nat.cast_pos.mpr jpos : (0:ℝ)<N.size).ne',(Nat.cast_pos.mpr prime.out.pos : (0:ℝ)<q).ne']
    ring
  have Vb : v.2≤parentV N := bU.trans ((widthRange elo ehi).2.trans ranges.widthHigh)
  have nSmall : n+2≤N.size := by rw [deg];exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have jr : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  have sp : (1:ℝ)≤σ := Nat.one_le_cast.mpr coeff.2.2.1
  have fit := FifthOwnProxyLaw.kernelFactor jr nSmall (Nat.cast_nonneg v.1)
    (Nat.cast_le.mpr vd.below.le) (Nat.cast_pos.mpr vb) (FifthOwnProxyLaw.sigmaBound Vb jr)
  have flat : thetaError (T/h)≤1/2 :=
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) Th).trans GaussianContent.flatTwo
  have ideal := idealStrip sp f q2 hs vd fit.1 fit.2 z z0
  dsimp only at ideal
  change 0<FifthSourceIdealPair.dividedWidth R S →
    thetaError (FifthSourceIdealPair.dividedWidth R S/(R.h.natAbs:ℝ))≤1/2 → _ at ideal
  rw [Tc,rh] at ideal
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have tape' := tape n q Q r deg q2 qY f s hs B (fun a => by
    have z := stripBounds z (FifthChildPointCase.value q Q r f v a)
    exact (abs_of_nonneg z.1).le.trans z.2)
  have Epos : 0<finiteMass N.size σ E := (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr prime.out.pos))).trans_le tape'.1
  have x := (abs_le.mp tape'.2.2).2
  change finiteMean N.size σ E B-FibreWeights.conditioned (CoefficientLaw.raw σ) id E B≤_ at x
  have Bmean : finiteMean N.size σ E B≤exp (-(18000*L N)) := by
    have i := ideal Tp flat
    change FibreWeights.conditioned (CoefficientLaw.raw σ) id E B≤4*((h:ℝ)/T+2*z/T) at i
    change 4*((h:ℝ)/T+2*z/T)+(exp (-H N))^2≤exp (-(18000*L N)) at paid
    linarith only [x,i,paid]
  have pointwise (a : Fin (n+2)→ℤ) : (A a)^2≤64*d^2+(exp (18000*L N)*d^2)*B a := by
    let m := FifthChildPointCase.value q Q r f v a
    have c := cap e q h v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1' m
    have A0 : 0≤A a := c.2.1
    have d0 : 0≤d := refNonneg _ _ _
    by_cases low : (m:ℝ)≤z
    · have Az : A a≤exp (9000*L N)*d := c.2.2.trans (mul_le_mul_of_nonneg_right poly d0)
      have sq := pow_le_pow_left₀ A0 Az 2
      have BB : B a=1 := if_pos low
      rw [BB,mul_one]
      calc
        _ ≤ (exp (9000*L N)*d)^2 := sq
        _ = exp (18000*L N)*d^2 := by rw [mul_pow,pow_two (exp _),←exp_add];congr 2;ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _))
    · have Az : A a≤8*d := near e q h v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1' m (lt_of_not_ge low)
      have BB : B a=0 := if_neg low
      rw [BB,mul_zero,add_zero,←show (8*d)^2=64*d^2 by ring]
      exact pow_le_pow_left₀ A0 Az 2
  have final := rootMeanMono coeff.2.2.1 jpos E Epos.le pointwise
  rw [rootMeanAdd,rootMeanConst E Epos,rootMeanScale] at final
  have ex := mul_le_mul_of_nonneg_left Bmean (mul_nonneg (exp_pos (18000*L N)).le (sq_nonneg d))
  have eq : exp (18000*L N)*d^2*exp (-(18000*L N))=d^2 := by
    rw [mul_right_comm,←exp_add]
    simp
  rw [eq] at ex
  change finiteMean N.size σ E (fun a => (A a)^2)≤65*d^2
  change finiteMean N.size σ E (fun a => (A a)^2)≤64*d^2+exp (18000*L N)*d^2*finiteMean N.size σ E B at final
  linarith only [final,ex]


/-- All the terms are observed on a single coefficient tape and its common root event. -/
theorem sumMoment {ι : Type*} {d j σ : ℕ} (E : Set (Fin d→ℤ)) (jp : 0<j) (sp : 0<σ)
    (S : Finset ι) (δ : ι→ℝ) (A : ι→(Fin d→ℤ)→ℝ) (E0 : 0≤finiteMass j σ E)
    (δp : ∀i∈S,0<δ i) (A2 : ∀i∈S,finiteMean j σ E (fun a => (A i a)^2)≤65*(δ i)^2) :
    finiteMean j σ E (fun a => (∑i∈S,A i a)^2)≤65*(∑i∈S,δ i)^2 := by
  let δS := ∑i∈S,δ i
  have δS0 : 0≤δS := sum_nonneg fun i im => (δp i im).le
  have cauchy (a : Fin d→ℤ) : (∑i∈S,A i a)^2≤δS*(∑i∈S,(1/δ i)*(A i a)^2) := by
    let f := fun i => sqrt (δ i)
    let g := fun i => A i a/sqrt (δ i)
    have xy : (∑i∈S,f i*g i)=∑i∈S,A i a := sum_congr rfl fun i im => by
      dsimp only [f,g]
      rw [mul_comm,div_mul_cancel₀ _ (sqrt_pos.2 (δp i im)).ne']
    have xx : (∑i∈S,(f i)^2)=δS := sum_congr rfl fun i im => sq_sqrt (δp i im).le
    have yy : (∑i∈S,(g i)^2)=∑i∈S,(1/δ i)*(A i a)^2 := sum_congr rfl fun i im => by
      dsimp only [g]
      rw [div_pow,sq_sqrt (δp i im).le,one_div,mul_comm,div_eq_mul_inv]
    have bound := sum_mul_sq_le_sq_mul_sq S f g
    rw [xy,xx,yy] at bound
    exact bound
  have upper := rootMeanMono sp jp E E0 cauchy
  rw [rootMeanScale,rootMeanSum] at upper
  apply upper.trans
  have each (i : ι) (im : i∈S) :
      finiteMean j σ E (fun a => (1/δ i)*(A i a)^2)≤65*δ i := by
    rw [rootMeanScale]
    have price := mul_le_mul_of_nonneg_left (A2 i im) (one_div_nonneg.mpr (δp i im).le)
    exact price.trans_eq (by field_simp [(δp i im).ne'] <;> ring)
  exact (mul_le_mul_of_nonneg_left (sum_le_sum each) δS0).trans_eq (by rw [←mul_sum];ring)


/-- The mean square of the proxy sum on the entire actual child box. -/
theorem field (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q y Q r : ℕ) [Fact q.Prime],n+2=mainDegree N →
    baseBits N≤e → e≤firstBits N → 2<q → q≤2^e → ∀ θ : ℝ,0<θ → θ≤69/20 → next N e θ≤e →
    Q∈fieldPrimes (M N) → r∈offsets (M N) → ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),
    admissible q Q r s → ∀o : Mode e (next N e θ) ω ω0,
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let S := childBox q y (M N) (internalWidth N e) Q r s
    let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
    let X := fun v : ℕ×ℕ => ShortScorePhysicalWidth.outer N q (h v) v.2 ((v.1:ℝ)/v.2)
    let δ := fun v : ℕ×ℕ => ref o.ask ⌊X v⌋₊ (h v)
    let A := fun (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) =>
      OriginalMainProxyRadial.read N (h v) o.ask (X v) (FifthChildPointCase.value q Q r f v a)
    finiteMean N.size σ E (fun a => (∑v∈S,A v a)^2)≤65*(∑v∈S,δ v)^2 := by
  filter_upwards [point rh ω ω0,OriginalMainCalibration.outerReference rh grh ω ω0,
    OriginalMainPhysicalVolume.integerSize,OriginalMainNearTape.transfer,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 1]
    with N moment density integer tape coeff big
  intro n e q y Q r prime deg elo ehi q2 qU θ θp θU ne hQ hr f s hs o σ E S h X δ A
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have lower := (tape n q Q r deg q2 qY f s hs (fun _ => 0) (fun _ => by norm_num)).1
  have E0 : 0≤finiteMass N.size σ E :=
    (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg q))).trans lower
  refine sumMoment E big coeff.2.2.1 S δ A E0 (fun v hv => ?_) (fun v hv => ?_)
  · let V := internalWidth N e
    let t := (v.1:ℝ)/v.2
    have vd : PointData q y (M N) V Q r s v := by
      with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v hv
    have hp : 0<h v := Int.natAbs_pos.mpr (stepPositive vd).ne'
    have hV := stepBound vd
    have bU := denominatorLe vd.denominator
    have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
    have t1' : t≤1 := t1.trans (by norm_num)
    have vp : 0<V := ((Nat.zero_le _).trans_lt vd.below).trans_le bU
    have kcap : 1≤2*V^2 := by have z : 0<V^2 := Nat.pow_pos vp;omega
    have hN := (integer e (h v) 1 θ elo ehi θp θU ne hp hV (by decide) kcap).1
    have dL := (density e q (h v) v.2 θ t o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0 t1').2.1
    exact (exp_pos _).trans_le dL
  · exact moment n e q y Q r deg elo ehi q2 qU θ θp θU ne hQ hr f s hs v hv o

end OriginalMainProxyMoment
#print axioms OriginalMainProxyMoment.point
#print axioms OriginalMainProxyMoment.field
