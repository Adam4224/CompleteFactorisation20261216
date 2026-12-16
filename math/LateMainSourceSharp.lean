module

public import LateInternalEndpoint
public import NativeLateMainOwnMean
public import MainInternalQuotaDensity
public import LateMainSourceCleanPoint

@[expose] public section

/-! Astra 6.2. The sharp high-transition price of the actual q=1
integer site norms in all five late main source windows. -/
noncomputable section
namespace LateMainSourceSharp
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Tagged route)
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open FifthHighBoxes (E)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards levelBits proposal theta step)
open NativeLateMainGeometry (sourceExponent childExponent)
open NativeLateMainDenominator (outer)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (atPoint observed densitySum)
open NativeLateMainOwnMean (coefficients)
open FifthIncomingPublic (BaseFamily)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open MainPrivateGenusLimit (Rough)
open PhysicalAcceptedMoments (accept)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 25000

theorem outerLimit {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s h b : ℕ) (t : ℝ),MainRoutedSchedule.Bands N i s →
      0<h → h≤M N*sourceWidth k N i → 0<b → b≤sourceWidth k N i → 0≤t → t≤1 →
      log (outer k N 1 h b t)≤(mainDegree N:ℝ)*((61/50:ℝ)*E (childExponent k N i)) := by
  filter_upwards [LateInternalSizeReserve.paid late,NativeLateMainSchedule.actualBands late,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N paid bands large
  intro i s h b t band hp hh bp bU t0 t1
  let V:=sourceWidth k N i
  let e:=sourceExponent k N i
  let c:=childExponent k N i
  let d:ℝ:=mainDegree N
  have dp : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have d1 : 1≤d := Nat.one_le_cast.mpr dp
  have M0 : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun z=>by rw [z,zero_mul] at hh;omega))
  have V0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hL := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hh)
  rw [Nat.cast_mul,log_mul M0.ne' V0.ne'] at hL
  have bL := mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr bp) (Nat.cast_le.mpr bU)) (sub_nonneg.mpr d1)
  have row := log_le_log (zero_lt_one.trans_le (FifthHighEndpoint.rowLower dp t)) (FifthHighEndpoint.rowUpper dp t0 t1)
  have base := (LateInternalEndpoint.widthCaps k N e).1
  have norm : (LateInternalGeometry.lower k N:ℕ)=NativeLateMainSchedule.baseBits k N := rfl
  have high : theta N e=(61/50:ℝ) := if_pos (bands i s band).routeHigh
  have cEq : c=step k N e (61/50) := by
    change step k N e (theta N e)=_ 
    rw [high]
  have θp : (0:ℝ)<61/50 := by norm_num
  have prop : proposal k N e (61/50)≤(c:ℝ) := by
    rw [cEq]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have mult := mul_le_mul_of_nonneg_right ((div_le_iff₀ θp).mp prop) (log_nonneg (by norm_num : 1≤(2:ℝ)))
  have schedule :
      ((5001/10000:ℝ)*e+(5099/10000:ℝ)*NativeLateMainSchedule.baseBits k N+
        NativeLateMainSchedule.interior k*timeBits N)*log 2≤(61/50:ℝ)*E c := by
    unfold E
    exact mult.trans_eq (by ring)
  have w : log (V:ℝ)≤((5001/10000:ℝ)*e+(5099/10000:ℝ)*NativeLateMainSchedule.baseBits k N+1)*log 2 :=
    by simpa only [norm] using! base
  have p1 := mul_le_mul_of_nonneg_left w (zero_le_one.trans d1)
  have p2 := mul_le_mul_of_nonneg_left schedule (zero_le_one.trans d1)
  have X := (NativeLateMainDenominator.outerLog (k:=k) (t:=t) large hp bp Nat.one_pos).2
  rw [LateInternalEndpoint.sigmaLog k large,Nat.cast_sub dp,Nat.cast_one,log_one,sub_zero] at X
  change _≤d*((61/50:ℝ)*E c)
  unfold E at paid
  change log (h:ℝ)≤log (M N:ℝ)+log (V:ℝ) at hL
  change (d-1)*log (b:ℝ)≤(d-1)*log (V:ℝ) at bL
  change log ‖EvaluationPlane.row (mainDegree N) t‖≤log d at row
  change log 8+21*log (N.size:ℝ)+log d+d*log 2+
    2*log (NativeLateMainSchedule.width k N (topBits N):ℝ)+log (M N:ℝ)≤
    d*NativeLateMainSchedule.interior k*((timeBits N:ℝ)*log 2) at paid
  linarith only [X,hL,bL,row,p1,p2,paid]

theorem density {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (p Q r : ℕ),Tagged N i p →
      Q∈fieldPrimes (M N) → r∈offsets (M N) → ∀v∈rationalPoints k N i p Q r,
      exp (-((5063/15000+η)*H N))≤atPoint k N i Q r v := by
  filter_upwards [outerLimit late,NativeLateMainDenominator.dividedAnchors late rh 0 le_rfl,
    MainInternalQuotaDensity.density rh η ep,PhysicalLateMainSourceBounds.ranges late,
    NativeLateMainGeometry.actual late,actualGuards late,FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,geometry]
    with N upper anchor sharp size route guards bits large geo
  intro i p Q r tag hQ hr v hv
  obtain ⟨pp,s,band,tg⟩:=tag
  let P := NativeLateMainFixedSite.pointData (guards i s band) pp tg hQ hr hv
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  let X := outer k N 1 h v.2 t
  let x := ⌊X⌋₊
  let e := childExponent k N i
  let Y := E e
  let u := log (x:ℝ)/Y
  have h0 : 0<h := Int.natAbs_pos.mpr (FifthChildAlgebra.stepPositive P).ne'
  have hV : h≤M N*sourceWidth k N i := FifthChildAlgebra.stepBound P
  obtain ⟨bL,t0,t1⟩:=FifthChildPairAtSearch.strip P
  have tE : t≤1 := t1.trans (by norm_num)
  have bU := denominatorLe P.denominator
  have b0 : 0<v.2 := (Nat.zero_le _).trans_lt P.below
  have Yc : 1≤childCeiling k N i := Nat.pow_pos (by decide)
  have Pc : 1≤NativeLateMainSchedule.sourceCeiling k N i := Nat.pow_pos (by decide)
  have x0 : 0≤X := (NativeLateMainDenominator.outerLog (k:=k) (t:=t) large h0 b0 Nat.one_pos).1.le
  have near : X/(2*(((2^e:ℕ):ℝ)^(0:ℝ)))≤X := by rw [rpow_zero,mul_one];exact div_le_self x0 (by norm_num)
  obtain ⟨xp,_,uL,uU,_⟩:=anchor i 1 h v.2 1 t X Nat.one_pos Yc h0 hV bL bU t0 tE Nat.one_pos Pc near le_rfl
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have epn : 64≤e := bits.trans ((NativeLateMainIncoming.baseMonotone late N).trans (le_max_left _ _))
  have Yp : 0<Y := mul_pos (Nat.cast_pos.mpr ((by decide : 0<64).trans_le epn)) (log_pos (by norm_num))
  have index : u≤(mainDegree N:ℝ)*(61/50) :=
    (div_le_iff₀ Yp).mpr ((log_le_log xr (Nat.floor_le x0)).trans
      ((upper i s h v.2 t band h0 hV b0 bU t0 tE).trans_eq (by dsimp only [Y,e];ring)))
  have id : (x:ℝ)=exp (u*Y) := by dsimp only [u];rw [div_mul_cancel₀ _ Yp.ne',exp_log xr]
  have e1 : log ((2^e:ℕ):ℝ)=Y := by simp [E,Y,Nat.cast_pow,log_pow]
  have childLog : log ((2^childExponent k N i:ℕ):ℝ) = Y := e1
  have ul : rootScale N≤10*u := by simpa only [FixedContentBand.index,Nat.cast_one,div_one,childLog,u,x] using! uL
  have uu : u≤2*rootScale N := by simpa only [FixedContentBand.index,Nat.cast_one,div_one,childLog,u,x] using! uU
  have v := sharp e x u epn xp ul (uu.trans (mul_le_mul_of_nonneg_right (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)))
    (by simpa only [PhysicalLateMainSourceBounds.profile,OriginalUniformSignedScales.levelY,e] using! (size i).childLow) (by rw [e1];exact (route i).childSmall)
    (by rwa [e1]) (61/50) (by norm_num) (by norm_num) index
  rw [show (83/100:ℝ)*(61/50)/3=5063/15000 by norm_num] at v
  simpa only [atPoint,NativeLateMainProxyMoment.density,PhysicalPointTest.ref,FixedContentBand.dens,
    PhysicalSmoothProjection.density,Nat.cast_one,div_one,neg_mul,x,X,t,h,e,NativeLateMainDenominator.pointRadius] using v

theorem meanLower {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(i : Fin 5) (p n : ℕ),
      Tagged N i p → n+2=mainDegree N →
    ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (Q r : ℕ),
      Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
    let f:=base.form Q r
    let u:=((rationalPoints k N i p Q r).card:ℝ)
    ∀ retained : Bool,
      u*exp (-((5063/15000+η)*H N))≤LateMainSourceCleanPoint.localMean retained k i p Q r large f := by
  let K:=(8/9:ℝ)*lowerConstant
  have Kp : 0<K := mul_pos (by norm_num) lowerConstant_pos
  filter_upwards [density late rh (η/2) (half_pos ep),NativeLateMainOwnMean.original rh grh late,
    NativeLateMainOwnMean.accepted rh grh late,
    timeTop.eventually_ge_atTop ((-log K)/(η/2))] with N dense original accepted height
  intro nz odd rough i p n tag deg G irr mon bd base large Q r hQ hr unit f u retained
  let V := rationalPoints k N i p Q r
  let d := exp (-((5063/15000+η/2)*H N))
  let X:=densitySum k N i p Q r
  have V0 : 0≤u := Nat.cast_nonneg _
  have d0 : 0≤u*d := mul_nonneg V0 (exp_pos _).le
  have m : u*d≤X := by
    change u*d≤∑v∈V,atPoint k N i Q r v
    have low := sum_le_sum (s:=V) (fun v hv=>dense i p Q r tag hQ hr v hv)
    simpa only [sum_const,nsmul_eq_mul] using low
  have payment : exp (-((5063/15000+η)*H N))≤K*d := by
    have h := (div_le_iff₀ (half_pos ep)).mp height
    have hg : exp (-(η/2*H N))≤K := (le_log_iff_exp_le Kp).mp (by linarith only [h])
    have pay : exp (-(η/2*H N))*d≤K*d := mul_le_mul_of_nonneg_right hg (exp_pos _).le
    calc
      _ = exp (-(η/2*H N))*d := by dsimp only [d];rw [←exp_add];congr 1;ring
      _ ≤ _ := pay
  have x : u*exp (-((5063/15000+η)*H N))≤K*(u*d) :=
    (mul_le_mul_of_nonneg_left payment V0).trans_eq (by ring)
  let P := coefficients k N n large
  let Z := observed (N:=N) k i p Q r f
  let A := accept (N:=N) Q r f
  have μ : lowerConstant*X≤P.mean Z :=
    (original rough i p n tag deg irr mon bd base large Q r hQ hr unit).2.1
  have dx : lowerConstant*(u*d)≤P.mean Z := (mul_le_mul_of_nonneg_left m lowerConstant_pos.le).trans μ
  cases retained
  · change _≤P.mean Z
    exact x.trans ((mul_le_mul_of_nonneg_right (by dsimp only [K];linarith only [lowerConstant_pos]) d0).trans dx)
  · change _≤(conditioned P A).mean Z
    have ν : (8/9:ℝ)*P.mean Z≤(conditioned P A).mean Z :=
      (accepted odd rough i p n tag deg irr mon bd base large Q r hQ hr unit).2.2.2.1
    have r : K*(u*d)≤(8/9:ℝ)*P.mean Z := by
      dsimp only [K]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left dx (by norm_num)
    exact x.trans (r.trans ν)

end LateMainSourceSharp
set_option linter.hashCommand false in
#print axioms LateMainSourceSharp.density
set_option linter.hashCommand false in
#print axioms LateMainSourceSharp.meanLower
