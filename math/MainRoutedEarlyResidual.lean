module

public import MainRoutedEarlyPointPrices
public import MainRoutedEarlyPopulation
public import MainFibreResidualSquare

@[expose] public section

/-! Astra 6.2. The actual signed scalar sum on the root-conditioned
coefficient tape of a complete band in the first three source windows. -/
noncomputable section
namespace MainRoutedEarlyResidual

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (y)
open MainRoutedEarlyPointPrices OriginalMainLocalCount OriginalSignedRootTape
open FifthHighBoxes (nextBits)
open FifthChildPointCase (value)
open FifthChildPairAtSearch (radius)
open PhysicalPointTest (Request test ref refNonneg)
open FifthIncomingAllPrimes (Incoming incomingData)
open FifthChildRationalGrid (markedMean markedMono markedConst markedScale markedAdd)
open scoped Classical Topology BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

def request (N : ℕ) (j : Fin 5) : Request (nextBits N (levelBits N (route j))) := .ordinary

def ordinaryValue {n : ℕ} (N : ℕ) (j : Fin 5) (q Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  (test (request N j)).read (value q Q r f v x)

def residualValue {n : ℕ} (N : ℕ) (j : Fin 5) (q Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  OriginalMainRootedResidual.residual N (FifthSourceUnit.step Q r v).natAbs
    (request N j) (radius N q Q r v) (value q Q r f v x)

def capDensity (N : ℕ) (j : Fin 5) (q : ℕ) : ℝ :=
  AuxiliaryOuterBand.factor 1*MainRoutedEarlyNormalization.density N j q

private theorem capOne {z C P a b : ℝ} (ha : 0≤a) (hab : a≤b) (hCP : C≤P)
    (hP : 0≤P) (hz : |z|≤C*a) : z≤P*b :=
  (le_abs_self _).trans (hz.trans (mul_le_mul hCP hab ha hP))

private theorem capTwo {z C P a a' b : ℝ} (ha : 0≤a) (ha' : 0≤a')
    (hb : 0≤b) (hab : a≤b) (ha'b : a'≤b) (hCP : C≤P) (hP : 0≤P)
    (hz : |z|≤C*a*a') : z≤P*b^2 := by
  have h : a*a'≤b^2 := by simpa only [pow_two] using mul_le_mul hab ha'b ha' hb
  exact capOne (mul_nonneg ha ha') h hCP hP (by simpa only [mul_assoc] using hz)

set_option maxHeartbeats 20000000 in
theorem conditional (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n q : ℕ) [Fact q.Prime],
      j.val<3 → Bands N j s → n+2=mainDegree N → 2<q → q≤childCeiling N j →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀A : BaseFamily N n,
      ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),∀t : ZMod q,
      admissible q Q r t →
      let S := sourcePoints q (rationalCutoff N) (fieldHeight N) (sourceWidth N j) (lowEdge s) Q r t
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) t
      let F := residualValue N j q Q r (fieldForm A Q r)
      let σ := ShortScorePhysicalWidth.sigma N
      let b := capDensity N j q
      0<finiteMass N.size σ R ∧ (q:ℝ)*finiteMass N.size σ R≤3 ∧
      finiteMean N.size σ R (fun x => (∑v∈S,F v x)^2)≤
        1+(D N)^(600011:ℝ)*b*(S.card:ℝ)+
          (D N)^(600011:ℝ)*b^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+
          (D N)^(-7*B N)*b^2*(S.card:ℝ)^2 := by
  filter_upwards [MainRoutedMarked.originalSignedPairs rh grh 1 zero_lt_one,
    MainRoutedMarked.originalPositivePairs rh grh 1 zero_lt_one,
    MainRoutedMarked.actualRootLikelihood,MainRoutedMarked.nonzeroRoute,actualGuards,
    MainRoutedEarlyPointPrices.compare rh grh,MainRoutedEarlyNormalization.densityRatio rh,
    OriginalMainProxyCap.point rh 1 zero_lt_one,OriginalMainLocalCount.scalarPrices,
    OriginalMainPhysicalVolume.integerSize,FifthOwnSeparated.coefficientPrices,
    Dtop.eventually_ge_atTop 2,geometry] with N signed positive root internal guards cmp dens
      proxy prices sizes coeff D2 geo
  intro j s n q prime early band deg q2 qY rough A Q hQ r hr t admiss S R F σ b
  let e := levelBits N (route j)
  let V := sourceWidth N j
  let M := fieldHeight N
  let P := lowEdge s
  let η := (D N)^(-7*B N)
  let p := (D N)^(600011:ℝ)
  let p₁ := (D N)^(300010:ℝ)
  let p₂ := (D N)^(17000:ℝ)
  let p₃ := (D N)^(600010:ℝ)
  let Y := ordinaryValue N j q Q r (fieldForm A Q r)
  let base := A Q hQ r hr
  let mode : OriginalMainCalibration.Mode e (nextBits N e) 1 zero_lt_one := .ordinary
  have fd : fieldForm A Q r=base.form := fieldForm_at A hQ hr
  obtain ⟨elo,ehi,nextLe,_⟩ := internal j early
  have across : MainInternalPhysicalEndpoint.next N e (61/50)≤e := nextLe
  have qp := prime.out.pos
  have qe : q≤2^e := qY.trans (Nat.pow_le_pow_right (by decide) nextLe)
  have g := guards j s band
  have Vp : 0<V := (by decide : 0<32).trans_le g.widthLarge
  have kV : 1≤2*V^2 := by
    have z : 1≤V^2 := Nat.one_le_of_lt (pow_pos Vp _)
    omega
  have Dp : 0<D N := zero_lt_one.trans_le geo.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have sp : 0<σ := coeff.2.2.1
  have b0 : 0≤b := mul_nonneg ((exp_pos _).le.trans (le_max_left _ _))
    ((exp_pos _).le.trans (dens j s q early band qp qY).2.1)
  have mass := root j n q Q r deg q2 qY (fieldForm A Q r) t admiss
  have ep : 0<finiteMass N.size σ R :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le mass.1
  have refCap (v : ℕ×ℕ) (hv : v∈S) : pointDensity N j q Q r v≤b :=
    (cmp j s q early band qp qY Q hQ r hr t v hv).1
  have pointBounds (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
      |F v x|≤1 ∧ 0≤Y v x ∧ 0≤Y v x-F v x ∧ Y v x-F v x≤p₂*b := by
    have inBox : v∈childBox q (2*P) M V Q r t := by
      have a := @MainRoutedMarked.sourceSubset q (rationalCutoff N) M V P Q r
        g.tagAboveSmooth hQ hr t
      exact @a v hv
    have data : FifthChildAlgebra.PointData q (2*P) M V Q r t v := by
      with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r t hQ hr v inBox
    let site := AuxiliaryEnvelopeAtPoint.site data
    have hN := (sizes e site.h 1 (61/50) elo ehi (by norm_num) (by norm_num) across
      site.pos site.high (by decide) kV).1
    have proof := proxy e q site.h site.b (61/50) site.t mode elo ehi (by norm_num)
      (by norm_num) across qp qe site.pos site.high hN site.left site.right site.t0 site.t1
      (value q Q r (fieldForm A Q r) v x)
    have d0 : 0≤pointDensity N j q Q r v := refNonneg _ _ _
    have pay := mul_le_mul (prices.2.2 site.h hN) (refCap v hv) d0 (rpow_nonneg Dp.le _)
    exact ⟨proof.1,((test (request N j)).unit _).1,proof.2.1,proof.2.2.trans pay⟩
  have pairBounds (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w) :
      finiteMean N.size σ R (fun x => Y v x*Y w x)≤p₃*b^2 ∧
      finiteMean N.size σ R (Y v)≤p₁*b := by
    with_reducible
      have proof := @positive j s n q Q r prime base.c base.b early band deg q2 qY hQ hr rough
        base.anchor base.digits base.bits base.evaluation base.binary base.monic base.degree
        t admiss v w hv hw ne mode mode
    have d0 : 0≤pointDensity N j q Q r v := refNonneg _ _ _
    have dw0 : 0≤pointDensity N j q Q r w := refNonneg _ _ _
    have vcap : pointDensity N j q Q r v≤b := refCap v hv
    have wcap : pointDensity N j q Q r w≤b := refCap w hw
    have p30 : 0≤p₃ := rpow_nonneg Dp.le (600010:ℝ)
    have p10 : 0≤p₁ := rpow_nonneg Dp.le (300010:ℝ)
    change (_≤p₃*b^2) ∧ (_≤p₁*b)
    dsimp only [R,Y,ordinaryValue]
    rw [fd]
    refine ⟨?_,?_⟩
    · exact capTwo d0 dw0 b0 vcap wcap prices.1 p30 proof.2.2.2.2.1
    · exact capOne d0 vcap prices.2.1 p10 proof.2.2.2.2.2
  have far (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w)
      (gap : 1/(mesh N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      finiteMean N.size σ R (fun x => F v x*F w x)≤η*b^2 := by
    have gap' : 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| :=
      FifthChildRationalGrid.meshEq N ▸ gap
    with_reducible
      have proof := @signed j s n q Q r prime base.c base.b early band deg q2 qY hQ hr rough
        base.anchor base.digits base.bits base.evaluation base.binary base.monic base.degree
        t admiss v w hv hw ne gap' mode mode
    have pay0 : pointDensity N j q Q r v*pointDensity N j q Q r w≤b^2 := by
      have dw0 : 0≤pointDensity N j q Q r w := refNonneg _ _ _
      rw [pow_two]
      exact mul_le_mul (refCap v hv) (refCap w hw) dw0 b0
    have pay := mul_le_mul_of_nonneg_right pay0 (rpow_nonneg Dp.le (-7*B N))
    dsimp only [R,F,residualValue]
    rw [fd]
    exact (le_abs_self _).trans (proof.2.2.2.2.2.2.2.trans
      (by simpa only [η,pointDensity,mode,e,OriginalMainCalibration.Mode.ask,pow_two,mul_comm ((D N)^(-7*B N))] using pay))
  have step : 2*p₃≤p := by
    have z := mul_le_mul_of_nonneg_right D2 (rpow_nonneg Dp.le (600010:ℝ))
    dsimp only [p,p₃]
    rw [show (D N)*(D N)^(600010:ℝ)=(D N)^(600011:ℝ) by
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dp]
      norm_num] at z
    exact z
  have dp : p₁+p₂≤p := by
    have x := rpow_le_rpow_of_exponent_le geo.1 (show (300010:ℝ)≤600010 by norm_num)
    have y := rpow_le_rpow_of_exponent_le geo.1 (show (17000:ℝ)≤600010 by norm_num)
    dsimp only [p₁,p₂,p₃] at *
    linarith only [x,y,step]
  have pp : p₃+p₂^2≤p := by
    have a : p₂^2≤p₃ := by
      dsimp only [p₂,p₃]
      rw [pow_two,←rpow_add Dp]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [a,step]
  refine ⟨ep,mass.2,?_⟩
  by_cases few : S.card≤1
  · have small : finiteMean N.size σ R (fun x => (∑v∈S,F v x)^2)≤1 := by
      rw [←OriginalUniformBandMix.rootMeanConst R ep (1:ℝ)]
      apply OriginalUniformBandMix.rootMeanMono sp jp R ep.le
      intro x
      have a := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (s:=S) (fun v hv => (pointBounds v hv x).1))
      rw [sum_const,nsmul_eq_mul,mul_one] at a
      have h : |∑v∈S,F v x|≤(1:ℝ) := a.trans (by exact_mod_cast few)
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)
    apply small.trans
    have p0 : 0≤p := rpow_nonneg Dp.le _
    have eta0 : 0≤η := rpow_nonneg Dp.le _
    change 1≤1+p*b*(S.card:ℝ)+p*b^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+
      η*b^2*(S.card:ℝ)^2
    have a := mul_nonneg (mul_nonneg p0 b0) (Nat.cast_nonneg S.card)
    have b' := mul_nonneg (mul_nonneg p0 (sq_nonneg b)) (Nat.cast_nonneg (FifthChildSlopeGrid.pairSet (mesh N) S).card)
    have c := mul_nonneg (mul_nonneg eta0 (sq_nonneg b)) (sq_nonneg (S.card:ℝ))
    linarith only [a,b',c]
  · have actual := MainFibreResidualSquare.squareByPositive R S Y F p p₁ p₂ p₃ b η
      jp sp ep (lt_of_not_ge few) b0 (rpow_nonneg Dp.le _) (rpow_nonneg Dp.le _)
      dp pp pointBounds pairBounds far
    change _≤1+p*b*(S.card:ℝ)+p*b^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+
      η*b^2*(S.card:ℝ)^2
    exact actual.trans (by linarith only)

#print axioms MainRoutedEarlyResidual.conditional

def closePrice : ℝ := 13*(2*(1048577:ℝ)^2+2)

theorem integrated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
      ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
      let M := fieldHeight N
      let V := sourceWidth N j
      let P := lowEdge s
      let m := sourceReference q.val (y N) M V P
      let b := capDensity N j q.val
      let f := fieldForm A
      FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) M f
        (fun Q r (t : ZMod q.val) xs =>
          (∑v∈sourcePoints q.val (y N) M V P Q r t,
            residualValue N j q.val Q r (f Q r) v (PhysicalFiniteSampler.decode (n+2) xs))^2)≤
        (240+3*closePrice)*(D N)^(-7*B N)*(m*b)^2 := by
  filter_upwards [conditional rh grh,MainRoutedEarlyPopulation.rationalMoments rh grh,
    MainRoutedPoolPrices.actualGrid rh grh,MainRoutedEarlyPopulation.meanFloor rh grh,
    MainRoutedPoolPrices.poolFloor rh grh,MainFibreResidualSquare.payments,
    FifthIncomingAllPrimes.incomingRootGuard,FifthIncomingPooledBudget.parentDenominatorLower rh,
    meshRanges,timeTop.eventually_ge_atTop 0,geometry] with
      N localSquare pairs grids floor pop pay root lots meshes H0 geom
  intro j s n early band deg rough q qY A large sp M V P m b f
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let S := fun Q r t => sourcePoints q.val (y N) M V P Q r t
  let E := fun Q r (t : ZMod q.val) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let R := fun Q r (t : ZMod q.val) (x : Fin (n+2)→ℤ) =>
    (∑v∈S Q r t,residualValue N j q.val Q r (f Q r) v x)^2
  let W := fun Q r t => (q.val:ℝ)*finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r t)
  let P₀ := MainFibreResidualSquare.powerPrice N
  let η := MainFibreResidualSquare.residualPrice N
  let J := (mesh N:ℝ)
  let count := fun Q r t => (sourceCount q.val (y N) M V P Q r t:ℝ)
  let close := fun Q r t => ((FifthChildSlopeGrid.pairSet (mesh N) (S Q r t)).card:ℝ)
  have localAt (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (t : ZMod q.val)
      (ht : admissible q.val Q r t) :=
    localSquare j s n q.val early band deg (root q).1 qY rough A Q hQ r hr t ht
  have contact (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (t : ZMod q.val)
      (ht : admissible q.val Q r t) :
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r t) :=
    (localAt Q hQ r hr t ht).1
  change FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) M f
    (fun Q r t xs => R Q r t (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [OriginalMainCountAtPrintedStep.publicTape large sp f R,←OriginalMainLocalCount.sameTape E R contact]
  have m0 : 0<m := (exp_pos _).trans_le (pop j s band q qY)
  have lower := floor j s early band q qY
  have f1 : 1≤AuxiliaryOuterBand.factor 1 := (one_le_exp (by norm_num)).trans (le_max_left _ _)
  have tL : exp ((2/1000:ℝ)*H N)≤m*b := by
    refine lower.trans ?_
    have T0 : 0≤m*MainRoutedEarlyNormalization.density N j q.val := (exp_pos _).le.trans lower
    have z := le_mul_of_one_le_left T0 f1
    change _≤m*(AuxiliaryOuterBand.factor 1*MainRoutedEarlyNormalization.density N j q.val)
    rw [mul_left_comm]
    exact z
  have t0 : 0<m*b := (exp_pos _).trans_le tL
  have b0 : 0≤b := nonneg_of_mul_nonneg_right t0.le m0
  have P1 : 1≤P₀ := one_le_rpow geom.1 (by norm_num)
  have Pz : 0≤P₀ := zero_le_one.trans P1
  have ez : 0≤η := rpow_nonneg (zero_le_one.trans geom.1) _
  have entry := markedMono q.val M
    (fun Q r t => W Q r t*finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r t) (R Q r t))
    (fun Q r t => 3+3*(P₀*b)*count Q r t+3*(P₀*b^2)*close Q r t+
      3*(η*b^2)*(count Q r t)^2) (fun Q hQ r hr t ht => by
      have l := localAt Q hQ r hr t ht
      have a : 0≤W Q r t := mul_nonneg (Nat.cast_nonneg _) l.1.le
      have p0 : 0≤1+P₀*b*count Q r t+P₀*b^2*close Q r t+η*b^2*(count Q r t)^2 := by
        have x := mul_nonneg (mul_nonneg Pz b0) (Nat.cast_nonneg (sourceCount q.val (y N) M V P Q r t))
        have y := mul_nonneg (mul_nonneg Pz (sq_nonneg b))
          (Nat.cast_nonneg (FifthChildSlopeGrid.pairSet (mesh N) (S Q r t)).card)
        have z := mul_nonneg (mul_nonneg ez (sq_nonneg b)) (sq_nonneg (count Q r t))
        dsimp only [count,close]
        linarith only [x,y,z]
      have pay := mul_le_mul l.2.2 l.2.1 a p0
      change W Q r t*finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r t) (R Q r t)≤
        3+3*(P₀*b)*count Q r t+3*(P₀*b^2)*close Q r t+3*(η*b^2)*(count Q r t)^2
      rw [mul_comm (W Q r t)]
      exact pay.trans_eq (show (1+P₀*b*count Q r t+P₀*b^2*close Q r t+η*b^2*(count Q r t)^2)*3 = _ by ring))
  rw [markedAdd,markedAdd,markedAdd,markedScale,markedScale,markedScale] at entry
  obtain ⟨one,two,_⟩ := pairs j s early band q qY
  have angled : markedMean q.val M close≤closePrice*m^2/J :=
    (grids j s early band q qY).2
  have c := markedConst q.val M lots.2.2.1 (by norm_num : (0:ℝ)≤3)
  have one' := mul_le_mul_of_nonneg_left one (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg Pz b0))
  have two' := mul_le_mul_of_nonneg_left two (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg ez (sq_nonneg b)))
  have angled' := mul_le_mul_of_nonneg_left angled
    (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg Pz (sq_nonneg b)))
  have diag : P₀*(m*b)≤η*(m*b)^2 := by
    have a : 1≤exp (-(2/1000:ℝ)*H N)*(m*b) := by
      rw [show -(2/1000:ℝ)*H N=-((2/1000:ℝ)*H N) by ring,exp_neg]
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ (exp_pos _)).mpr (by simpa only [one_mul] using tL)
    have z := mul_le_mul_of_nonneg_left a Pz
    have h := mul_le_mul_of_nonneg_right pay.1 t0.le
    have b := mul_le_mul_of_nonneg_right (by linarith only [z,h] : P₀≤η*(m*b)) t0.le
    simpa only [pow_two,mul_assoc] using b
  have tz : 1≤m*b := (one_le_exp (by linarith only [H0])).trans tL
  have etaT : 1≤η*(m*b)^2 :=
    (one_le_mul_of_one_le_of_one_le P1 tz).trans diag
  have J1 : 1≤J := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshes.1)
  have J0 : 0<J := zero_lt_one.trans_le J1
  have sqJ1 : 1≤sqrt J := by simpa using sqrt_le_sqrt J1
  have sqJ : sqrt J≤J := by
    nlinarith only [sq_sqrt J0.le,mul_nonneg (sqrt_nonneg J) (sub_nonneg.mpr sqJ1)]
  have near : P₀/J≤η :=
    (div_le_div_of_nonneg_left Pz (zero_lt_one.trans_le sqJ1) sqJ).trans pay.2
  have Wclose : 3*(P₀*b^2)*(closePrice*m^2/J)≤3*closePrice*(η*(m*b)^2) := by
    have z := mul_le_mul_of_nonneg_right near (sq_nonneg (m*b))
    have eq : 3*(P₀*b^2)*(closePrice*m^2/J)=3*closePrice*((P₀/J)*(m*b)^2) := by ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left z (by unfold closePrice;norm_num)
  have bounded := entry.trans (add_le_add (add_le_add (add_le_add c one') angled') two')
  have collapse : 3+3*(P₀*b)*(27*m)+3*(P₀*b^2)*(closePrice*m^2/J)+3*(η*b^2)*(52*m^2)≤
      (240+3*closePrice)*η*(m*b)^2 := by
    rw [show 3*(P₀*b)*(27*m)=81*(P₀*(m*b)) by ring,
      show 3*(η*b^2)*(52*m^2)=156*(η*(m*b)^2) by ring]
    linarith only [diag,etaT,Wclose]
  exact bounded.trans collapse

#print axioms MainRoutedEarlyResidual.integrated
end MainRoutedEarlyResidual
