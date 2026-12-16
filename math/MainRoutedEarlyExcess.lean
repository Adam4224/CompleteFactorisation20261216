module

public import MainRoutedEarlyResidual
public import MainParentChildIncidences

@[expose] public section

/-! Astra 6.2. Upper excess of the actual complete-band source load
on the original marked field. The retention predicate can read the tape. -/
noncomputable section
namespace MainRoutedEarlyExcess

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open MainRoutedEarlyNormalization MainRoutedEarlyResidual FifthIncomingPublic
open FifthIncomingNormalization (y)
open FifthHighBoxes (nextBits)
open FifthIncomingAllPrimes (Incoming incomingData)
open FifthChildPairAtSearch (radius)
open FifthChildPointCase (value)
open OriginalMainLocalCount (BaseFamily fieldForm scalarPrices)
open scoped Classical Topology BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem ordinaryOnMark {N n q Q r M V P : ℕ} [Fact q.Prime]
    (j : Fin 5) (f : FieldIncidences.Form (n+2)) (t : ZMod q) (xs : List (Option ℤ))
    (len : xs.length=n+2) (hit : marked Q r f t xs)
    (yp : rationalCutoff N≤P) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (v : ℕ×ℕ) (hv : v∈sourcePoints q (rationalCutoff N) M V P Q r t) :
    sourcePointTest q (childCeiling N j) Q r f t v xs=
      ordinaryValue N j q Q r f v (PhysicalFiniteSampler.decode (n+2) xs) := by
  let A := MainParentChildIncidences.tapeForm Q r f xs
  have Aeq : A=sampledForm Q r f xs := MainParentChildIncidences.onMark f t xs len hit
  have root : FieldIncidences.isRoot A q t.val := Aeq.symm ▸ hit.2.2
  have lift := @MainRoutedMarked.sourceSubset q (rationalCutoff N) M V P Q r yp hQ hr t
  have near : v∈childBox q (2*P) M V Q r t := @lift v hv
  have data : FifthChildAlgebra.PointData q (2*P) M V Q r t v := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r t hQ hr v near
  have unit := FifthChildAnyModulus.denominatorUnit data
  have slope := FifthChildAnyModulus.pointSlope data
  have div : q∣FieldIncidences.norm A v := (FieldIncidences.rootAtSlope A v unit).mpr (slope.symm ▸ root)
  have num : value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)=FieldIncidences.norm A v/q :=
    Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr div)
  have div' : q∣FieldIncidences.norm (sampledForm Q r f xs) v := Aeq ▸ div
  unfold ordinaryValue
  rw [num,Aeq]
  unfold sourcePointTest
  simp only [hit.2.1,hit.2.2,div',not_false_eq_true,true_and,request,PhysicalPointTest.test,
    PhysicalSignedPhase.Test.read,ScalarPopulations.ordinary,childCeiling,levelBits]

theorem orderedCompleteLength (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d) (F G : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (order : ∀Q∈fieldPrimes M,∀r∈offsets M,∀t xs,xs.length=d →
      marked Q r (f Q r) t xs → F Q r t xs≤G Q r t xs) :
    markedMean u M f F≤markedMean u M f G := by
  let clip (T : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) (Q r : ℕ) (t : ZMod q)
      (xs : List (Option ℤ)) := if xs.length=d then T Q r t xs else 0
  have eq (T : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
      markedMean u M f T=markedMean u M f (clip T) := by
    unfold markedMean
    congr 1
    funext Q r
    apply FifthIncomingDebit.vectorLength
    intro xs hx
    simp only [clip,if_pos hx]
  rw [eq F,eq G]
  apply orderedOnMarks
  intro Q hQ r hr t xs hit
  by_cases len : xs.length=d
  · simpa only [clip,if_pos len] using order Q hQ r hr t xs len hit
  · simp only [clip,if_neg len,le_refl]

/-- The original scalar proxy cap at an actual point of the pooled source. -/
theorem proxyCap (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n q : ℕ),j.val<3 → Bands N j s →
      0<q → q≤childCeiling N j → ∀ f : FieldIncidences.Form (n+2),
      ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),∀ (t : ZMod q),
      ∀v∈sourcePoints q (y N) (fieldHeight N) (sourceWidth N j) (lowEdge s) Q r t,
      ∀x : Fin (n+2)→ℤ,
      ordinaryValue N j q Q r f v x-residualValue N j q Q r f v x≤
        (D N)^(17000:ℝ)*capDensity N j q := by
  filter_upwards [MainRoutedEarlyPointPrices.compare rh grh,OriginalMainProxyCap.point rh 1 zero_lt_one,
    OriginalMainPhysicalVolume.integerSize,MainRoutedMarked.nonzeroRoute,actualGuards,
    scalarPrices,geometry] with N compare proxy sizes internal guards prices geo
  intro j s n q early band qp qY f Q hQ r hr t v hv x
  letI : NeZero q := ⟨qp.ne'⟩
  let e := levelBits N (route j)
  let V := sourceWidth N j
  let M := fieldHeight N
  let P := lowEdge s
  obtain ⟨elo,ehi,nextLe,_⟩ := internal j early
  have across : MainInternalPhysicalEndpoint.next N e (61/50)≤e := nextLe
  have qe : q≤2^e := qY.trans (Nat.pow_le_pow_right (by decide) nextLe)
  have g := guards j s band
  have Vp : 0<V := (by decide : 0<32).trans_le g.widthLarge
  have kV : 1≤2*V^2 := by have a : 1≤V^2 := Nat.one_le_of_lt (pow_pos Vp _);omega
  have lift := @MainRoutedMarked.sourceSubset q (rationalCutoff N) M V P Q r g.tagAboveSmooth hQ hr t
  have near : v∈childBox q (2*P) M V Q r t := @lift v hv
  have data : FifthChildAlgebra.PointData q (2*P) M V Q r t v := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r t hQ hr v near
  let site := AuxiliaryEnvelopeAtPoint.site data
  let mode : OriginalMainCalibration.Mode e (nextBits N e) 1 zero_lt_one := .ordinary
  have hN := (sizes e site.h 1 (61/50) elo ehi (by norm_num) (by norm_num) across site.pos
    site.high (by decide) kV).1
  have one := proxy e q site.h site.b (61/50) site.t mode elo ehi (by norm_num) (by norm_num)
    across qp qe site.pos site.high hN site.left site.right site.t0 site.t1 (value q Q r f v x)
  have x0 : 0≤MainRoutedEarlyPointPrices.pointDensity N j q Q r v := PhysicalPointTest.refNonneg _ _ _
  have two := (compare j s q early band qp qY Q hQ r hr t v hv).1
  have cap := mul_le_mul (prices.2.2 site.h hN) two x0 (rpow_nonneg (zero_le_one.trans geo.1) _)
  exact one.2.2.trans cap

#print axioms MainRoutedEarlyExcess.ordinaryOnMark
#print axioms MainRoutedEarlyExcess.orderedCompleteLength
#print axioms MainRoutedEarlyExcess.proxyCap

theorem rationalOnMarks {N n q M : ℕ} [Fact q.Prime]
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (G : ℕ→ℕ→ZMod q→ℝ)
    (g0 : ∀Q r t,0≤G Q r t)
    (root : ∀Q∈fieldPrimes M,∀r∈offsets M,∀t,admissible q Q r t →
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
      0<OriginalSignedRootTape.finiteMass N.size (ShortScorePhysicalWidth.sigma N) E ∧
      (q:ℝ)*OriginalSignedRootTape.finiteMass N.size (ShortScorePhysicalWidth.sigma N) E≤3) :
    markedMean (originalSampler N large sp) M f (fun Q r t _ => G Q r t)≤
      3*FifthChildRationalGrid.markedMean q M G := by
  let E := fun Q r (t : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let T := fun Q r t (_ : Fin (n+2)→ℤ) => G Q r t
  change markedMean (originalSampler N large sp) M f
    (fun Q r t xs => T Q r t (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [OriginalMainCountAtPrintedStep.publicTape large sp f T,
    ←OriginalMainLocalCount.sameTape E T (fun Q hQ r hr t ht => (root Q hQ r hr t ht).1),
    ←FifthChildRationalGrid.markedScale]
  apply FifthChildRationalGrid.markedMono
  intro Q hQ r hr t ht
  rw [OriginalUniformBandMix.rootMeanConst (E Q r t) (root Q hQ r hr t ht).1]
  exact mul_le_mul_of_nonneg_right (root Q hQ r hr t ht).2 (g0 Q r t)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
      ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
        (keep : ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
      let M := fieldHeight N
      let V := sourceWidth N j
      let P := lowEdge s
      let f := fieldForm A
      let w := fun Q r t => sourceWeight q.val (y N) M V P Q r (threshold N j) (keep Q r t)
      let I := sourceLoad (y N) (childCeiling N j) M V P f w
      markedMean (originalSampler N large sp) M f
        (fun Q r t xs => (max (I Q r t xs-(D N)^(17131:ℝ)/(q.val:ℝ)) 0)^2)≤
        (2*(240+3*closePrice)+6)*(D N)^(-7*B N)*
          (AuxiliaryOuterBand.factor 1*((D N)^(130:ℝ)/(q.val:ℝ)))^2 := by
  filter_upwards [MainRoutedEarlyNormalization.actual rh,MainRoutedEarlyResidual.integrated rh grh,
    MainRoutedEarlyPopulation.rationalMoments rh grh,
    MainRoutedPoolPrices.poolFloor rh grh,MainRoutedMarked.actualRootLikelihood,
    FifthIncomingAllPrimes.incomingRootGuard,proxyCap rh grh,actualGuards,
    OriginalWeightedExcess.meshPrices 7 34000 1 (by norm_num) (by norm_num) (by norm_num),
    Dtop.eventually_ge_atTop (5*AuxiliaryOuterBand.factor 1),meshRanges,geometry] with
      N weights residual rational pop likelihood incomingRoot proxy guards meshDebt Dlarge meshLocal geo
  intro j s n early band deg rough q qY A large sp keep M V P f w I
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let u := originalSampler N large sp
  let m := sourceReference q.val (y N) M V P
  let b := capDensity N j q.val
  let J := (mesh N:ℝ)
  let K := (D N)^(17000:ℝ)
  let η := (D N)^(-7*B N)
  let F₀ := AuxiliaryOuterBand.factor 1
  let E₀ := F₀*((D N)^(130:ℝ)/(q.val:ℝ))
  let Z (Q r : ℕ) (t : ZMod q.val) (x : Fin (n+2)→ℤ) :=
    ∑v∈sourcePoints q.val (y N) M V P Q r t,ordinaryValue N j q.val Q r (f Q r) v x
  let T (Q r : ℕ) (t : ZMod q.val) (x : Fin (n+2)→ℤ) :=
    ∑v∈sourcePoints q.val (y N) M V P Q r t,residualValue N j q.val Q r (f Q r) v x
  let G (Q r : ℕ) (t : ZMod q.val) := MainRoutedEarlyPopulation.excess q.val (y N) M V P Q r t
  have qp := (incomingData q).1.pos
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp
  obtain ⟨hn,a0,dq,_,norm,wCap⟩ := weights j s q.val early band qp qY
  let a := capWeight N j P hn
  have g := guards j s band
  have m0 : 0<m := (exp_pos _).trans_le (pop j s band q qY)
  have Fp : 0<F₀ := (exp_pos _).trans_le (le_max_left _ _)
  have b0 : 0<b := mul_pos Fp dq
  have Dp : 0<D N := zero_lt_one.trans_le geo.1
  have K0 : 0≤K := rpow_nonneg Dp.le _
  have η0 : 0≤η := rpow_nonneg Dp.le _
  have normal : a*(m*b)≤E₀ := calc
    _ = F₀*(a*(m*density N j q.val)) := by dsimp only [b,capDensity,F₀];ring
    _ ≤ E₀ := mul_le_mul_of_nonneg_left norm Fp.le
  have ceiling : a*(5*m*(K*b))≤(D N)^(17131:ℝ)/(q.val:ℝ) := by
    have one := mul_le_mul_of_nonneg_left normal (mul_nonneg (by norm_num : (0:ℝ)≤5) K0)
    have two := mul_le_mul_of_nonneg_right Dlarge
      (div_nonneg (mul_nonneg K0 (rpow_nonneg Dp.le (130:ℝ))) q0.le)
    have exactP : D N*(K*(D N)^(130:ℝ))=(D N)^(17131:ℝ) := by
      dsimp only [K]
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dp,←rpow_add Dp]
      norm_num
    calc
      _ = (5*K)*(a*(m*b)) := by ring
      _ ≤ (5*K)*E₀ := one
      _ = (5*F₀)*(K*(D N)^(130:ℝ)/(q.val:ℝ)) := by dsimp only [E₀];ring
      _ ≤ D N*(K*(D N)^(130:ℝ)/(q.val:ℝ)) := two
      _ = _ := calc
        _ = (D N*(K*(D N)^(130:ℝ)))/(q.val:ℝ) := by ring
        _ = _ := by rw [exactP]
  have clip (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (t : ZMod q.val)
      (xs : List (Option ℤ)) (len : xs.length=n+2) (hit : marked Q r (f Q r) t xs) :
      (max (I Q r t xs-(D N)^(17131:ℝ)/(q.val:ℝ)) 0)^2≤
        2*a^2*(T Q r t (PhysicalFiniteSampler.decode (n+2) xs))^2+
          2*(a*(K*b))^2*(G Q r t)^2 := by
    let x := PhysicalFiniteSampler.decode (n+2) xs
    let S := sourcePoints q.val (y N) M V P Q r t
    have load : I Q r t xs≤a*Z Q r t x := by
      change ∑v∈S,w Q r t v xs*sourcePointTest q.val (childCeiling N j) Q r (f Q r) t v xs≤
        a*(∑v∈S,ordinaryValue N j q.val Q r (f Q r) v x)
      rw [mul_sum]
      apply sum_le_sum
      intro v hv
      have cap : w Q r t v xs≤a :=
        (wCap Q r t v xs (keep Q r t) hv).2
      rw [←ordinaryOnMark j (f Q r) t xs len hit g.tagAboveSmooth hQ hr v hv]
      exact mul_le_mul_of_nonneg_right cap (sourcePointUnit (f Q r) t v xs).1
    have count : Z Q r t x-T Q r t x≤(S.card:ℝ)*(K*b) := by
      dsimp only [Z,T,S]
      rw [←sum_sub_distrib]
      have a := sum_le_sum (s:=S) (fun v hv => proxy j s n q.val early band qp qY
        (f Q r) Q hQ r hr t v hv x)
      simpa only [sum_const,nsmul_eq_mul] using a
    have card : (S.card:ℝ)≤5*m+G Q r t := by
      have a : (S.card:ℝ)-5*m≤G Q r t := le_max_left _ _
      linarith only [a]
    have raw := (mul_le_mul_of_nonneg_right card (mul_nonneg K0 b0.le))
    have point := mul_le_mul_of_nonneg_left (count.trans raw) a0
    have z : I Q r t xs-(D N)^(17131:ℝ)/(q.val:ℝ)≤
        a*(|T Q r t x|+(K*b)*G Q r t) := by
      have tZ := mul_le_mul_of_nonneg_left (le_abs_self (T Q r t x)) a0
      nlinarith only [load,point,ceiling,tZ]
    have G0 : 0≤G Q r t := le_max_right _ _
    have u := pow_le_pow_left₀ (le_max_right _ _) (max_le z
      (mul_nonneg a0 (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg K0 b0.le) G0)))) 2
    have term : (|T Q r t x|)^2=(T Q r t x)^2 := sq_abs _
    have sq := mul_nonneg (sq_nonneg a) (sq_nonneg (|T Q r t x|-(K*b)*G Q r t))
    have cross := mul_le_mul_of_nonneg_left term.le (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg a))
    nlinarith only [u,cross,sq]
  have integral := orderedCompleteLength u M f _ _ clip
  rw [addOnMarks,scaleOnMarks,scaleOnMarks] at integral
  have Root (Q : ℕ) (_ : Q∈fieldPrimes M) (r : ℕ) (_ : r∈offsets M) (t : ZMod q.val)
      (ht : admissible q.val Q r t) :=
    likelihood j n q.val Q r deg (incomingRoot q).1 qY (f Q r) t ht
  have mr := rationalOnMarks large sp f (fun Q r t => (G Q r t)^2)
    (fun _ _ _ => sq_nonneg _) (fun Q hQ r hr t ht =>
      ⟨(div_pos zero_lt_one (mul_pos (by norm_num) q0)).trans_le (Root Q hQ r hr t ht).1,
        (Root Q hQ r hr t ht).2⟩)
  have rBound := mr.trans (mul_le_mul_of_nonneg_left (rational j s early band q qY).2.2 (by norm_num))
  have sBound := residual j s n early band deg rough q qY A large sp
  have hsmall : K^2/J^2≤η := by
    have small : 1/J≤(D N)^(-(7*B N+34000)) := meshDebt.2.1
    have id : K^2=(D N)^(34000:ℝ) := by
      dsimp only [K]
      rw [pow_two,←rpow_add Dp]
      norm_num
    have part : K^2/J≤η := by
      rw [id,div_eq_mul_one_div]
      apply (mul_le_mul_of_nonneg_left small (rpow_nonneg Dp.le _)).trans_eq
      rw [←rpow_add Dp]
      dsimp only [η]
      congr 1
      ring
    have J1 : 1≤J := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshLocal.1)
    rw [pow_two J,←div_div]
    exact (div_le_self (div_nonneg (sq_nonneg _) (zero_le_one.trans J1)) J1).trans part
  have scalar := mul_le_mul_of_nonneg_left sBound (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg a))
  have rat := mul_le_mul_of_nonneg_left rBound (mul_nonneg (by norm_num : (0:ℝ)≤2)
    (sq_nonneg (a*(K*b))))
  have price : 2*(a*(K*b))^2*(3*(m^2/J^2))≤6*η*(a*(m*b))^2 := by
    calc
      _ = 6*((K^2/J^2)*(a*(m*b))^2) := by ring
      _ ≤ 6*(η*(a*(m*b))^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have normalization := pow_le_pow_left₀ (mul_nonneg a0 (mul_nonneg m0.le b0.le)) normal 2
  have out := integral.trans (add_le_add scalar (rat.trans price))
  have collapse : 2*a^2*((240+3*closePrice)*η*(m*b)^2)+6*η*(a*(m*b))^2=
      (2*(240+3*closePrice)+6)*η*(a*(m*b))^2 := by ring
  rw [collapse] at out
  exact out.trans (mul_le_mul_of_nonneg_left normalization
    (mul_nonneg (by unfold closePrice;norm_num) η0))

#print axioms MainRoutedEarlyExcess.original

theorem debitOfExcess (u : Sampler) {n q M : ℕ} [NeZero q]
    (f : ℕ→ℕ→FieldIncidences.Form n)
    (I : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) (cap error : ℝ) (ep : 0<error)
    (mass : markedMean u M f (fun _ _ (_ : ZMod q) _ => 1)≤3)
    (tail : markedMean u M f (fun Q r t xs => (max (I Q r t xs-cap) 0)^2)≤error^2) :
    markedMean u M f (fun Q r t xs => if bad Q r t xs then I Q r t xs else 0)≤
      cap*markedMean u M f (fun Q r t xs => if bad Q r t xs then 1 else 0)+2*error := by
  let H := fun Q r t xs => max (I Q r t xs-cap) 0
  have weight : 0≤1/(2*error) := one_div_nonneg.mpr (mul_nonneg (by norm_num) ep.le)
  have x := orderedOnMarks u M f (fun Q r t xs => if bad Q r t xs then I Q r t xs else 0)
    (fun Q r t xs => cap*(if bad Q r t xs then 1 else 0)+
      (1/(2*error))*(H Q r t xs)^2+(error/2)*(1:ℝ)) (fun Q _ r _ t xs _ => by
      have sq : H Q r t xs≤(1/(2*error))*(H Q r t xs)^2+error/2 := by
        rw [show (1/(2*error))*(H Q r t xs)^2+error/2=((H Q r t xs)^2+error^2)/(2*error) by
          field_simp [ep.ne'] <;> ring]
        exact (le_div_iff₀ (mul_pos (by norm_num) ep)).mpr
          (by nlinarith only [sq_nonneg (H Q r t xs-error)])
      change (if bad Q r t xs then I Q r t xs else 0)≤
        cap*(if bad Q r t xs then 1 else 0)+(1/(2*error))*(H Q r t xs)^2+error/2*1
      by_cases h : bad Q r t xs
      · have atCap : I Q r t xs-cap≤H Q r t xs := le_max_left _ _
        simp only [if_pos h,mul_one]
        linarith only [sq,atCap]
      · have z := mul_nonneg weight (sq_nonneg (H Q r t xs))
        simp only [if_neg h,mul_zero,zero_add,mul_one]
        linarith only [z,ep])
  rw [addOnMarks,addOnMarks,scaleOnMarks,scaleOnMarks,scaleOnMarks] at x
  have e := mul_le_mul_of_nonneg_left tail weight
  have m := mul_le_mul_of_nonneg_left mass (half_pos ep).le
  have algebra : (1/(2*error))*error^2=error/2 := by field_simp [ep.ne'] <;> ring
  rw [algebra] at e
  linarith only [x,e,m]

#print axioms MainRoutedEarlyExcess.debitOfExcess
end MainRoutedEarlyExcess
