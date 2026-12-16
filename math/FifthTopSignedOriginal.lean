module

public import FifthTopObservables
public import SamplingPrimeL1
import all FifthIncomingPublic
import all FifthOwnGlobalMoment

@[expose] public section

/-! Astra 6.2. The signed square on the original rational draw of
either top source. All rational histograms remain in the expectation. -/
noncomputable section
namespace FifthTopSignedOriginal

open Filter Finset Real FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthOwnFieldCount
open FifthSourcePairCase FifthOwnSeparated FifthIncomingPublic MainRoutedSchedule IntegerInputScales
open private budgets gridConstant goodExists from FifthOwnGlobalMoment
open private linearCard from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxHeartbeats 7200000
set_option maxRecDepth 16000


private theorem paidDiagonal (m d K h w R : ℝ) (mp : 0<m) (dp : 0<d) (K0 : 0≤K)
    (lowD : exp (-(2048*h))/2≤d) (ref : exp (w/100)≤m)
    (badPrice : (4*exp (4096*h)+4*K)*exp (-(w/200))≤1)
    (weak : exp (-(w/200))≤exp (-(64*R))) :
    4*m≤4*exp (-(64*R))*(m*d)^2 := by
  have D2 : 1/d^2≤4*exp (4096*h) := by
    apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr
    have p := pow_le_pow_left₀ (by positivity : 0≤exp (-(2048*h))/2) lowD 2
    have t := mul_le_mul_of_nonneg_left p (by positivity : 0≤4*exp (4096*h))
    have id : (4*exp (4096*h))*(exp (-(2048*h))/2)^2=1 := by
      calc
        _ = exp (4096*h)*(exp (-(2048*h)))^2 := by ring
        _ = _ := by rw [sq,←exp_add,←exp_add,show 4096*h+(-(2048*h)+ -(2048*h))=0 by ring,exp_zero]
    rwa [id] at t
  let e := exp (-(w/200))
  have pay : (1/d^2)*e≤1 := calc
    _ ≤ (4*exp (4096*h)+4*K)*e :=
      mul_le_mul_of_nonneg_right (D2.trans (le_add_of_nonneg_right (by positivity))) (exp_pos _).le
    _ ≤ _ := badPrice
  have q2 : e≤d^2 := by
    have e0 := mul_le_mul_of_nonneg_right pay (sq_nonneg d)
    rw [one_mul,show 1/d^2*e*d^2=e by field_simp [dp.ne']] at e0
    exact e0
  have ab : 1≤m*e^2 := by
    have v := mul_le_mul_of_nonneg_right ref (sq_nonneg e)
    have id : exp (w/100)*e^2=1 := calc
      _ = exp (w/100+ (-(w/200)+ -(w/200))) := by dsimp only [e];rw [sq,←exp_add,←exp_add]
      _ = _ := by rw [show w/100+ (-(w/200)+ -(w/200))=0 by ring,exp_zero]
    exact id ▸ v
  have p : e^2≤exp (-(64*R))*d^2 := by
    rw [sq]
    exact mul_le_mul weak q2 (exp_pos (-(w/200))).le (exp_pos (-(64*R))).le
  have yes : 1≤m*(exp (-(64*R))*d^2) := ab.trans (mul_le_mul_of_nonneg_left p mp.le)
  have z := mul_le_mul_of_nonneg_right yes (mul_nonneg (by norm_num : (0:ℝ)≤4) mp.le)
  simpa only [one_mul] using z.trans_eq (by ring)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N → MainPrivateGenusLimit.Rough N →
    ∀{F : Polynomial (ZMod 2)},F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀base : BaseFamily N n (fieldHeight N) F,∀ (j : Fin 5) (p : ℕ),route j=0 → Tagged N j p →
    let m := actualReference N p
    let d := FifthOwnGlobalMoment.commonDensity N
    let σ := ShortScorePhysicalWidth.sigma N
    let Z := fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (base.form Q r) xs).card:ℝ)
    let U := fun Q r xs=>FifthTopProxyOriginal.summedProxy N n j p Q r (base.form Q r) xs
    0<m ∧ 0<d ∧
      originalMean (fieldHeight N) (fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2)
        (fun xs=>(Z Q r xs-U Q r xs)^2))≤50*exp (-(64*ShortDescent.rate N))*(m*d)^2 := by
  filter_upwards [roughFar rh grh 1 zero_lt_one,ownScalar rh 1 zero_lt_one,
    FifthSourcePositiveRows.ownDensityNear rh,FifthSourcePositiveRows.ownDyadicPair rh grh,
    MainRoutedTopOwn.topTagCap,MainRoutedTopOwn.topGeometry,fifthSourceOriginalLaw rh,
    FifthOwnSeparated.coefficientPrices,ownDensityFloor rh,budgets,FifthOwnSource.prices,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N far scalar near pair tag geom pop size floor dPrice cash env
  intro n deg rough F mon irr fd base j p routed tagged m d σ Z U
  have hEq : ShortScorePhysicalWidth.fieldM N=fieldHeight N := rfl
  rw [hEq] at far scalar near pair floor
  have rgh : ∀ l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N := rough
  let M := fieldHeight N
  let V := parentV N
  let y := rationalCutoff N
  let T := fun Q r=>ownPoints y M V p Q r
  let R := ShortDescent.rate N
  let L := proxyCap N 1
  let K := jointCap N 30760
  let η := exp (-(76*R))
  obtain ⟨width,cut⟩:=geom j routed
  obtain ⟨population,ref,rare,whole,_exception,grid⟩:=pop p tagged.1 (tag j p tagged)
  obtain ⟨L0,K0,polyK,_polyL,ang,_smallM,_smallB,_exsq,badTiny,badPrice⟩ := dPrice
  obtain ⟨large,d8,sp,_,R1,_Rcap⟩ := size
  let jp : 0<N.size := (by decide : 0<64).trans_le large
  have mp : 0<m := population.positive
  have ht : p∈sourcePrimes (p-1) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have h:=tagged.1.two_le;omega,
    by have h:=tagged.1.two_le;omega⟩,tagged.1⟩
  have pt : p≤roughCutoff N := (tag j p tagged).trans
    (Nat.pow_le_pow_right (by decide) (show 25*topBits N/36≤topBits N by omega))
  have yTop : y≤roughCutoff N := cash.2.1
  have R0 : 0≤R := zero_le_one.trans R1
  have exactPoints (Q r : ℕ) : actualPoints N p Q r=T Q r := FifthOwnSource.samePoints tagged.1.pos
  have routedPoints (Q r : ℕ) : MainRoutedRaw.rationalPoints N j p Q r=T Q r := by
    rw [MainRoutedRaw.rationalPoints,width]
    exact exactPoints Q r
  have envp : 0<envSize M := env.2.2.1
  have rareSmall : actualBadChance N p<1 :=
    ((by simpa only [neg_div] using rare : actualBadChance N p≤exp (-(workScale N/200))).trans badTiny).trans_lt (by norm_num)
  obtain ⟨Q₀,hQ₀,r₀,hr₀,good₀⟩ := goodExists envp rareSmall
  have size₀ : (0:ℝ)<(T Q₀ r₀).card := by
    have lower := (population.good Q₀ hQ₀ r₀ hr₀ good₀).1
    rw [exactPoints] at lower
    exact (half_pos mp).trans_le lower
  obtain ⟨v₀,hv₀⟩ := card_pos.mp (Nat.cast_pos.mp size₀)
  have compare (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (v : ℕ×ℕ) (hv : v∈T Q r) :
      0<d ∧ d≤density N n Q r v ∧ density N n Q r v≤2*d := by
    with_reducible
      simpa only [d,FifthOwnGlobalMoment.commonDensity,density] using near n (p-1) p Q r y deg hQ hr ht v hv
  have dp : 0<d := (compare Q₀ hQ₀ r₀ hr₀ v₀ hv₀).1
  have lowD : exp (-(2048*H N))/2≤d := by
    have lo : exp (-(2048*H N))≤density N n Q₀ r₀ v₀ := by
      with_reducible
        simpa only [density] using floor n (p-1) p Q₀ r₀ y deg hQ₀ hr₀ ht v₀ hv₀
    linarith only [lo,(compare Q₀ hQ₀ r₀ hr₀ v₀ hv₀).2.2]
  have cap (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (v : ℕ×ℕ) (hv : v∈T Q r)
      (a : Fin (n+2)→ℤ) :
      0≤pointProxy N n Q r 1 (base.form Q r) v a ∧ pointProxy N n Q r 1 (base.form Q r) v a≤L*density N n Q r v := by
    have data := base.valid Q hQ r hr
    with_reducible
      simpa only [BaseFamily.form,L] using
        (scalar n Q r (p-1) p y (base.c Q r) (base.e Q r) deg hQ hr ht data.1 data.2.1 data.2.2.1 v hv).2.1 a
  have joint (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (vw : (ℕ×ℕ)×(ℕ×ℕ))
      (hvw : vw∈closePairs N (T Q r)) :
      actualMean N n (fun a=>pointCount N n Q r (base.form Q r) vw.1 a*pointCount N n Q r (base.form Q r) vw.2 a)
        ≤ K*(density N n Q r vw.1*density N n Q r vw.2) := by
    obtain ⟨inProd,neq,_⟩ := mem_filter.mp hvw
    obtain ⟨hv,hw⟩ := mem_product.mp inProd
    obtain ⟨home,digits,bits,anchor,binary⟩ := base.valid Q hQ r hr
    let f := fixed n Q r (base.c Q r) (base.e Q r)
    have red : baseForm 2 f=F := binary
    have e : FieldIncidences.evaluation f (r,Q)=N := anchor
    have Qu := (samplingPrimeAbove N Q large d8 hQ).2
    have unit (v : ℕ×ℕ) (hv : v∈T Q r) : IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
      with_reducible
        exact @ownBaseUnit n y M V (p-1) p Q r N (roughCutoff N) f ht hQ hr pt yTop Qu rgh e
          (red.symm ▸ irr) (red.symm ▸ mon) (red.symm ▸ fd) v hv
    with_reducible
      have H := pair n (p-1) p Q r y (base.c Q r) (base.e Q r) deg hQ hr ht
        (by rwa [←deg]) (by rwa [←deg]) bits vw.1 vw.2 hv hw (unit vw.1 hv) (unit vw.2 hw) neq
      simpa only [BaseFamily.form,actualMean,finiteMean,pointCount,fieldValue,FifthRetainedPair.ordinary,K,jointCap,density,mul_assoc] using H
  have ffar (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) :
      |pairContribution N n Q r 1 (base.form Q r) (farPairs N (T Q r))|≤(referenceMass N n Q r (T Q r))^2*η := by
    obtain ⟨c,e,home,digits,bits,ev,red,h⟩:=far n Q r deg rgh hQ hr F mon irr fd
    obtain ⟨an,bn,en,fn,bin⟩:=base.valid Q hQ r hr
    have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
    have data := fieldPrimeData hQ
    letI : Fact Q.Prime := ⟨data.1⟩
    have big : 2<Q := by
      have m32 : 32≤M := env.1
      have _lo : 3*M/4<Q := data.2.1
      omega
    have odd := data.1.odd_of_ne_two big.ne'
    have fEq : base.form Q r=fixed n Q r c e :=
      CenteredFieldUniqueness.form odd rp (offsetLt hQ hr) _ _ _ _ an home bn digits en bits fn ev (bin.trans red.symm)
    rw [fEq]
    with_reducible exact h (p-1) p y ht pt yTop
  let J := ShortDescent.angleBins N
  have Jp : 0<(J:ℝ) := (exp_pos _).trans_le (Nat.le_ceil (ShortDescent.angleScale N))
  have eqg : (13*(J:ℝ))*((2*(262144:ℝ)^2+2)*m^2/(J:ℝ)^2)≤gridConstant*m^2/J := by
    have id : (13*(J:ℝ))*((2*(262144:ℝ)^2+2)*m^2/(J:ℝ)^2) =
        (13*(2*(262144:ℝ)^2+2))*m^2/J := by field_simp [Jp.ne']
    rw [id]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num [gridConstant]) (sq_nonneg m)) Jp.le
  have close : originalMean M (fun Q r=>((closePairs N (T Q r)).card:ℝ))≤gridConstant*m^2/J := by
    have vp : 0<V := by dsimp only [V,parentV]; exact Nat.pow_pos (by decide)
    have h := FifthOwnThinGrid.onOriginal (N:=N) (y:=y) (M:=M) (p:=p)
      tagged.1.pos vp (Nat.cast_pos.mp Jp) _
      (by exact grid)
    change originalMean M (fun Q r=>((closePairs N (actualPoints N p Q r)).card:ℝ))≤_ at h
    simp_rw [exactPoints] at h
    exact h.trans eqg
  have nSquare : originalMean M (fun Q r=>((T Q r).card:ℝ)^2)≤10*m^2 := by simpa only [←exactPoints] using whole
  have nFirst : originalMean M (fun Q r=>((T Q r).card:ℝ))≤4*m := by
    have linear (c : ℝ) : c≤m+(1/(4*m))*c^2 := by
      rw [show (1/(4*m))*c^2=c^2/(4*m) by ring]
      exact linearCard c m mp
    have h := originalMono M (fun Q r=>((T Q r).card:ℝ))
      (fun Q r=>m+(1/(4*m))*((T Q r).card:ℝ)^2) (fun Q _ r _=>linear (T Q r).card)
    rw [SamplingPrimeL1.meanAdd,SamplingPrimeTilt.constant M envp,originalScale] at h
    refine h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left nSquare (by positivity)) _).trans ?_)
    rw [show (1/(4*m))*(10*m^2)=(5/2)*m by field_simp [mp.ne'];ring]
    linarith only [mp]
  have diag : 4*m≤4*exp (-(64*R))*(m*d)^2 :=
    paidDiagonal m d K (H N) (workScale N) R mp dp K0 lowD ref badPrice cash.2.2.2.2
  have closeDebt : (4*d^2*(K+L^2))*(gridConstant*m^2/J)≤exp (-(64*R))*(m*d)^2 := by
    have prod := mul_le_mul_of_nonneg_right polyK (by norm_num [gridConstant] : (0:ℝ)≤4*gridConstant)
    have cmp := (div_le_div_of_nonneg_right prod Jp.le).trans_eq (by ring :
      exp R*(4*gridConstant)/(J:ℝ)=(4*gridConstant)*exp R/J)
    have small : exp (-(65*R))≤exp (-(64*R)) := exp_le_exp.mpr (by linarith only [R0])
    have price : (K+L^2)*(4*gridConstant)/J≤exp (-(64*R)) := cmp.trans (ang.trans small)
    have s:=mul_le_mul_of_nonneg_right price (sq_nonneg (m*d))
    exact le_trans (show (4*d^2*(K+L^2))*(gridConstant*m^2/J)=
      (K+L^2)*(4*gridConstant)/J*(m*d)^2 by ring).le s
  have farDebt : (4*d^2*η)*(10*m^2)≤40*exp (-(64*R))*(m*d)^2 := by
    have cmp : η≤exp (-(64*R)) := exp_le_exp.mpr (by linarith only [R0])
    calc
      _ = η*(40*(m*d)^2) := by ring
      _ ≤ exp (-(64*R))*(40*(m*d)^2) := mul_le_mul_of_nonneg_right cmp (by positivity)
      _ = _ := by ring
  have c0 : 0≤4*d^2*(K+L^2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg d)) (add_nonneg K0 (sq_nonneg L))
  have f0 : 0≤4*d^2*η := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg d)) (exp_pos (-(76*R))).le
  have cPay : (4*d^2*(K+L^2))*originalMean M (fun Q r=>((closePairs N (T Q r)).card:ℝ))≤
      exp (-(64*R))*(m*d)^2 := (mul_le_mul_of_nonneg_left close c0).trans closeDebt
  have fPay : (4*d^2*η)*originalMean M (fun Q r=>((T Q r).card:ℝ)^2)≤40*exp (-(64*R))*(m*d)^2 :=
    (mul_le_mul_of_nonneg_left nSquare f0).trans farDebt
  have densityCap (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (v : ℕ×ℕ) (hv : v∈T Q r) : density N n Q r v≤2*d := (compare Q hQ r hr v hv).2.2
  have h := averagedSquare N n M V p y 1 L K η d base.form sp jp L0 K0 (exp_pos (-(76*R))).le dp.le
    cap densityCap joint ffar
  have paid := h.trans (add_le_add (add_le_add (nFirst.trans diag) cPay) fPay)
  have tape (Q r : ℕ) (xs : List (Option ℤ)) :
      (Z Q r xs-U Q r xs)^2=DyadicSearchLaw.completed
        (fun a=>(residual N n Q r 1 (base.form Q r) (T Q r) a)^2) xs := by
    have h := MainRoutedTopOwn.tapeIdentity width cut n p Q r (base.form Q r) xs
    change Z Q r xs=_ at h
    rw [h,FifthOwnSource.sourceCount,exactPoints]
    simp only [U,FifthTopProxyOriginal.summedProxy,routedPoints,DyadicSearchLaw.completed]
    split_ifs with _complete
    · rw [countDecompose]
      ring
    · norm_num
  simp_rw [tape]
  have final : 4*exp (-(64*R))*(m*d)^2+exp (-(64*R))*(m*d)^2+40*exp (-(64*R))*(m*d)^2≤
      50*exp (-(64*R))*(m*d)^2 := by
    have a := mul_nonneg (exp_pos (-(64*R))).le (sq_nonneg (m*d))
    nlinarith only [a]
  exact ⟨mp,dp,paid.trans final⟩

end FifthTopSignedOriginal
#print axioms FifthTopSignedOriginal.original
