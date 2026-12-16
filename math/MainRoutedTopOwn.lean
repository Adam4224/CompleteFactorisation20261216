module

public import MainRoutedGate
public import MainRoutedMarked
public import FifthOwnSource
public import FifthPrintedHitPrice

@[expose] public section

/-! Astra 6.2. The completed original unmarked coefficient count on the
same physical top source in both of its routed windows. -/
noncomputable section
namespace MainRoutedTopOwn
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation FifthOwnFieldCount FifthOwnSeparated FifthSourcePairCase
open MainRoutedSchedule
open FifthOwnSource (samePoints prices tailChance shortChance anchor)
open scoped Classical Topology BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

theorem topTagCap : ∀ᶠ N : ℕ in atTop,∀j p,Tagged N j p → p≤sourceUpper N := by
  filter_upwards [windowBounds] with N windows
  intro j p ⟨_,s,hs,hp⟩
  have su : (s:ℝ)≤xfrac j*(topBits N:ℝ) := (windows j s hs).2
  have u := mul_le_mul_of_nonneg_right (xfracRange j).2 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
  have r : (s:ℝ)*36≤25*(topBits N:ℝ) := by linarith only [su,u]
  have hi : s≤25*topBits N/36 := (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast r)
  exact (mem_Ioc.mp hp).2.trans (Nat.pow_le_pow_right (by decide) hi)

theorem topGeometry : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,route j=0 →
    sourceWidth N j=parentV N ∧ childCeiling N j=childY N := by
  filter_upwards [MainRoutedMarked.initialStep] with N first
  intro j r
  constructor
  · simp [sourceWidth,r,parentV,levelBits,FifthHighBoxes.width]
  · simp [childCeiling,r,childY,first]

theorem shape (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀ p,p.Prime → p≤sourceUpper N →
    let M := fieldHeight N
    let V := parentV N
    let y := rationalCutoff N
    actualBadChance N p≤exp (-(workScale N/200)) ∧
    p∈sourcePrimes (p-1) ∧ p≤roughCutoff N ∧ y≤roughCutoff N ∧
    ∀Q∈fieldPrimes M,∀r∈offsets M,¬actualBad N p Q r →
      let S := ownPoints y M V p Q r
      exp ((1/200:ℝ)*ShortScoreDenominator.W N)≤(S.card:ℝ) ∧
      ((closePairs N S).card:ℝ)≤(52*(262145:ℝ)^2)*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ) := by
  filter_upwards [fifthSourceOriginalLaw rh,prices,meshRanges] with N population cash meshInfo
  intro p hp pCap M V y
  obtain ⟨pop,lower,bad,_whole,_exc,_grid⟩ := population p hp pCap
  let m := actualReference N p
  have pp := hp
  have p2 := pp.two_le
  have tag : p∈sourcePrimes (p-1) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pp⟩
  have ptop : p≤roughCutoff N := pCap.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show 25*topBits N/36≤topBits N by omega))
  refine ⟨by simpa only [neg_div] using bad,tag,ptop,cash.2.1,?_⟩
  intro Q hQ r hr good S
  have eq : actualPoints N p Q r=S := samePoints pp.pos
  obtain ⟨lo,_hi,cell⟩ := pop.good Q hQ r hr good
  rw [eq] at lo
  change m/2≤(S.card:ℝ) at lo
  have lowerS : exp ((1/200:ℝ)*ShortScoreDenominator.W N)≤(S.card:ℝ) := by
    rw [←cash.1,show (1/200:ℝ)*workScale N=workScale N/200 by ring]
    exact cash.2.2.1.trans ((div_le_div_of_nonneg_right lower (by norm_num : (0:ℝ)≤2)).trans lo)
  have jp : 0<ShortDescent.angleBins N := Nat.lt_of_lt_of_le (by decide : 0<2) meshInfo.1
  have vp : 0<V := by dsimp only [V,parentV];exact Nat.pow_pos (by decide)
  have cnt := FifthOwnThinGrid.onGood (N:=N) (y:=y) pp.pos hQ hr vp jp m cell
  change ((closePairs N (actualPoints N p Q r)).card:ℝ)≤_ at cnt
  rw [eq] at cnt
  have ms : m≤2*(S.card:ℝ) := by linarith only [lo]
  have square := pow_le_pow_left₀ pop.positive.le ms 2
  refine ⟨lowerS,cnt.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  nlinarith only [square]

private theorem yieldMargin : ∀ᶠ N : ℕ in atTop,
    2*exp (workScale N/400)≤(7/8)*exp (-(2048*H N))*exp (workScale N/200) := by
  filter_upwards [scaleTop.eventually_ge_atTop 3276800,timeTop.eventually_ge_atTop 1,
    workTop.eventually_ge_atTop 10000] with N mult hh big
  have amount := mul_le_mul_of_nonneg_right mult (zero_le_one.trans hh)
  change 3276800*H N≤workScale N at amount
  have log4 : log (4:ℝ)≤3 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have extra : 4*exp (workScale N/400)≤exp (-(2048*H N))*exp (workScale N/200) := by
    rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_add,←exp_add]
    exact exp_le_exp.mpr (by linarith only [log4,big,amount])
  nlinarith only [extra,exp_pos (workScale N/400)]

set_option maxRecDepth 2600 in
/-- One fixed rational environment, one base fixed before any prime is
queried, and the actual shared finite coefficient tape. -/
theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),
    ∀ b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃c e : ℕ→ℤ,
      FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
      (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧ (∀j,0≤e j ∧ e j≤1) ∧
      let f := fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b ∧
      ∀p,p.Prime → p≤sourceUpper N → ¬actualBad N p Q r →
        let μ := actualMean N n (FifthOwnSource.sourceCount N n Q r p f)
        (7/8)*referenceMass N n Q r (actualPoints N p Q r)≤μ ∧
        2*exp (workScale N/400)≤μ ∧
        tailChance N n Q r p f≤exp (-(64*ShortDescent.rate N)) ∧
        shortChance N n Q r p f≤exp (-(64*ShortDescent.rate N)) := by
  filter_upwards [ownFieldCount rh grh 1 (1/200) (52*(262145:ℝ)^2) (by norm_num) (by norm_num) (by norm_num),
    shape rh,FifthSourcePairCase.ownDensityFloor rh,yieldMargin,prices,
    FifthOwnSeparated.coefficientPrices] with N law pop floor margin cash coef
  intro n deg rough Q hQ r hr b monic ir bd
  obtain ⟨c,e,anch,digits,bits,ev,base,est⟩ := law n Q r deg rough hQ hr b monic ir bd
  refine ⟨c,e,anch,digits,bits,ev,base,?_⟩
  intro p pp pCap good
  let y := rationalCutoff N
  let S := ownPoints y (fieldHeight N) (parentV N) p Q r
  let f := fixed n Q r c e
  have eq : actualPoints N p Q r=S := samePoints pp.pos
  obtain ⟨_,tag,pt,yt,gr⟩ := pop p pp pCap
  obtain ⟨many,close⟩ := gr Q hQ r hr good
  obtain ⟨meanL,_,tail⟩ := est (p-1) p y tag pt yt many close
  let D := referenceMass N n Q r S
  have lower (v : ℕ×ℕ) (hv : v∈ownPoints y (ShortScorePhysicalWidth.fieldM N) (parentV N) p Q r) : exp (-(2048*H N))≤density N n Q r v := by
    change exp (-(2048*H N))≤FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊
    have fields : fieldHeight N=ShortScorePhysicalWidth.fieldM N := rfl
    have hQ' : Q∈fieldPrimes (ShortScorePhysicalWidth.fieldM N) := by rw [←fields]; exact hQ
    have hr' : r∈offsets (ShortScorePhysicalWidth.fieldM N) := by rw [←fields];exact hr
    with_reducible exact floor n (p-1) p Q r y deg hQ' hr' tag v hv
  have ds := sum_le_sum (s:=ownPoints y (ShortScorePhysicalWidth.fieldM N) (parentV N) p Q r) lower
  simp only [sum_const,nsmul_eq_mul] at ds
  change (S.card:ℝ)*exp (-(2048*H N))≤D at ds
  have scale := mul_le_mul_of_nonneg_right many (exp_pos (-(2048*H N))).le
  rw [←cash.1,show (1/200:ℝ)*workScale N=workScale N/200 by ring] at scale
  let μ := actualMean N n (FifthOwnSource.sourceCount N n Q r p f)
  have muEq : μ=actualMean N n (count N n Q r f S) := by
    dsimp only [μ,FifthOwnSource.sourceCount];rw [eq]
  change (7/8)*D≤_ at meanL
  have yield : 2*exp (workScale N/400)≤μ := by
    rw [muEq]
    exact le_trans (by nlinarith only [margin,ds,scale] : 2*exp (workScale N/400)≤(7/8)*D) meanL
  have tt : tailChance N n Q r p f≤exp (-(64*ShortDescent.rate N)) := by
    unfold tailChance FifthOwnSource.sourceCount;rw [eq];exact tail
  have scaled : (7/8)*referenceMass N n Q r (actualPoints N p Q r)≤μ := by
    rw [eq,muEq]
    exact meanL
  refine ⟨scaled,yield,tt,le_trans ?_ tt⟩
  unfold shortChance tailChance twoSidedProbability
  apply FifthOwnFieldCount.tapeOrdered coef.2.2.1 (by have := coef.1; omega)
  intro xs
  split
  · rename_i small
    have hit : μ/2 < |DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs-μ| := by
      linarith only [yield,small,neg_le_abs (DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs-μ)]
    rw [if_pos hit]
  · split <;> norm_num

private theorem averageFailure (M : ℕ) (env : 0<envSize M) (bad : ℕ→ℕ→Prop) (f : ℕ→ℕ→ℝ)
    (eps : ℝ) (eps0 : 0≤eps) (h : ∀Q∈fieldPrimes M,∀r∈offsets M,
      f Q r≤1 ∧ (¬bad Q r → f Q r≤eps)) :
    originalMean M f≤originalMean M (fun Q r => if bad Q r then 1 else 0)+eps := by
  let b := fun Q r => if bad Q r then (1:ℝ) else 0
  have up := originalMono M f (fun Q r => b Q r+eps) (by
    intro Q hQ r hr
    obtain ⟨unit,good⟩ := h Q hQ r hr
    by_cases e : bad Q r
    · simpa only [b,if_pos e] using unit.trans (le_add_of_nonneg_right eps0)
    · simpa only [b,if_neg e,zero_add] using good e)
  rw [meanAdd M b (fun _ _ => eps),meanConst M env eps] at up
  exact up

/-- The finite tape is a probability law even on an exceptional field. -/
private theorem indicatorBound {σ j d : ℕ} (sp : 0<σ) (jp : 0<j) (P : List (Option ℤ)→Prop) :
    DyadicCoefficientDraw.tape σ j d (fun xs => if P xs then 1 else 0)≤1 := by
  exact (tapeOrdered sp jp (fun xs => if P xs then 1 else 0) (fun _ => 1) (fun xs => by split <;> norm_num)).trans_eq (tapeOne σ j d)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),anchor N n Q r b (f Q r)) ∧
      ∀p,p.Prime → p≤sourceUpper N →
        originalMean (fieldHeight N) (fun Q r => tailChance N n Q r p (f Q r))≤(D N)^(-3*B N) ∧
        originalMean (fieldHeight N) (fun Q r => shortChance N n Q r p (f Q r))≤(D N)^(-3*B N) := by
  filter_upwards [accepted rh grh,shape rh,prices,primeMargins,
    fieldAndWidthTop.1.eventually_ge_atTop 32,FifthOwnSeparated.coefficientPrices] with N acc pop cash pm M32 coeff
  intro n deg rough b mon ir bd
  let M := fieldHeight N
  let T := exp (-(64*ShortDescent.rate N))
  have env : 0<envSize M := by
    have m2 : (1:ℝ)<M := by exact_mod_cast (show 1<M by change 1<fieldHeight N;omega)
    exact (div_pos (sq_pos_of_pos (zero_lt_one.trans m2)) (mul_pos (by norm_num) (log_pos m2))).trans_le
      (envLower rh M32 pm.2.1)
  let A := fun Q r (f : FieldIncidences.Form (n+2)) =>
    anchor N n Q r b f ∧ ∀p,p.Prime → p≤sourceUpper N → ¬actualBad N p Q r →
      tailChance N n Q r p f≤T ∧ shortChance N n Q r p f≤T
  have chooseBase (Q r : ℕ) : ∃f : FieldIncidences.Form (n+2), Q∈fieldPrimes M → r∈offsets M → A Q r f := by
    by_cases q : Q∈fieldPrimes M
    · by_cases off : r∈offsets M
      · obtain ⟨c,e,home,digits,bits,ev,base,valid⟩ := acc n deg rough Q q r off b mon ir bd
        exact ⟨fixed n Q r c e,fun _ _ => ⟨⟨c,e,rfl,home,digits,bits,ev,base⟩,fun p hp pCap good => (valid p hp pCap good).2.2⟩⟩
      · exact ⟨0,fun _ h => False.elim (off h)⟩
    · exact ⟨0,fun h _ => False.elim (q h)⟩
  choose f select using chooseBase
  refine ⟨f,fun Q hQ r hr => (select Q r hQ hr).1,?_⟩
  intro p hp pCap
  have bad := (pop p hp pCap).1
  have charge : actualBadChance N p+T≤(D N)^(-3*B N) :=
    (add_le_add_left (bad.trans cash.2.2.2.2) T).trans
      (by rw [←two_mul];exact cash.2.2.2.1)
  have spos := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have T0 : 0≤T := (exp_pos _).le
  constructor
  · exact (averageFailure M env (actualBad N p) _ T T0 (fun Q hQ r hr =>
      ⟨indicatorBound spos jp _,fun good => ((select Q r hQ hr).2 p hp pCap good).1⟩)).trans charge
  · exact (averageFailure M env (actualBad N p) _ T T0 (fun Q hQ r hr =>
      ⟨indicatorBound spos jp _,fun good => ((select Q r hQ hr).2 p hp pCap good).2⟩)).trans charge


/-- The top source points and its physical count occupy the exact same
completed dyadic coefficient sample in either printed window. -/
theorem tapeIdentity {N : ℕ} {j : Fin 5}
    (w : sourceWidth N j=parentV N) (cut : childCeiling N j=childY N)
    (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    ((MainRoutedRaw.ordinaryPoints N n j p Q r f xs).card:ℝ)=
      DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs := by
  have eq : MainRoutedRaw.ordinaryPoints N n j p Q r f xs=FifthOwnRawSearch.smoothPoints N n p Q r f xs := by
    simp only [MainRoutedRaw.ordinaryPoints,MainRoutedRaw.rationalPoints,FifthOwnRawSearch.smoothPoints,actualPoints,w,cut]
  rw [eq,FifthOwnRawSearch.smoothCard]

theorem meanIdentity {N : ℕ} {j : Fin 5}
    (w : sourceWidth N j=parentV N) (cut : childCeiling N j=childY N)
    (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) :
    MainRoutedRaw.μ N n j p Q r f=actualMean N n (FifthOwnSource.sourceCount N n Q r p f) := by
  unfold MainRoutedRaw.μ
  change _=DyadicCoefficientDraw.tape _ _ _ (fun xs => DyadicSearchLaw.completed _ xs)
  exact congrArg (DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2))
    (funext (tapeIdentity w cut n p Q r f))

open FifthIncomingPublic (BaseFamily)

theorem fixedSetup
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (n : ℕ), n+2=mainDegree N → (∀l,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ (b : Polynomial (ZMod 2)), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀base : BaseFamily N n (fieldHeight N) b,
    ∀ (j : Fin 5) (p Q r : ℕ), route j=0 → Tagged N j p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ¬bad (mesh N) (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p Q r →
    let f := base.form Q r
    let m := MainRoutedRaw.μ N n j p Q r f
    let R := MainRoutedRaw.rationalPoints N j p Q r
    2*exp (workScale N/400)≤m ∧
    (R.card:ℝ)*exp (-(MainRoutedRaw.algebraicLoss reserve*H N))≤m ∧
    DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
      (fun xs => if m/2 < |((MainRoutedRaw.ordinaryPoints N n j p Q r f xs).card:ℝ)-m| then 1 else 0)≤
        exp (-(64*ShortDescent.rate N)) := by
  let ε := MainRoutedRaw.lossReserve reserve
  have eps : 0<ε := lt_min (by norm_num) (by positivity)
  filter_upwards [accepted rh grh,topGeometry,topTagCap,
    FifthPrintedHitPrice.ownPointFloor rh (ε/2) (half_pos eps),
    fieldAndWidthTop.1.eventually_ge_atTop 32,timeTop.eventually_ge_atTop (2/ε)]
    with N count geo cap floor m32 time
  intro n deg rough b mono irr bdeg base j p Q r top hp hQ hr good f m R
  obtain ⟨wid,cut⟩ := geo j top
  have goodTop : ¬actualBad N p Q r := by
    rw [wid] at good
    exact good
  obtain ⟨c,e,anc,cd,ce,cf,cb,valid⟩ := count n deg rough Q hQ r hr b mono irr bdeg
  obtain ⟨M0,Y0,twosided,_⟩ := valid p hp.1 (cap j p hp) goodTop
  obtain ⟨an,bn,en,fn,bin⟩ := base.valid Q hQ r hr
  have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
  have data := fieldPrimeData hQ
  letI : Fact Q.Prime := ⟨data.1⟩
  have big : 2<Q := by omega
  have odd := data.1.odd_of_ne_two big.ne'
  have fEq : f=fixed n Q r c e := by
    change (base.form Q r)=_
    exact CenteredFieldUniqueness.form odd rp (offsetLt hQ hr) _ _ _ _ an anc bn cd en ce fn cf (bin.trans cb.symm)
  have mEq : m=actualMean N n (FifthOwnSource.sourceCount N n Q r p (fixed n Q r c e)) := by
    dsimp only [m]
    rw [meanIdentity wid cut,fEq]
  refine ⟨mEq ▸ Y0,?_,?_⟩
  · have pointTag : p∈sourcePrimes (p-1) :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have b := hp.1.two_le;omega,by have b := hp.1.two_le;omega⟩,hp.1⟩
    have equ : actualPoints N p Q r=ownPoints (rationalCutoff N) (fieldHeight N) (parentV N) p Q r :=
      samePoints hp.1.pos
    have each (v : ℕ×ℕ)
        (hv : v∈ownPoints (rationalCutoff N) (fieldHeight N) (parentV N) p Q r) :
        exp (-((5063/15000+ε/2)*H N))≤density N n Q r v := by
      change exp (-((5063/15000+ε/2)*H N))≤FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊
      have model : ShortScorePhysicalWidth.fieldM N=fieldHeight N := rfl
      rw [model] at floor
      with_reducible exact floor n (p-1) p Q r (rationalCutoff N) deg hQ hr pointTag v hv
    have S := sum_le_sum (s:=ownPoints (rationalCutoff N) (fieldHeight N) (parentV N) p Q r) each
    rw [←equ] at S
    simp only [sum_const,nsmul_eq_mul] at S
    have sEq : R=actualPoints N p Q r := by dsimp only [R,MainRoutedRaw.rationalPoints,actualPoints];rw [wid]
    have fee : exp (-(MainRoutedRaw.algebraicLoss reserve*H N))≤(7/8:ℝ)*exp (-((5063/15000+ε/2)*H N)) := by
      have bud : 2≤ε*H N := by
        have x := (div_le_iff₀ eps).mp time
        simpa only [mul_comm] using x
      have lc : -1≤log (7/8:ℝ) := by
        have ee : exp (-1)≤(7/8:ℝ) := by
          rw [exp_neg]
          have e2 : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp 1]
          have lo : (exp 1)⁻¹≤(1/2:ℝ) := by
            simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) e2
          exact lo.trans (by norm_num)
        have s := log_le_log (exp_pos _) ee
        rwa [log_exp] at s
      rw [←exp_log (by norm_num : (0:ℝ)<7/8),←exp_add]
      apply exp_le_exp.mpr
      change -(((5063/15000:ℝ)+ε)*H N)≤_
      nlinarith only [bud,lc]
    rw [sEq,mEq]
    calc
      _ ≤ (7/8:ℝ)*((actualPoints N p Q r).card*exp (-((5063/15000+ε/2)*H N))) := by
        rw [←mul_assoc,mul_comm (7/8:ℝ),mul_assoc]
        exact mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg _)
      _ ≤ (7/8:ℝ)*referenceMass N n Q r (actualPoints N p Q r) :=
        mul_le_mul_of_nonneg_left S (by norm_num)
      _ ≤ _ := M0
  · unfold tailChance twoSidedProbability at twosided
    simp_rw [tapeIdentity wid cut n p Q r f,mEq,fEq]
    exact twosided


def fails (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : Prop :=
  bad (mesh N) (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p Q r ∨
    let m := MainRoutedRaw.μ N n j p Q r f
    m/2 < |((MainRoutedRaw.ordinaryPoints N n j p Q r f xs).card:ℝ)-m|

theorem fixedOriginalTail (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (n : ℕ), n+2=mainDegree N → (∀l,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ (b : Polynomial (ZMod 2)), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀base : BaseFamily N n (fieldHeight N) b,
    ∀ (j : Fin 5) (p : ℕ), route j=0 → Tagged N j p →
    originalMean (fieldHeight N) (fun Q r =>
      DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (fun xs => if fails N n j p Q r (base.form Q r) xs then 1 else 0))≤(D N)^(-3*B N) := by
  filter_upwards [fixedSetup rh grh 1 (by norm_num),topGeometry,topTagCap,fifthSourceOriginalLaw rh,
    prices,primeMargins,fieldAndWidthTop.1.eventually_ge_atTop 32,coefficientPrices]
    with N own geom cap pop cash price m32 sizes
  intro n deg rough b mono irr bd base j p top hp
  let M := fieldHeight N
  let T := exp (-(64*ShortDescent.rate N))
  obtain ⟨wid,_⟩ := geom j top
  have env : 0<envSize M := by
    have m2 : (1:ℝ)<M := by dsimp only [M];exact_mod_cast ((by decide : 1<32).trans_le m32)
    exact (div_pos (sq_pos_of_pos (zero_lt_one.trans m2)) (mul_pos (by norm_num) (log_pos m2))).trans_le
      (envLower rh m32 price.2.1)
  have sp := sizes.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le sizes.1
  have bad : actualBadChance N p≤exp (-(workScale N/200)) := by
    simpa only [neg_div] using (pop p hp.1 (cap j p hp)).2.2.1
  have tail : actualBadChance N p+T≤(D N)^(-3*B N) :=
    (add_le_add_left (bad.trans cash.2.2.2.2) T).trans
      (by rw [←two_mul];exact cash.2.2.2.1)
  refine le_trans ?_ tail
  apply averageFailure M env (actualBad N p) _ T (exp_pos _).le
  intro Q hQ r hr
  constructor
  · exact indicatorBound sp jp _
  · intro good
    have G : ¬FifthOwnRationalPopulation.bad (mesh N) (rationalCutoff N) (fieldHeight N)
        (sourceWidth N j) p Q r := by rw [wid];exact good
    have s := (own n deg rough b mono irr bd base j p Q r top hp hQ hr G).2.2
    simp only [fails,or_iff_right G]
    exact s

theorem fixedStop (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (n : ℕ), n+2=mainDegree N → (∀l,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ (b : Polynomial (ZMod 2)), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀base : BaseFamily N n (fieldHeight N) b,
    ∀ (j : Fin 5) (p Q r : ℕ), route j=0 → Tagged N j p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ xs : List (Option ℤ), ¬fails N n j p Q r (base.form Q r) xs →
    let D := MainRoutedRaw.domain N j p Q r
    let Z := MainRoutedRaw.ordinaryPoints N n j p Q r (base.form Q r) xs
    ∀ {GR GA : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA] {History : Type*}
      (rational : History→FifthPrintedStoppedSource.Point→GR→FifthPrintedGateWiring.Report)
      (algebraic : History→FifthPrintedStoppedSource.Point→GR→GA→FifthPrintedGateWiring.Report),
    MainRoutedGate.Tails j N n p Q r (base.form Q r) xs Z rational algebraic →
    ∀(step : History→FifthPrintedStoppedSource.Block D (GR×GA)→History) (h : History),
      FifthPrintedStoppedSource.abortProbability (FifthPrintedStoppedSource.blocks D (GR×GA))
        (FifthPrintedStoppedSource.observe N D Z
          (MainRoutedGate.sourceCall j N n p Q r (base.form Q r) xs rational algebraic (fun _ _ _ _ => false)))
        step N reserve h ≤1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  filter_upwards [fixedSetup rh grh reserve positive,MainRoutedGate.ordinaryFirstHit rh reserve positive]
    with N count stopping
  intro n deg rough b mono irr bd base j p Q r top tag hQ hr xs good D Z
    GR fGR nGR GA fGA nGA History rational algebraic tails step h
  have non := not_or.mp good
  have setup := count n deg rough b mono irr bd base j p Q r top tag hQ hr non.1
  let m := MainRoutedRaw.μ N n j p Q r (base.form Q r)
  have pos : 0<m := (mul_pos (by norm_num) (exp_pos _)).trans_le setup.1
  have card : |(Z.card:ℝ)-m|≤m/2 := le_of_not_gt non.2
  have countLow : m/2≤Z.card := by linarith only [(abs_le.mp card).1]
  have countUp : (Z.card:ℝ)≤3*m/2 := by linarith only [(abs_le.mp card).2]
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra no
    have e : Z=∅ := by simp only [Z,MainRoutedRaw.ordinaryPoints,if_neg no]
    rw [e,card_empty,Nat.cast_zero] at countLow
    linarith only [countLow,pos]
  with_reducible
    exact stopping j p Q r n tag hQ hr (base.form Q r) xs done
      non.1 setup.2.1 countLow countUp rational algebraic tails step h

#print axioms MainRoutedTopOwn.fixedOriginalTail
#print axioms MainRoutedTopOwn.fixedStop
#print axioms MainRoutedTopOwn.fixedSetup
#print axioms MainRoutedTopOwn.topTagCap
#print axioms MainRoutedTopOwn.accepted
#print axioms MainRoutedTopOwn.original
end MainRoutedTopOwn
