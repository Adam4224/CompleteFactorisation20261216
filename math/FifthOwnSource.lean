module

public import FifthOwnFieldCount
public import FifthOwnThinGrid
public import FifthOwnRationalPopulation

@[expose] public section

/-! Astra 6.2. One concrete prescribed source prime, with its printed
window, rational draws and full bounded coefficient tape. -/
noncomputable section
namespace FifthOwnSource
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase FifthOwnRationalPopulation
open FifthOwnFieldCount FifthSourcePairCase FifthOwnSeparated
open scoped BigOperators Classical

theorem samePoints {y M V p Q r : ℕ} (pp : 0<p) :
    FifthOwnRationalPopulation.points y M V p Q r=ownPoints y M V p Q r :=
  pointTag pp (0:ZMod 1) (nums y M V p) (dens V)

theorem prices : ∀ᶠ N : ℕ in atTop,
    workScale N=ShortScoreDenominator.W N ∧ rationalCutoff N≤roughCutoff N ∧
    exp (workScale N/200)≤exp (workScale N/100)/2 ∧
    2*exp (-(64*ShortDescent.rate N))≤(D N)^(-3*B N) ∧
    exp (-(workScale N/200))≤exp (-(64*ShortDescent.rate N)) := by
  filter_upwards [mainRanges,scaleTop.eventually_ge_atTop 2200,workTop.eventually_ge_atTop 1000,
    IntegerInputScales.geometry,IntegerInputScales.bits,IntegerInputScales.Ltop.eventually_ge_atTop 1,
    ShortDescent.logarithmBudget 1536 (by norm_num) 4 (by norm_num : (0:ℝ)<13/100),
    Dtop.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).eventually_ge_atTop 12800)] with N sz scale work g b LL poly surplus
  let d := D N
  let R := ShortDescent.rate N
  have d1 : 1≤d := g.1
  have dp := zero_lt_one.trans_le d1
  have hz : 0≤H N := mul_nonneg (rpow_nonneg dp.le _) (zero_le_one.trans g.2.1)
  have workEq : workScale N=ShortScoreDenominator.W N := by
    unfold workScale rootScale H ShortScoreDenominator.W
    rw [←mul_assoc,←rpow_add dp]
    congr 2
    norm_num
  have bitRoom := sz.2.2.2.2.2.2.2
  have inf := mul_le_mul_of_nonneg_right scale hz
  change 2200*H N≤workScale N at inf
  have yPos : (0:ℝ)<rationalCutoff N := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have Ypos : (0:ℝ)<roughCutoff N := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have log2le : Real.log (2:ℝ)≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cut : rationalCutoff N≤roughCutoff N := by
    apply Nat.cast_le.mp ((log_le_log_iff yPos Ypos).mp ?_)
    change log ((2^rationalBits N:ℕ):ℝ)≤log ((2^topBits N:ℕ):ℝ)
    simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow] at bitRoom ⊢
    linarith only [bitRoom,inf,sz.1,work]
  have split : exp (workScale N/200)≤exp (workScale N/100)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
    apply exp_le_exp.mpr
    linarith only [work,log2le]
  have r1 : 1≤R := one_le_rpow d1 (by norm_num)
  have logBound : log d≤L N := log_le_log dp (by change d≤2*d;linarith only [dp])
  have bd := mul_le_mul b logBound (log_nonneg d1) (mul_nonneg (by norm_num : (0:ℝ)≤512) (pow_nonneg (zero_le_one.trans LL) 3))
  have charge : 3*B N*log d≤R := by
    change B N*log d≤512*L N^3*L N at bd
    change 1536*L N^4≤R at poly
    nlinarith only [bd,poly]
  have paper : 2*exp (-(64*R))≤d^(-3*B N) := by
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,rpow_def_of_pos dp]
    apply exp_le_exp.mpr
    nlinarith only [log2le,r1,charge]
  have debt : 12800*R≤workScale N := by
    have h := mul_le_mul_of_nonneg_right surplus (rpow_nonneg dp.le (13/100:ℝ))
    change 12800*R≤d^(1/3:ℝ)*d^(13/100:ℝ) at h
    rw [←rpow_add dp] at h
    have growth := rpow_le_rpow_of_exponent_le d1 (by norm_num : (1/3:ℝ)+13/100≤2/3)
    have more := le_mul_of_one_le_right (rpow_nonneg dp.le (2/3:ℝ)) g.2.1
    rw [workEq]
    exact h.trans (growth.trans more)
  refine ⟨workEq,cut,split,paper,exp_le_exp.mpr ?_⟩
  change -(workScale N/200)≤ -(64*R)
  linarith only [debt]

/-- The lower and angular quotas required by the coefficient count, on every
accepted rational environment, for every actual fifth-window prime. -/
theorem shape (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀ p,printedWindow N p →
    let M := fieldHeight N
    let V := parentV N
    let y := rationalCutoff N
    actualBadChance N p≤exp (-(workScale N/200)) ∧
    p∈sourcePrimes (p-1) ∧ p≤roughCutoff N ∧ y≤roughCutoff N ∧
    ∀Q∈fieldPrimes M,∀r∈offsets M,¬actualBad N p Q r →
      let S := ownPoints y M V p Q r
      exp ((1/200:ℝ)*ShortScoreDenominator.W N)≤(S.card:ℝ) ∧
      ((closePairs N S).card:ℝ)≤(52*(262145:ℝ)^2)*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ) := by
  filter_upwards [printedWindowOriginalLaw rh,actualWindowCap,prices,meshRanges] with N population top cash meshInfo
  intro p hp M V y
  obtain ⟨pop,lower,bad,_whole,_exc,_grid⟩ := population p hp
  let m := actualReference N p
  have pp := hp.1
  have p2 := pp.two_le
  have tag : p∈sourcePrimes (p-1) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pp⟩
  have ptop : p≤roughCutoff N := (top p hp).trans (Nat.pow_le_pow_right (by decide : 0<2)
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


def sourceCount (N n Q r p : ℕ) (f : FieldIncidences.Form (n+2)) :=
  count N n Q r f (actualPoints N p Q r)

def tailChance (N n Q r p : ℕ) (f : FieldIncidences.Form (n+2)) :=
  twoSidedProbability (ShortScorePhysicalWidth.sigma N) N.size (n+2) (sourceCount N n Q r p f)

def shortChance (N n Q r p : ℕ) (f : FieldIncidences.Form (n+2)) :=
  DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2) (fun xs =>
    if DyadicSearchLaw.completed (sourceCount N n Q r p f) xs<exp (workScale N/400) then 1 else 0)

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
      ∀p,printedWindow N p → ¬actualBad N p Q r →
        let μ := actualMean N n (sourceCount N n Q r p f)
        2*exp (workScale N/400)≤μ ∧
        tailChance N n Q r p f≤exp (-(64*ShortDescent.rate N)) ∧
        shortChance N n Q r p f≤exp (-(64*ShortDescent.rate N)) := by
  filter_upwards [ownFieldCount rh grh 1 (1/200) (52*(262145:ℝ)^2) (by norm_num) (by norm_num) (by norm_num),
    shape rh,FifthSourcePairCase.ownDensityFloor rh,yieldMargin,prices,
    FifthOwnSeparated.coefficientPrices] with N law pop floor margin cash coef
  intro n deg rough Q hQ r hr b monic ir bd
  obtain ⟨c,e,anch,digits,bits,ev,base,est⟩ := law n Q r deg rough hQ hr b monic ir bd
  refine ⟨c,e,anch,digits,bits,ev,base,?_⟩
  intro p pp good
  let y := rationalCutoff N
  let S := ownPoints y (fieldHeight N) (parentV N) p Q r
  let f := fixed n Q r c e
  have eq : actualPoints N p Q r=S := samePoints pp.1.pos
  obtain ⟨_,tag,pt,yt,gr⟩ := pop p pp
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
  let μ := actualMean N n (sourceCount N n Q r p f)
  have muEq : μ=actualMean N n (count N n Q r f S) := by
    dsimp only [μ,sourceCount];rw [eq]
  change (7/8)*D≤_ at meanL
  have yield : 2*exp (workScale N/400)≤μ := by
    rw [muEq]
    exact le_trans (by nlinarith only [margin,ds,scale] : 2*exp (workScale N/400)≤(7/8)*D) meanL
  have tt : tailChance N n Q r p f≤exp (-(64*ShortDescent.rate N)) := by
    unfold tailChance sourceCount;rw [eq];exact tail
  refine ⟨yield,tt,le_trans ?_ tt⟩
  unfold shortChance tailChance twoSidedProbability
  apply FifthOwnFieldCount.tapeOrdered coef.2.2.1 (by have := coef.1; omega)
  intro xs
  split
  · rename_i small
    have hit : μ/2 < |DyadicSearchLaw.completed (sourceCount N n Q r p f) xs-μ| := by
      linarith only [yield,small,neg_le_abs (DyadicSearchLaw.completed (sourceCount N n Q r p f) xs-μ)]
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

def anchor (N n Q r : ℕ) (b : Polynomial (ZMod 2)) (f : FieldIncidences.Form (n+2)) : Prop :=
  ∃c e : ℕ→ℤ, f=fixed n Q r c e ∧ FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
    (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧ (∀j,0≤e j ∧ e j≤1) ∧
    FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b

/-- The prime is prescribed before drawing Q,r. One common coefficient
vector supplies every value counted in the rational box. Empty or exhausted
branches enter with their actual counts. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),anchor N n Q r b (f Q r)) ∧
      ∀p,printedWindow N p →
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
    anchor N n Q r b f ∧ ∀p,printedWindow N p → ¬actualBad N p Q r →
      tailChance N n Q r p f≤T ∧ shortChance N n Q r p f≤T
  have chooseBase (Q r : ℕ) : ∃f : FieldIncidences.Form (n+2), Q∈fieldPrimes M → r∈offsets M → A Q r f := by
    by_cases q : Q∈fieldPrimes M
    · by_cases off : r∈offsets M
      · obtain ⟨c,e,home,digits,bits,ev,base,valid⟩ := acc n deg rough Q q r off b mon ir bd
        exact ⟨fixed n Q r c e,fun _ _ => ⟨⟨c,e,rfl,home,digits,bits,ev,base⟩,fun p hp good => (valid p hp good).2⟩⟩
      · exact ⟨0,fun _ h => False.elim (off h)⟩
    · exact ⟨0,fun h _ => False.elim (q h)⟩
  choose f select using chooseBase
  refine ⟨f,fun Q hQ r hr => (select Q r hQ hr).1,?_⟩
  intro p hp
  have bad := (pop p hp).1
  have charge : actualBadChance N p+T≤(D N)^(-3*B N) :=
    (add_le_add_left (bad.trans cash.2.2.2.2) T).trans
      (by rw [←two_mul];exact cash.2.2.2.1)
  have spos := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have T0 : 0≤T := (exp_pos _).le
  constructor
  · exact (averageFailure M env (actualBad N p) _ T T0 (fun Q hQ r hr =>
      ⟨indicatorBound spos jp _,fun good => ((select Q r hQ hr).2 p hp good).1⟩)).trans charge
  · exact (averageFailure M env (actualBad N p) _ T T0 (fun Q hQ r hr =>
      ⟨indicatorBound spos jp _,fun good => ((select Q r hQ hr).2 p hp good).2⟩)).trans charge

end FifthOwnSource
#print axioms FifthOwnSource.original
#print axioms FifthOwnSource.accepted
#print axioms FifthOwnSource.prices
#print axioms FifthOwnSource.shape
