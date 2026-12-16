module

public import FifthOwnSource

@[expose] public section

/-! Astra 6.2. The true mean and second moment over the original rational
environment and the one bounded field tape for the printed fifth window. -/
noncomputable section
namespace FifthOwnGlobalMoment
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase FifthOwnRationalPopulation
open FifthOwnFieldCount FifthSourcePairCase FifthOwnSeparated
open scoped BigOperators Classical Topology
set_option maxRecDepth 6000

def commonDensity (N : ℕ) : ℝ := exp (-(log 2/2))*FifthSourcePositiveRows.boxDensity N 1
private abbrev gridConstant : ℝ := 52*(262145:ℝ)^2

private theorem polynomialPriceAt (m : ℕ) (hm : 386 ≤ 2*m) : ∀ᶠ N : ℕ in atTop,
    let L := proxyCap N 1
    let K := jointCap N m
    let R := ShortDescent.rate N
    K+L^2≤exp R ∧ L+1≤exp R := by
  let A : ℝ := (3:ℝ)^m+8
  have A1 : 1≤A := by dsimp only [A]; linarith only [pow_nonneg (by norm_num : (0:ℝ)≤3) m]
  have Ap : 0<A := zero_lt_one.trans_le A1
  have budget := Dtop.eventually (TiltedLimits.logBudget (((2*m:ℕ):ℝ)+log A) (by norm_num : (0:ℝ)<13/100))
  filter_upwards [budget,geometry,Dtop.eventually_ge_atTop (exp 1),eventually_gt_atTop (0:ℕ)] with N bud geo large np
  intro L K R
  have d0 := zero_lt_one.trans_le geo.1
  have ni := logSize np
  have ident : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have cap : (N.size:ℝ)≤3*(D N)^2 := by
    nlinarith only [ni,ident,mul_le_mul_of_nonneg_left geo.2.2.2.2 d0.le,one_le_pow₀ (n := 2) geo.1]
  have kt : (N.size:ℝ)^m≤(3:ℝ)^m*(D N)^(2*m) := by
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) cap m
    rw [mul_pow,←pow_mul] at e
    exact e
  have eq : L=2*(D N)^193 := by
    dsimp only [L,proxyCap]
    rw [show (64:ℝ)*(1+2)+1=(193:ℕ) by norm_num,rpow_natCast]
  have lt : L^2≤4*(D N)^(2*m) := by
    rw [eq,mul_pow,←pow_mul]
    have p := pow_le_pow_right₀ geo.1 (by omega : 193*2≤2*m)
    simpa only [show (2:ℝ)^2=4 by norm_num] using mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ)≤2^2)
  have lsmall : L+1≤3*(D N)^(2*m) := by
    rw [eq]
    have lp := pow_le_pow_right₀ geo.1 (by omega : 193≤2*m)
    linarith only [lp,one_le_pow₀ (n := 2*m) geo.1]
  have pp : A*(D N)^(2*m)≤exp R := by
    rw [←rpow_natCast,←exp_log Ap,rpow_def_of_pos d0,←exp_add]
    apply exp_le_exp.mpr
    have logD := (log_exp (1:ℝ)).symm.trans_le (log_le_log (exp_pos _) large)
    change (((2*m:ℕ):ℝ)+log A)*log (D N)≤R at bud
    change log A+log (D N)*((2*m:ℕ):ℝ)≤R
    nlinarith only [bud,mul_le_mul_of_nonneg_left logD (log_nonneg A1)]
  have kk : K+L^2≤A*(D N)^(2*m) := by
    dsimp only [K,jointCap,A]
    nlinarith only [kt,lt,one_le_pow₀ (n := 2*m) geo.1]
  have ll : 3*(D N)^(2*m)≤A*(D N)^(2*m) := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg d0.le _)
    dsimp only [A]
    linarith only [pow_nonneg (by norm_num : (0:ℝ)≤3) m]
  exact ⟨kk.trans pp,(lsmall.trans ll).trans pp⟩

private theorem polynomialPrice : ∀ᶠ N : ℕ in atTop,
    let L := proxyCap N 1
    let K := jointCap N 30760
    let R := ShortDescent.rate N
    K+L^2≤exp R ∧ L+1≤exp R :=
  polynomialPriceAt 30760 (by decide)

private theorem budgets : ∀ᶠ N : ℕ in atTop,
    let R := ShortDescent.rate N
    let L := proxyCap N 1
    let K := jointCap N 30760
    0≤L ∧ 0≤K ∧ K+L^2≤exp R ∧ (L+1)≤exp R ∧
    (4*gridConstant)*exp R/(ShortDescent.angleBins N:ℝ)≤exp (-(65*R)) ∧
    3*exp (-(65*R))≤1/512 ∧ exp (-(69*R))≤1/32 ∧
    4*exp (-(68*R))≤1/2 ∧ exp (-(workScale N/200))≤1/4 ∧
    (4*exp (4096*H N)+4*K)*exp (-(workScale N/200))≤1 := by
  have rt := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  have angle := Dtop.eventually (TiltedLimits.powers 67 (13/100) (1/6) (by norm_num))
  filter_upwards [polynomialPrice,geometry,rt.eventually_ge_atTop (4*gridConstant+2000),angle,
    scaleTop.eventually_ge_atTop 821200,workTop.eventually_ge_atTop 1000] with N poly geo rBig av sBig wBig
  intro R L K
  change 4*gridConstant+2000≤R at rBig
  obtain ⟨polyK,polyL⟩ := poly
  have Rbig : 2000≤R := le_trans (by norm_num [gridConstant]) rBig
  have K0 : 0≤K := add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one
  have L0 : 0≤L := mul_nonneg (by norm_num) (rpow_nonneg (zero_lt_one.trans_le geo.1).le _)
  have Ktop : K≤exp R := (le_add_of_nonneg_right (sq_nonneg L)).trans polyK
  have Den : exp (67*R)≤(ShortDescent.angleBins N:ℝ) := by
    apply le_trans _ (Nat.le_ceil (ShortDescent.angleScale N))
    unfold ShortDescent.angleScale
    exact exp_le_exp.mpr (av.trans (le_mul_of_one_le_right (rpow_nonneg (zero_le_one.trans geo.1) _)
      (one_le_pow₀ (n := _) geo.2.1)))
  have anglePay : (4*gridConstant)*exp R/(ShortDescent.angleBins N:ℝ)≤exp (-(65*R)) := by
    have c : (4*gridConstant)≤exp R := by linarith only [add_one_le_exp R,rBig]
    have dp := (exp_pos _).trans_le Den
    calc
      _ ≤ exp R*exp R/(ShortDescent.angleBins N:ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c (exp_pos _).le) dp.le
      _ ≤ exp R*exp R/exp (67*R) := div_le_div_of_nonneg_left (by positivity) (exp_pos _) Den
      _ = _ := by rw [←exp_add,←exp_sub]; congr 1;ring
  have tiny := fun t : ℝ => add_one_le_exp (t*R)
  have sq : 3*exp (-(65*R))≤1/512 := by
    rw [exp_neg,←div_eq_mul_inv]; exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [tiny 65,Rbig])
  have e : exp (-(69*R))≤1/32 := by
    rw [exp_neg,←one_div]; exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [tiny 69,Rbig])
  have exsq : 4*exp (-(68*R))≤1/2 := by
    rw [exp_neg,←div_eq_mul_inv]; exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [tiny 68,Rbig])
  have bad : exp (-(workScale N/200))≤1/4 := by
    rw [exp_neg,←one_div]; exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [wBig,add_one_le_exp (workScale N/200)])
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have Wlow : 4106*H N≤workScale N/200 := by
    have a := mul_le_mul_of_nonneg_right sBig H0
    change (821200:ℝ)*H N≤workScale N at a
    linarith only [a]
  have rH : R≤H N := (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1/3)).trans
    (le_mul_of_one_le_right (rpow_nonneg (zero_le_one.trans geo.1) _) geo.2.1)
  have cmp : exp R≤exp (4096*H N) := exp_le_exp.mpr (by linarith only [rH,H0])
  have final : (4*exp (4096*H N)+4*K)*exp (-(workScale N/200))≤1 := calc
    _ ≤ (8*exp (4096*H N))*exp (-(workScale N/200)) :=
      mul_le_mul_of_nonneg_right (by linarith only [Ktop,cmp]) (exp_pos _).le
    _ = 8*exp (4096*H N-(workScale N/200)) := by rw [mul_assoc,←exp_add,sub_eq_add_neg]
    _ ≤ 8*exp (-(10*R)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [Wlow,rH])) (by norm_num)
    _ ≤ 1 := by rw [exp_neg,←div_eq_mul_inv]; exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [tiny 10,Rbig])
  exact ⟨L0,K0,polyK,polyL,anglePay,sq,e,exsq,bad,final⟩

private theorem goodExists {N p : ℕ} (env : 0<envSize (fieldHeight N)) (rare : actualBadChance N p<1) :
    ∃Q∈fieldPrimes (fieldHeight N),∃r∈offsets (fieldHeight N),¬actualBad N p Q r := by
  by_contra h
  have m := originalMono (fieldHeight N) (fun _ _ => 1) (fun Q r => if actualBad N p Q r then 1 else 0) (by
    intro Q hQ r hr
    have hh : actualBad N p Q r := by
      by_contra nh
      exact h ⟨Q,hQ,r,hr,nh⟩
    change (1:ℝ)≤(if actualBad N p Q r then 1 else 0)
    rw [if_pos hh])
  rw [meanConst (fieldHeight N) env 1] at m
  exact (not_le_of_gt rare) m

private theorem tailPrice (N : ℕ) (R : ℝ) (rBig : 200≤R) (j64 : 64≤N.size)
    (cap : R≤(N.size:ℝ)) :
    2*exp (-((N.size:ℝ)^10))+192*exp (-(65*R))+8*exp (-(69*R))≤exp (-(64*R)) := by
  let j := (N.size:ℝ)
  have jl : 64≤j := by dsimp only [j]; exact_mod_cast j64
  have j0 : 0≤j := by linarith only [jl]
  have j2 := mul_le_mul_of_nonneg_right jl j0
  have j3 := mul_le_mul_of_nonneg_right j2 j0
  have j3' := mul_le_mul_of_nonneg_left j2 (by norm_num : (0:ℝ)≤64)
  have gain : 1+70*R≤j^10 := by
    have med : 1+70*R≤j^3 := by dsimp only [j] at *; nlinarith only [j3,j3',jl,cap]
    exact med.trans (pow_le_pow_right₀ (by linarith only [jl]) (by decide))
  have fin : 2*exp (-(j^10))≤exp (-(70*R)) := calc
    _ ≤ exp 1*exp (-(j^10)) := mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
    _ ≤ _ := by rw [←exp_add]; exact exp_le_exp.mpr (by linarith only [gain])
  have one := exp_le_exp.mpr (show -(70*R)≤ -(65*R) by linarith only [rBig])
  have two := exp_le_exp.mpr (show -(69*R)≤ -(65*R) by linarith only [rBig])
  have fee : 201*exp (-(65*R))≤exp (-(64*R)) :=
    (mul_le_mul_of_nonneg_right (by linarith only [rBig,add_one_le_exp R] : (201:ℝ)≤exp R) (exp_pos _).le).trans_eq
      (by rw [←exp_add, show R+ -(65*R)= -(64*R) by ring])
  change 2*exp (-(j^10))+192*exp (-(65*R))+8*exp (-(69*R))≤_
  linarith only [fin,one,two,fee]

private theorem yieldPrice : ∀ᶠ N : ℕ in atTop,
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

private theorem averageIndicator (M : ℕ) (env : 0<envSize M) (bad : ℕ→ℕ→Prop)
    (g : ℕ→ℕ→ℝ) {ε : ℝ} (ε0 : 0≤ε)
    (h : ∀Q∈fieldPrimes M,∀r∈offsets M,g Q r≤1 ∧ (¬bad Q r → g Q r≤ε)) :
    originalMean M g≤originalMean M (fun Q r => if bad Q r then 1 else 0)+ε := by
  let b := fun Q r => if bad Q r then (1:ℝ) else 0
  have up := originalMono M g (fun Q r => b Q r+ε) (by
    intro Q hQ r hr
    obtain ⟨unit,good⟩ := h Q hQ r hr
    by_cases e : bad Q r
    · simpa only [b,if_pos e] using unit.trans (le_add_of_nonneg_right ε0)
    · simpa only [b,if_neg e,zero_add] using good e)
  rw [meanAdd M b (fun _ _ => ε),meanConst M env ε] at up
  exact up

private theorem indicatorUnit {σ j d : ℕ} (sp : 0<σ) (jp : 0<j) (P : List (Option ℤ)→Prop) :
    DyadicCoefficientDraw.tape σ j d (fun xs => if P xs then 1 else 0)≤1 :=
  (tapeOrdered sp jp (fun xs => if P xs then 1 else 0) (fun _ => 1)
    (fun xs => by split <;> norm_num)).trans_eq (tapeOne σ j d)

set_option maxHeartbeats 2200000 in
/-- One field family chosen before the source prime, with the mean and
second moment, the two tails and the short count on the original laws. -/
theorem originalLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        let m := actualReference N p
        let d := commonDensity N
        let μ := originalMean (fieldHeight N) (fun Q r => actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r)))
        let T := originalMean (fieldHeight N) (fun Q r => actualMean N n
          (fun a => (FifthOwnSource.sourceCount N n Q r p (f Q r) a)^2))
        (0<d ∧ (m*d)/4≤μ ∧ T/(m*d)^2≤151 ∧ T/μ^2≤2416) ∧
        originalMean (fieldHeight N) (fun Q r => FifthOwnSource.tailChance N n Q r p (f Q r))≤(D N)^(-3*B N) ∧
        originalMean (fieldHeight N) (fun Q r => FifthOwnSource.shortChance N n Q r p (f Q r))≤(D N)^(-3*B N) := by
  filter_upwards [roughFar rh grh 1 (by norm_num),ownScalar rh 1 (by norm_num),
    FifthSourcePositiveRows.ownDensityNear rh,FifthSourcePositiveRows.ownDyadicPair rh grh,
    FifthOwnSource.shape rh,printedWindowOriginalLaw rh,coefficientPrices,
    diagonalPrice rh (1/200) (by norm_num),ownDensityFloor rh,budgets,
    fieldAndWidthTop.1.eventually_ge_atTop 32,primeMargins,FifthOwnSource.prices,yieldPrice,
    Dtop.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).eventually_ge_atTop 200)]
    with N far scalar near pairs shape population sizes diagonal floors price M32 margins cash yield rBig
  intro n deg rough b mon ir bd
  have mEq : fieldHeight N=ShortScorePhysicalWidth.fieldM N := rfl
  rw [←mEq] at far scalar near pairs diagonal floors
  let M := fieldHeight N
  let V := parentV N
  let y := rationalCutoff N
  let R := ShortDescent.rate N
  let K := jointCap N 30760
  let L := proxyCap N 1
  obtain ⟨large,d8,sp,_,R1,Rcap⟩ := sizes
  have jp : 0<N.size := by omega
  have small : n+2≤N.size := by omega
  obtain ⟨L0,K0,polyK,polyL,ang,smallM,smallB,exsq,badTiny,badPrice⟩ := price
  have env : 0<envSize M := by
    have m2 : (1:ℝ)<M := by exact_mod_cast (show 1<M by change 1<fieldHeight N; omega)
    exact (div_pos (sq_pos_of_pos (zero_lt_one.trans m2)) (mul_pos (by norm_num) (log_pos m2))).trans_le
      (envLower rh M32 margins.2.1)
  let A (Q r : ℕ) (f : FieldIncidences.Form (n+2)) := ∃ c e : ℕ→ℤ,
    f=fixed n Q r c e ∧ FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
      (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧ (∀j,0≤e j ∧ e j≤1) ∧
      FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b ∧
      ∀ p,printedWindow N p →
        let S := ownPoints y M V p Q r
        |pairContribution N n Q r 1 f (farPairs N S)|≤(referenceMass N n Q r S)^2*exp (-(76*R))
  have chooseBase (Q r : ℕ) : ∃ f : FieldIncidences.Form (n+2),Q∈fieldPrimes M → r∈offsets M → A Q r f := by
    by_cases hQ : Q∈fieldPrimes M
    · by_cases hr : r∈offsets M
      · with_reducible
          obtain ⟨c,e,home,digits,bits,anchor,red,est⟩ := far n Q r deg rough hQ hr b mon ir bd
        refine ⟨fixed n Q r c e,fun _ _ => ⟨c,e,rfl,home,digits,bits,anchor,red,?_⟩⟩
        intro p hp S
        with_reducible
          obtain ⟨_,tag,pr,yt,_⟩ := shape p hp
          simpa only [M,V,y,R] using est (p-1) p y tag pr yt
      · exact ⟨0,fun _ q => False.elim (hr q)⟩
    · exact ⟨0,fun q _ => False.elim (hQ q)⟩
  choose f fam using chooseBase
  refine ⟨f,?_,?_⟩
  · intro Q hQ r hr
    obtain ⟨c,e,eq,h,d,z,u,v,_⟩ := fam Q r hQ hr
    exact ⟨c,e,eq,h,d,z,u,v⟩
  intro p hp m d μ T
  obtain ⟨P,_,bad,_,exc,_⟩ := population p hp
  obtain ⟨_,tag,pY,yY,_⟩ := shape p hp
  let S := fun Q r => ownPoints y M V p Q r
  have pointsEq (Q r : ℕ) : actualPoints N p Q r=S Q r := FifthOwnSource.samePoints hp.1.pos
  have rare : actualBadChance N p≤1/4 := (by simpa only [neg_div] using bad : actualBadChance N p≤exp (-(workScale N/200))).trans badTiny
  obtain ⟨Q₀,hQ₀,r₀,hr₀,good₀⟩ := goodExists env (rare.trans_lt (by norm_num))
  have size₀ : (0:ℝ)<(S Q₀ r₀).card := by
    have lower := (P.good Q₀ hQ₀ r₀ hr₀ good₀).1
    rw [pointsEq] at lower
    exact (half_pos P.positive).trans_le lower
  obtain ⟨v₀,hv₀⟩ := card_pos.mp (Nat.cast_pos.mp size₀)
  have compare (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (v : ℕ×ℕ) (hv : v∈S Q r) :
      0<d ∧ d≤density N n Q r v ∧ density N n Q r v≤2*d := by
    with_reducible
      simpa only [d,commonDensity,density] using near n (p-1) p Q r y deg hQ hr tag v hv
  have dp : 0<d := by with_reducible exact (compare Q₀ hQ₀ r₀ hr₀ v₀ hv₀).1
  have lowD : exp (-(2048*H N))/2≤d := by
    with_reducible
      have lo := floors n (p-1) p Q₀ r₀ y deg hQ₀ hr₀ tag v₀ hv₀
      have hi := (compare Q₀ hQ₀ r₀ hr₀ v₀ hv₀).2.2
    change exp (-(2048*H N))≤density N n Q₀ r₀ v₀ at lo
    linarith only [lo,hi]
  with_reducible
    have dlow (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (v : ℕ×ℕ) (hv : v∈S Q r) := (compare Q hQ r hr v hv).2.1
    have dhigh (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (v : ℕ×ℕ) (hv : v∈S Q r) := (compare Q hQ r hr v hv).2.2
  have joint (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (v : ℕ×ℕ) (hv : v∈S Q r) (w : ℕ×ℕ) (hw : w∈S Q r) (ne : v≠w) :
      actualMean N n (fun a=>pointCount N n Q r (f Q r) v a*pointCount N n Q r (f Q r) w a)≤K*(density N n Q r v*density N n Q r w) := by
    obtain ⟨c,e,collapse,home,digits,bits,anchor,red,_⟩ := fam Q r hQ hr
    have ev : FieldIncidences.evaluation (fixed n Q r c e) (r,Q)=(N:ℤ) := collapse ▸ anchor
    have mod : baseForm 2 (fixed n Q r c e)=b := collapse ▸ red
    with_reducible
      have qShort := (samplingPrimeAbove N Q large d8 (mEq ▸ hQ)).2
      have unit (u : ℕ×ℕ) (hu : u∈S Q r) :=
        @ownBaseUnit n y M V (p-1) p Q r N (roughCutoff N) (fixed n Q r c e) tag hQ hr pY yY qShort rough ev
          (mod.symm ▸ ir) (mod.symm ▸ mon) (mod.symm ▸ bd) u hu
      have H := pairs n (p-1) p Q r y c e deg hQ hr tag (by rwa [←deg]) (by rwa [←deg]) bits v w hv hw
        (unit v hv) (unit w hw) ne
      simpa only [collapse,actualMean,finiteMean,pointCount,fieldValue,FifthRetainedPair.ordinary,K,jointCap,density,mul_assoc] using H
  let Good := fun Q r => ¬actualBad N p Q r
  have goodCard : ∀ Q∈fieldPrimes M,∀r∈offsets M,Good Q r → m/2≤((S Q r).card:ℝ) ∧ ((S Q r).card:ℝ)≤(5/2)*m := by
    intro Q hQ r hr ok
    obtain ⟨lo,hi,_⟩ := P.good Q hQ r hr ok
    rw [pointsEq] at lo hi
    exact ⟨lo,hi⟩
  have perGood (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (ok : Good Q r) :
      let D := referenceMass N n Q r (S Q r)
      (7/8)*D≤actualMean N n (count N n Q r (f Q r) (S Q r)) ∧
      (actualMean N n (fun a => (count N n Q r (f Q r) (S Q r) a)^2)≤6*D^2) ∧
      FifthOwnSource.tailChance N n Q r p (f Q r)≤exp (-(64*R)) ∧
      FifthOwnSource.shortChance N n Q r p (f Q r)≤exp (-(64*R)) := by
    intro D
    obtain ⟨c,e,collapse,home,digits,bits,_,_,far⟩ := fam Q r hQ hr
    let E := pointBad N n Q r (f Q r)
    let W := actualMean N n (fun a => (residual N n Q r 1 (f Q r) (S Q r) a)^2)
    with_reducible
      obtain ⟨card,close⟩ := (shape p hp).2.2.2.2 Q hQ r hr ok
      obtain ⟨Dpos,diag⟩ := diagonal n Q r (p-1) p y deg hQ hr tag card
      have ffar := far p hp
      have ctrl (v : ℕ×ℕ) (hv : v∈S Q r) := scalar n Q r (p-1) p y c e deg hQ hr tag home digits bits v hv
    have cap (v : ℕ×ℕ) (hv : v∈S Q r) : ∀a,0≤pointProxy N n Q r 1 (f Q r) v a ∧
        pointProxy N n Q r 1 (f Q r) v a≤L*density N n Q r v := by
      rw [collapse]
      with_reducible exact (ctrl v hv).2.1
    have typical (v : ℕ×ℕ) (hv : v∈S Q r) : ∀a,¬E v a →
        |pointProxy N n Q r 1 (f Q r) v a-density N n Q r v|≤density N n Q r v/64 := by
      dsimp only [E]; rw [collapse]
      with_reducible exact (ctrl v hv).2.2.1
    have flag (v : ℕ×ℕ) (hv : v∈S Q r) : probabilityWithExhaustion (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (E v)≤exp (-(70*R)) := by
      dsimp only [E]; rw [collapse]
      with_reducible exact (ctrl v hv).2.2.2
    have Jp : 0<(ShortDescent.angleBins N:ℝ) := (exp_pos _).trans_le (Nat.le_ceil (ShortDescent.angleScale N))
    with_reducible
      have comp (v : ℕ×ℕ) (hv : v∈S Q r) : d≤density N n Q r v ∧ density N n Q r v≤2*d := (compare Q hQ r hr v hv).2
      have closePay := @weightedClose N n Q r (S Q r) d gridConstant dp.le (by norm_num : (0:ℝ)≤gridConstant) Jp comp close
    have closeB : (K+L^2)*(∑vw∈closePairs N (S Q r),density N n Q r vw.1*density N n Q r vw.2)≤
        D^2*exp (-(65*R)) := calc
      _ ≤ (K+L^2)*(4*gridConstant/(ShortDescent.angleBins N:ℝ)*D^2) := mul_le_mul_of_nonneg_left closePay (add_nonneg K0 (sq_nonneg L))
      _ = ((K+L^2)*(4*gridConstant)/(ShortDescent.angleBins N:ℝ))*D^2 := by ring
      _ ≤ _ := by
        rw [mul_comm (D^2)]
        exact mul_le_mul_of_nonneg_right (((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right polyK
          (by norm_num : (0:ℝ)≤4*gridConstant)) Jp.le).trans_eq (by ring)).trans ang) (sq_nonneg _)
    have joint' (vw : (ℕ×ℕ) × (ℕ×ℕ)) (h : vw∈closePairs N (S Q r)) :
        actualMean N n (fun a => pointCount N n Q r (f Q r) vw.1 a * pointCount N n Q r (f Q r) vw.2 a) ≤
          K*(density N n Q r vw.1*density N n Q r vw.2) := by
      unfold closePairs at h
      with_reducible
        obtain ⟨pair,ne,_⟩ := mem_filter.mp h
        obtain ⟨hv,hw⟩ := mem_product.mp pair
        exact joint Q hQ r hr vw.1 hv vw.2 hw ne
    with_reducible
      have var := squareUpper N n Q r 1 (f Q r) (S Q r) sp jp L K (exp (-(76*R))) L0 cap joint' ffar
    have r0 : 0≤R := zero_le_one.trans R1
    have fp : D^2*exp (-(76*R))≤D^2*exp (-(65*R)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [r0])) (sq_nonneg _)
    have Wle : W≤D^2*(3*exp (-(65*R))) := by
      change W≤_ at var
      change _≤D^2*exp (-(65*R)) at diag
      linarith only [var,diag,closeB,fp]
    have Wsmall : W≤D^2/512 := Wle.trans (by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left smallM (sq_nonneg D))
    with_reducible
      have ex := exceptionMassBound N n Q r (S Q r) E (exp (-(70*R))) sp jp flag
    let F := (L+1)*actualMean N n (exceptionalMass N n Q r (S Q r) E)
    have exPrice : F≤D*exp (-(69*R)) := calc
      _ ≤ (L+1)*(D*exp (-(70*R))) := mul_le_mul_of_nonneg_left ex (by linarith only [L0])
      _ = D*((L+1)*exp (-(70*R))) := by ring
      _ ≤ D*(exp R*exp (-(70*R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right polyL (exp_pos _).le) Dpos.le
      _ = D*exp (-(69*R)) := by rw [←exp_add,show R+ -(70*R)= -(69*R) by ring]
    have ex1 : F≤D/32 := exPrice.trans (by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left smallB Dpos.le)
    with_reducible
      obtain ⟨low,_,tail⟩ := bothTails N n Q r 1 (f Q r) (S Q r) E L L0 large sp small cap typical Dpos Wsmall ex1
    have ex2 : (4*(L+1)^2*D)*actualMean N n (exceptionalMass N n Q r (S Q r) E)≤D^2/2 := by
      have m := pow_le_pow_left₀ (by linarith only [L0] : 0≤L+1) polyL 2
      have gain := mul_le_mul_of_nonneg_right m (exp_pos (-(70*R))).le
      have ident : (exp (ShortDescent.rate N))^2*exp (-(70*R))=exp (-(68*R)) := by
        change (exp R)^2*exp (-(70*R))=_
        rw [sq,←exp_add,←exp_add,show R+R+ -(70*R)= -(68*R) by ring]
      rw [ident] at gain
      have multiplier : 0≤4*(L+1)^2*D :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (L+1))) Dpos.le
      calc
        _ ≤ (4*(L+1)^2*D)*(D*exp (-(70*R))) := mul_le_mul_of_nonneg_left ex multiplier
        _ = D^2*(4*((L+1)^2*exp (-(70*R)))) := by ring
        _ ≤ D^2*(4*exp (-(68*R))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gain (by norm_num)) (sq_nonneg _)
        _ ≤ _ := by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left exsq (sq_nonneg D)
    with_reducible
      have upper := goodSecondMoment N n Q r 1 (f Q r) (S Q r) E L sp jp cap typical ex2
        (Wsmall.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)))
    have tailM : 64*W/D^2≤192*exp (-(65*R)) := (div_le_iff₀ (sq_pos_of_pos Dpos)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left Wle (by norm_num : (0:ℝ)≤64)])
    have tailB : 8*F/D≤8*exp (-(69*R)) := (div_le_iff₀ Dpos).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left exPrice (by norm_num : (0:ℝ)≤8)])
    have tailFinal : FifthOwnSource.tailChance N n Q r p (f Q r)≤exp (-(64*R)) := by
      unfold FifthOwnSource.tailChance FifthOwnSource.sourceCount
      rw [pointsEq]
      exact tail.trans ((add_le_add (add_le_add_right tailM _) tailB).trans (tailPrice N R rBig large Rcap))
    have fullScale (v : ℕ×ℕ) (hv : v∈S Q r) : exp (-(2048*H N))≤density N n Q r v := by
      with_reducible
        have h := floors n (p-1) p Q r y deg hQ hr tag v hv
      exact h
    have fullLower := sum_le_sum (s:=S Q r) fullScale
    simp only [sum_const,nsmul_eq_mul] at fullLower
    change ((S Q r).card:ℝ)*exp (-(2048*H N))≤D at fullLower
    change exp ((1/200:ℝ)*ShortScoreDenominator.W N)≤((S Q r).card:ℝ) at card
    rw [←cash.1,show (1/200:ℝ)*workScale N=workScale N/200 by ring] at card
    have above := mul_le_mul_of_nonneg_right card (exp_pos (-(2048*H N))).le
    have enough : 2*exp (workScale N/400)≤actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r)) := by
      unfold FifthOwnSource.sourceCount
      rw [pointsEq]
      exact (by nlinarith only [yield,fullLower,above] : 2*exp (workScale N/400)≤(7/8)*D).trans low
    have shortFinal : FifthOwnSource.shortChance N n Q r p (f Q r)≤exp (-(64*R)) := by
      refine le_trans ?_ tailFinal
      unfold FifthOwnSource.shortChance FifthOwnSource.tailChance twoSidedProbability
      apply tapeOrdered sp jp
      intro xs
      split
      · rename_i tooSmall
        have h := neg_le_abs
          (DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p (f Q r)) xs-
            actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r)))
        rw [if_pos (by linarith only [enough,tooSmall,h])]
      · split <;> norm_num
    exact ⟨low,upper,tailFinal,shortFinal⟩
  have badEq (Q r : ℕ) : (if Good Q r then 0 else ((S Q r).card:ℝ)^2)=
      (if actualBad N p Q r then ((actualPoints N p Q r).card:ℝ)^2 else 0) := by
    rw [←pointsEq]
    by_cases h : actualBad N p Q r <;> simp only [Good,h,not_true_eq_false,not_false_eq_true,if_true,if_false]
  have bad' : originalMean M (fun Q r=>if Good Q r then 0 else ((S Q r).card:ℝ)^2)≤exp (-(workScale N/200))*m^2 := by
    simp_rw [badEq]
    simpa only [neg_div,mul_comm] using exc
  have chanceEq : originalMean M (fun Q r=>if Good Q r then 0 else 1)=actualBadChance N p := by
    unfold actualBadChance badChance
    apply congrArg (originalMean M)
    funext Q r
    change (if Good Q r then (0:ℝ) else 1)=(if actualBad N p Q r then 1 else 0)
    by_cases h : actualBad N p Q r <;> simp only [Good,h,not_true_eq_false,not_false_eq_true,if_true,if_false]
  with_reducible
    have low := globalMeanLower N n M V p y m d f Good env P.positive dp sp jp dlow
      (fun Q hQ r hr ok => (goodCard Q hQ r hr ok).1) (fun Q hQ r hr ok => (perGood Q hQ r hr ok).1)
  have lower : (m*d)/4≤μ := by
    have chanceSmall : (originalMean M (fun Q r=>if Good Q r then 0 else (1:ℝ)))≤1/4 :=
      chanceEq ▸ rare
    with_reducible
      have μLower := low.2 (by
        convert chanceSmall using 2
        funext Q r
        by_cases h : Good Q r <;> simp only [if_pos h,if_neg h])
    with_reducible simpa only [μ,FifthOwnSource.sourceCount,pointsEq,S] using μLower
  with_reducible
    have moment := globalSecondMoment N n M V p y m d K (exp (-(workScale N/200))) f Good env P.positive dp K0 sp jp dhigh joint
      (fun Q hQ r hr ok => (goodCard Q hQ r hr ok).2) (fun Q hQ r hr ok => (perGood Q hQ r hr ok).2.1) (by
        convert bad' using 2
        funext Q r
        by_cases h : Good Q r <;> simp only [if_pos h,if_neg h,S])
  have dDebt : 1/d^2≤4*exp (4096*H N) := by
    apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr
    have p := pow_le_pow_left₀ (by positivity : 0≤exp (-(2048*H N))/2) lowD 2
    have t := mul_le_mul_of_nonneg_left p (by positivity : 0≤4*exp (4096*H N))
    have id' : (4*exp (4096*H N))*(exp (-(2048*H N))/2)^2=1 := by
      calc
        _ = exp (4096*H N)*(exp (-(2048*H N)))^2 := by ring
        _ = _ := by
          rw [sq,←exp_add,←exp_add,show 4096*H N+(-(2048*H N)+ -(2048*H N))=0 by ring,exp_zero]
    rwa [id'] at t
  have fee : ((1+4*K*d^2)/d^2)*exp (-(workScale N/200))≤1 := by
    rw [add_div,show 4*K*d^2/d^2=4*K by field_simp [dp.ne']]
    exact (mul_le_mul_of_nonneg_right (add_le_add_left dDebt _) (exp_pos _).le).trans badPrice
  have upper : T/(m*d)^2≤151 := by
    have bound : T/(m*d)^2≤150+(1+4*K*d^2)/d^2*exp (-(workScale N/200)) := by
      with_reducible simpa only [T,FifthOwnSource.sourceCount,pointsEq,S] using moment
    linarith only [bound,fee]
  have normalized : T/μ^2≤2416 := (actualMeanNormalization P.positive dp (by norm_num) lower upper).trans_eq (by norm_num)
  have badMass : actualBadChance N p≤exp (-(workScale N/200)) := by simpa only [neg_div] using bad
  have charge : actualBadChance N p+exp (-(64*R))≤(D N)^(-3*B N) :=
    (add_le_add_left (badMass.trans cash.2.2.2.2) _).trans
      (by rw [←two_mul];exact cash.2.2.2.1)
  refine ⟨⟨dp,lower,upper,normalized⟩,?_,?_⟩
  · refine (averageIndicator M env (actualBad N p) _ (exp_pos _).le ?_).trans charge
    intro Q hQ r hr
    exact ⟨indicatorUnit sp jp _,fun good => (perGood Q hQ r hr good).2.2.1⟩
  · refine (averageIndicator M env (actualBad N p) _ (exp_pos _).le ?_).trans charge
    intro Q hQ r hr
    exact ⟨indicatorUnit sp jp _,fun good => (perGood Q hQ r hr good).2.2.2⟩

/-- The original moment interface as a consequence of the joint law. -/
theorem originalMoment (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        let m := actualReference N p
        let d := commonDensity N
        let μ := originalMean (fieldHeight N) (fun Q r => actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r)))
        let T := originalMean (fieldHeight N) (fun Q r => actualMean N n
          (fun a => (FifthOwnSource.sourceCount N n Q r p (f Q r) a)^2))
        0<d ∧ (m*d)/4≤μ ∧ T/(m*d)^2≤151 ∧ T/μ^2≤2416 := by
  filter_upwards [originalLaw rh grh] with N law
  intro n deg rough b mon ir bd
  obtain ⟨f,anchor,both⟩ := law n deg rough b mon ir bd
  exact ⟨f,anchor,fun p hp => (both p hp).1⟩

end FifthOwnGlobalMoment
#print axioms FifthOwnGlobalMoment.originalMoment
#print axioms FifthOwnGlobalMoment.originalLaw
