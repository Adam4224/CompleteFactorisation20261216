module

public import FifthIncomingNormalization

@[expose] public section

/-! Astra 6.2. Numerical guards for the pooled fifth-source population. -/
noncomputable section
namespace FifthIncomingPooledBudget
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization
open scoped Classical Topology BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem noDeletion {q y M V p : ℕ} (qp : q.Prime) (yq : y<q) :
    tagNumerators q y M V p=nums y M V p := by
  ext x
  simp only [tagNumerators,nums,SmoothDenominatorMarginal.numerators,mem_filter]
  constructor
  · rintro ⟨h,sm,_⟩
    exact ⟨h,sm,by simp⟩
  · rintro ⟨h,sm,_⟩
    refine ⟨h,sm,Nat.Coprime.symm (qp.coprime_iff_not_dvd.mpr ?_)⟩
    intro dvd
    have d := Nat.mem_smoothNumbers'.mp sm q qp dvd
    omega

theorem poolSum {N q P : ℕ} (qprime : q.Prime) (yq : y N<q) (yp : y N≤P) (mp : 0<M N) :
    (q:ℝ)*pool N q P=∑p∈sourcePrimes P,actualReference N p := by
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qprime.ne_zero
  have M0 : (M N:ℝ)≠0 := Nat.cast_ne_zero.mpr mp.ne'
  unfold pool sourceReference
  rw [pooledCard yp]
  simp_rw [noDeletion qprime yq]
  rw [Nat.cast_sum]
  calc
    _ = (∑p∈sourcePrimes P,((nums (y N) (M N) (V N) p).card:ℝ))*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
      unfold FifthOwnRationalPopulation.dens
      field_simp [q0,M0] <;> ring
    _ = _ := by simp only [actualReference,reference,sum_mul,sum_div]

theorem parentDenominatorLower (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    32≤M N ∧ 32≤V N ∧ 0<envSize (M N) ∧
    (V N:ℝ)/(8*log (V N:ℝ))≤(FifthOwnRationalPopulation.dens (V N)).card := by
  filter_upwards [fieldAndWidthTop.1.eventually_ge_atTop 32,fieldAndWidthTop.2.eventually_ge_atTop 32,
    primeMargins,meshRanges] with N m32 v32 pm meshH
  have M1 : (1:ℝ)<M N := by exact_mod_cast (show 1<M N from (by decide : 1<32).trans_le m32)
  have env : 0<envSize (M N) := (div_pos (sq_pos_of_pos (zero_lt_one.trans M1))
    (mul_pos (by norm_num) (log_pos M1))).trans_le (envLower rh m32 pm.2.1)
  have price : primePrice (V N)≤(V N:ℝ)/32 := pm.2.2.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      (show (32:ℝ)≤32*(mesh N:ℝ) from le_mul_of_one_le_right (by norm_num)
        (Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshH.1))))
  exact ⟨m32,v32,env,denominatorCount rh v32 price⟩

theorem cofactors (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P p : ℕ),PrintedOctave N P → p∈sourcePrimes P →
      let X := cofactorTop N p
      let W := workScale N
      0<X ∧ (37/50:ℝ)*W≤log (X:ℝ) ∧
      (M N:ℝ)*(V N:ℝ)/(16*(p:ℝ))≤X ∧
      (X:ℝ)*exp (-3*H N)/8≤(nums (y N) (M N) (V N) p).card := by
  obtain ⟨u0,h⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [actualWindowCap,actualRanges,mainRanges,rationalLogDensity rh,
    scaleTop.eventually_ge_atTop (4096*u0),workTop.eventually_ge_atTop 4096]
    with N cap ranges main density large Wbig
  intro P p hp tag X W
  have pp := (sourcePrimeData tag).1
  have capP := cap p (printedTag hp tag)
  obtain ⟨M32,V32,e64,_,X1,_,_,_,ul,_,uy,yu,eq,shift,_⟩ := ranges p pp capP
  have M0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have V0 : 0<(V N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le V32)
  have P0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have X0 : 0<X := X1
  have X0' : 0<(X:ℝ) := Nat.cast_pos.mpr X0
  have lp := log_le_log P0 (Nat.cast_le.mpr capP)
  have leP : log (p:ℝ)≤(25/36:ℝ)*((topBits N:ℝ)*log 2) := by
    simp only [sourceUpper,Nat.cast_pow,Nat.cast_ofNat,log_pow] at lp
    have b : (36:ℝ)*((25*topBits N/36:ℕ):ℝ)≤25*(topBits N:ℝ) := by
      exact_mod_cast (show 36*((25*topBits N)/36)≤25*topBits N by omega)
    have c := mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num : (1:ℝ)≤2))
    nlinarith only [c,lp]
  have logFloor : log ((M N:ℝ)*(V N:ℝ)/(16*(p:ℝ)))≤log (X:ℝ) := by
    change log ((M N:ℝ)*(V N:ℝ)/(8*p))-log 2≤log (X:ℝ) at shift
    have id : log ((M N:ℝ)*(V N:ℝ)/(16*(p:ℝ)))=log ((M N:ℝ)*(V N:ℝ)/(8*p))-log 2 := by
      rw [←log_div (div_ne_zero (mul_ne_zero M0.ne' V0.ne') (mul_ne_zero (by norm_num) P0.ne'))
        (by norm_num : (2:ℝ)≠0)]
      congr 1
      field_simp [P0.ne']
      ring
    rwa [id]
  have lower : (37/50:ℝ)*W≤log (X:ℝ) := by
    have logx := logFloor
    rw [log_div (mul_ne_zero M0.ne' V0.ne') (mul_ne_zero (by norm_num) P0.ne'),log_mul M0.ne' V0.ne',
      log_mul (by norm_num : (16:ℝ)≠0) P0.ne'] at logx
    linarith only [logx,leP,main.2.1,main.2.2.1,main.2.2.2.2.1,Wbig,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have big : u0≤cofactorIndex N p := by linarith only [large,ul]
  have num := (h _ big (rationalBits N) (M N) (V N) p e64 uy yu eq).1
  have smooth := density p pp capP
  change -3*H N≤log (SmoothRatios.Ψ (y N) (X:ℝ)/(X:ℝ)) at smooth
  have xp : 1≤(X:ℝ) := Nat.one_le_cast.mpr X1
  have rho := (le_log_iff_exp_le (div_pos (SmoothRatios.positive xp) X0')).mp smooth
  have mult := (le_div_iff₀ X0').mp rho
  change SmoothRatios.Ψ (y N) (X:ℝ) / 8 ≤ (nums (y N) (M N) (V N) p).card at num
  have lowerNum : (X:ℝ)*exp (-3*H N) ≤ SmoothRatios.Ψ (y N) (X:ℝ) := by
    rw [mul_comm (X:ℝ)]
    exact mult
  have card : (X:ℝ)*exp (-3*H N)/8≤(nums (y N) (M N) (V N) p).card :=
    (div_le_div_of_nonneg_right lowerNum (by norm_num : (0:ℝ)≤8)).trans num
  exact ⟨X0,lower,(log_le_log_iff (div_pos (mul_pos M0 V0) (mul_pos (by norm_num) P0)) X0').mp logFloor,card⟩

theorem rootLogBounds : ∀ᶠ N : ℕ in atTop, ∀q : FifthChildRationalPopulation.Octave N,
    workScale N/128≤log (q.val:ℝ) ∧ log (q.val:ℝ)≤workScale N/3 := by
  filter_upwards [FifthChildRationalPopulation.childExponent,FifthChildRationalPopulation.arithmetic,
    workTop.eventually_ge_atTop 4096] with N child ar large
  intro q
  obtain ⟨pr,lo,_⟩ := FifthChildRationalPopulation.octData q
  have h := log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0<childY N))
    (Nat.cast_le.mpr (show childY N≤2*q.val by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num : (2:ℝ)≠0) (Nat.cast_ne_zero.mpr pr.ne_zero)] at h
  change log (childY N:ℝ)≤log 2+log (q.val:ℝ) at h
  exact ⟨by linarith only [h,child.1,large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],(ar q).rootUpper⟩

private theorem rootsOutgrowLogWidth : ∀ᶠ N : ℕ in atTop, ∀q : FifthChildRationalPopulation.Octave N,
    16*log (V N:ℝ)≤(q.val:ℝ) := by
  have large : ∀ᶠ x : ℝ in atTop,2048≤exp x/x^1 :=
    (tendsto_exp_div_pow_atTop 1).eventually_ge_atTop 2048
  have grows := workTop.atTop_div_const (by norm_num : (0:ℝ)<128)
  filter_upwards [grows.eventually large,rootLogBounds,mainRanges,workTop.eventually_ge_atTop 4096]
    with N grow qlog main work
  intro q
  have qp : 0<(q.val:ℝ) := Nat.cast_pos.mpr (FifthChildRationalPopulation.octData q).1.pos
  have W0 : 0<workScale N/128 := by linarith only [work]
  rw [pow_one] at grow
  have g := (le_div_iff₀ W0).mp grow
  have b := exp_le_exp.mpr (qlog q).1
  rw [exp_log qp] at b
  linarith only [g,b,main.2.2.2.1,work]

private theorem finiteTagAllowance {C : ℝ} (C0 : 0≤C) {N q Q p : ℕ}
    (m32 : 32≤M N) (v32 : 32≤V N) (qp : 0<q) (hQ : Q∈fieldPrimes (M N))
    (b : (V N:ℝ)/(8*log (V N:ℝ))≤(FifthOwnRationalPopulation.dens (V N)).card) (large : 16*log (V N:ℝ)≤(q:ℝ))
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(cofactorTop N p:ℝ)^(17/32:ℝ)≤(nums (y N) (M N) (V N) p).card) :
    OriginalSmoothRationalGrid.allowance C Q q (cofactorTop N p) (V N+1) (FifthOwnRationalPopulation.dens (V N))≤actualReference N p/(q:ℝ) := by
  let A : ℝ := (nums (y N) (M N) (V N) p).card
  let B : ℝ := (FifthOwnRationalPopulation.dens (V N)).card
  let F := C*(q:ℝ)^(1/32:ℝ)*(cofactorTop N p:ℝ)^(17/32:ℝ)
  let G := sqrt (B*(1+((V N+1:ℕ):ℝ)/q))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have v0 : 0<(V N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have v1 : (1:ℝ)≤V N := Nat.one_le_cast.mpr ((by decide : 1≤32).trans v32)
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have logv : 0<log (V N:ℝ) := log_pos (by exact_mod_cast ((by decide : 1<32).trans_le v32))
  have b0 : 0<B := (div_pos v0 (mul_pos (by norm_num) logv)).trans_le b
  have b1 : 1≤B := Nat.one_le_cast.mpr (Nat.cast_pos.mp b0)
  have f0 : 0≤F := mul_nonneg (mul_nonneg C0 (rpow_nonneg q0.le _)) (rpow_nonneg (Nat.cast_nonneg _) _)
  have width : ((V N+1:ℕ):ℝ)/q≤B := calc
    _ ≤ (2*(V N:ℝ))/q := div_le_div_of_nonneg_right
      (by rw [Nat.cast_add,Nat.cast_one]; linarith only [v1]) q0.le
    _ = (V N:ℝ)/(q/2:ℝ) := by field_simp [q0.ne'] <;> ring
    _ ≤ (V N:ℝ)/(8*log (V N:ℝ)) :=
      div_le_div_of_nonneg_left v0.le (mul_pos (by norm_num) logv) (by linarith only [large])
    _ ≤ B := b
  have maxG : G≤2*B := by
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) b0.le,?_⟩
    have w := mul_le_mul_of_nonneg_left (add_le_add_right width 1) b0.le
    have r := mul_le_mul_of_nonneg_left b1 b0.le
    nlinarith only [w,r,sq_nonneg B]
  have halfQ : (M N:ℝ)/2≤((Q-1:ℕ):ℝ) := by
    have h := (fieldPrimeData hQ).2.1
    have c : (M N:ℝ)≤2*((Q-1:ℕ):ℝ) := by exact_mod_cast (show M N≤2*(Q-1) by omega)
    linarith only [c]
  have bar : 32*F*q≤A := by
    have fac : (q:ℝ)^(1/32:ℝ)*(q:ℝ)=(q:ℝ)^(33/32:ℝ) := by
      nth_rw 2 [←rpow_one (q:ℝ)]
      rw [←rpow_add q0]
      norm_num
    dsimp only [F]
    calc
      _ = 32*C*((q:ℝ)^(1/32:ℝ)*(q:ℝ))*(cofactorTop N p:ℝ)^(17/32:ℝ) := by ring
      _ ≤ _ := by rwa [fac]
  have allow : OriginalSmoothRationalGrid.allowance C Q q (cofactorTop N p) (V N+1) (FifthOwnRationalPopulation.dens (V N))=
      2*F*G/((Q-1:ℕ):ℝ) := by
    unfold OriginalSmoothRationalGrid.allowance
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    dsimp only [F,G,B,SmoothPrefixTransfer.loss]
    norm_num
    ring
  rw [allow]
  have l := mul_le_mul_of_nonneg_left maxG (mul_nonneg (by norm_num : (0:ℝ)≤2) f0)
  have b2 : 0≤2*B := mul_nonneg (by norm_num) b0.le
  have z := div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) f0) b2) l
    (div_pos m0 (by norm_num)) halfQ
  refine z.trans ?_
  change 2*F*(2*B)/((M N:ℝ)/2)≤A*B/(M N:ℝ)/(q:ℝ)
  have t : 8*F*(q:ℝ)≤A := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ)≤32) f0) q0.le).trans bar
  calc
    _ = (8*F*q)*(B/((M N:ℝ)*q)) := by field_simp [m0.ne',q0.ne'] <;> ring
    _ ≤ A*(B/((M N:ℝ)*q)) := mul_le_mul_of_nonneg_right t (div_nonneg b0.le (mul_nonneg m0.le q0.le))
    _ = _ := by field_simp [m0.ne',q0.ne']

theorem actualAllowance (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (P : ℕ),PrintedOctave N P → ∀q : FifthChildRationalPopulation.Octave N,
      ∀Q∈fieldPrimes (M N),sourceAllowance C q.val (M N) (V N) P Q≤pool N q.val P := by
  let K := max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [cofactors rh,rootLogBounds,rootsOutgrowLogWidth,parentDenominatorLower rh,
    FifthChildRationalPopulation.arithmetic,printedOctaveGuards,scaleTop.eventually_ge_atTop 10000,
    workTop.eventually_ge_atTop (1000*log (256*K)),geometry]
    with N cof qlog large denom ar bands scale work geo
  intro P band q Q hQ
  have ⟨m32,v32,_,den⟩ := denom
  have ⟨yp,_,_,_⟩ := bands P band
  have qp := (FifthChildRationalPopulation.octData q).1
  have qp' : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have yq : y N<q.val := (ar q).cutoffGuard
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have WH : 10000*H N≤workScale N := mul_le_mul_of_nonneg_right scale (zero_le_one.trans H1)
  have wp : 0<workScale N := by linarith only [WH,H1]
  have each (p : ℕ) (hp : p∈sourcePrimes P) :
      OriginalSmoothRationalGrid.allowance C Q q.val (cofactorTop N p) (V N+1) (FifthOwnRationalPopulation.dens (V N))≤actualReference N p/(q.val:ℝ) := by
    obtain ⟨xp,lh,_,count⟩ := cof P p band hp
    let X := (cofactorTop N p:ℝ)
    have Xp : 0<X := Nat.cast_pos.mpr xp
    have price : log (256*K)+(33/32:ℝ)*log (q.val:ℝ)+(17/32:ℝ)*log X+3*H N≤log X := by
      linarith only [work,WH,wp,lh,(qlog q).2]
    have expPrice := exp_le_exp.mpr price
    rw [exp_add,exp_add,exp_add,exp_log (mul_pos (by norm_num) Kp),exp_log Xp] at expPrice
    have powPrice : 256*K*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ)*exp (3*H N)≤X := by
      rw [rpow_def_of_pos qp',rpow_def_of_pos Xp]
      simpa only [mul_comm (log (q.val:ℝ)),mul_comm (log X)] using expPrice
    have core := mul_le_mul_of_nonneg_right ((le_div_iff₀ (exp_pos (3*H N))).mpr powPrice)
      (by norm_num : (0:ℝ)≤1/8)
    have identity : (X/exp (3*H N))*(1/8:ℝ)=X*exp (-3*H N)/8 := by
      rw [show -3*H N=-(3*H N) by ring,exp_neg]
      ring
    rw [identity] at core
    have coef : 32*C*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ)≤
      (256*K*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ))*(1/8:ℝ) := by
      have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left C 1) (by norm_num : (0:ℝ)≤32))
        (rpow_nonneg qp'.le (33/32:ℝ))) (rpow_nonneg Xp.le (17/32:ℝ))
      exact b.trans_eq (by ring)
    exact finiteTagAllowance C0 m32 v32 qp.pos hQ den (large q) (coef.trans (core.trans count))
  unfold sourceAllowance
  apply (sum_le_sum each).trans
  rw [←sum_div,←poolSum qp yq yp ((by decide : 0<32).trans_le m32),mul_comm, mul_div_cancel_right₀ _ qp'.ne']

theorem widthLogGap : ∀ᶠ N : ℕ in atTop,∀q : FifthChildRationalPopulation.Octave N,
    log (q.val:ℝ)+workScale N/40≤log (V N:ℝ) := by
  have tu := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [mainRanges,geometry,tu,scaleTop.eventually_ge_atTop 10000,workTop.eventually_ge_atTop 4096]
    with N ranges g tu root Wlarge
  intro q
  let E := (topBits N:ℝ)*log 2
  let B := (baseBits N:ℝ)*log 2
  let T := (timeBits N:ℝ)*log 2
  let Y := log (childY N:ℝ)
  let Vlog := log (V N:ℝ)
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have l2h : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1
  have H0 := zero_lt_one.trans_le H1
  have Wbig : 10000*H N≤workScale N := mul_le_mul_of_nonneg_right root H0.le
  have Elo : (3/5:ℝ)*workScale N≤E := ranges.1
  have T0 : 0≤T := mul_nonneg (Nat.cast_nonneg _) l2.le
  have Tbound : T≤H N := by
    have h : T/H N<1 := by simpa only [T,timeBits,mainDegree,Nat.cast_mul] using tu
    simpa only [one_mul] using ((div_lt_iff₀ H0).mp h).le
  have Bbound : B≤3*H N := by
    have a := Nat.ceil_lt_add_one (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)
    change (baseBits N:ℝ)<_ at a
    have b := mul_le_mul_of_nonneg_right a.le l2.le
    dsimp only [B,T] at *
    linarith only [b,Tbound,l2h,H1]
  have boxLower : (5001/10000:ℝ)*E≤Vlog := by
    have z : (5001:ℝ)*(topBits N:ℝ)≤10000*(boxBits (topBits N) (baseBits N):ℝ) := by
      exact_mod_cast widthMargin (topBits N) (baseBits N)
    dsimp only [E,Vlog,V]
    rw [parentV,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    nlinarith only [mul_le_mul_of_nonneg_right z l2.le]
  have θ : (61/50:ℝ)≤thetaTop N := by unfold thetaTop;split <;> norm_num
  have i0 : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have i3 : FifthWindowCase.interior≤3 := by norm_num [FifthWindowCase.interior]
  let f := ((5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/thetaTop N
  have f0 : 0≤f := div_nonneg
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_nonneg i0 (Nat.cast_nonneg _)))
    ((by norm_num : (0:ℝ)≤61/50).trans θ)
  have upper := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one f0).le l2.le
  have feq : f*log 2=((5001/10000:ℝ)*E+(5099/10000:ℝ)*B+FifthWindowCase.interior*T)/thetaTop N := by
    dsimp only [f,E,B,T];ring
  rw [add_mul,one_mul,feq] at upper
  have scaled : ((5001/10000:ℝ)*E+(5099/10000:ℝ)*B+FifthWindowCase.interior*T)/thetaTop N≤(9/20:ℝ)*E := by
    apply (div_le_iff₀ ((by norm_num : (0:ℝ)<61/50).trans_le θ)).mpr
    have e0 : 0≤E := mul_nonneg (Nat.cast_nonneg _) l2.le
    have p := mul_le_mul_of_nonneg_left θ (mul_nonneg (by norm_num : (0:ℝ)≤9/20) e0)
    have iT := (mul_le_mul_of_nonneg_right i3 T0).trans (mul_le_mul_of_nonneg_left Tbound (by norm_num))
    refine le_trans ?_ p
    rw [show (9/20:ℝ)*E*(61/50)=(549/1000:ℝ)*E by ring]
    have abundance : 6000*H N≤E := by
      have t := (mul_le_mul_of_nonneg_left Wbig (by norm_num : (0:ℝ)≤3/5)).trans Elo
      rwa [←mul_assoc,show (3/5:ℝ)*10000=6000 by norm_num] at t
    have subtotal := add_le_add (mul_le_mul_of_nonneg_left Bbound (by norm_num : (0:ℝ)≤5099/10000)) iT
    calc
      _ = (5001/10000:ℝ)*E+((5099/10000:ℝ)*B+FifthWindowCase.interior*T) := by ring
      _ ≤ (5001/10000:ℝ)*E+((5099/10000:ℝ)*(3*H N)+3*H N) := add_le_add_right subtotal _
      _ ≤ _ := by linarith only [abundance,H1]
  have Yeq : Y=((max (baseBits N) ⌈f⌉₊:ℕ):ℝ)*log 2 := by simp [Y,childY,log_pow,firstBits,f]
  have gap : Y+workScale N/40≤Vlog := by
    rw [Yeq,Nat.cast_max,max_mul_of_nonneg _ _ l2.le]
    apply (le_sub_iff_add_le).mp
    apply max_le
    · change B≤Vlog-workScale N/40
      linarith only [boxLower,Elo,Wbig,H1,Bbound]
    · linarith only [boxLower,scaled,upper,l2h,Elo,Wlarge]
  obtain ⟨qp,_,qy⟩ := FifthChildRationalPopulation.octData q
  exact (add_le_add_left (log_le_log (Nat.cast_pos.mpr qp.pos) (Nat.cast_le.mpr qy)) _).trans gap

private theorem sourcePrimeCount (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀P : ℕ, V N≤P → (P:ℝ)/(4*log (2*(P:ℝ)))≤(sourcePrimes P).card := by
  obtain ⟨n0,pnt⟩ := eventually_atTop.mp primePriceSmall
  filter_upwards [fieldAndWidthTop.2.eventually_ge_atTop (max 32 (max n0 (32^4)))] with N large
  intro P bound
  have big := large.trans bound
  have p32 : 32≤P := (le_max_left _ _).trans big
  have P32 : 32≤2*P := by omega
  have pnt0 : n0≤2*P := ((le_max_left _ _).trans ((le_max_right _ _).trans big)).trans (by omega)
  have price : primePrice (2*P)≤((2*P:ℕ):ℝ)/32 := by
    refine (pnt (2*P) pnt0).trans ?_
    have pos : 0<((2*P:ℕ):ℝ) := by exact_mod_cast (show 0<2*P by omega)
    have power : (32:ℝ)^4≤((2*P:ℕ):ℝ) := by
      have l : (32:ℕ)^4≤P := (le_max_right _ _).trans ((le_max_right _ _).trans big)
      exact_mod_cast l.trans (show P≤2*P by omega)
    have r : (32:ℝ)≤((2*P:ℕ):ℝ)^(1/4:ℝ) := by
      have h := rpow_le_rpow (by norm_num : (0:ℝ)≤32^4) power (by norm_num : (0:ℝ)≤1/4)
      rwa [←rpow_natCast_mul (by norm_num : (0:ℝ)≤32),show ((4:ℕ):ℝ)*(1/4)=1 by norm_num,rpow_one] at h
    have s := mul_le_mul_of_nonneg_left r (rpow_nonneg pos.le (3/4:ℝ))
    rw [←rpow_add pos,show (3/4:ℝ)+1/4=1 by norm_num,rpow_one] at s
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr
    simpa only [mul_comm] using s
  have card := denominatorCount rh P32 price
  have incl : FifthOwnRationalPopulation.dens (2*P)⊆sourcePrimes P := by
    intro p hp
    obtain ⟨pr,lo,hi⟩ := denominatorData hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pr⟩
  have f : ((2*P:ℕ):ℝ)/(8*log ((2*P:ℕ):ℝ))=(P:ℝ)/(4*log (2*(P:ℝ))) := by
    push_cast
    ring
  rw [←f]
  exact card.trans (Nat.cast_le.mpr (card_le_card incl))

theorem poolLower (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ),PrintedOctave N P → ∀q : FifthChildRationalPopulation.Octave N,
      (V N:ℝ)^2*exp (-3*H N)/(8192*(q.val:ℝ)*log (V N:ℝ)*log (2*(P:ℝ)))≤pool N q.val P := by
  filter_upwards [sourcePrimeCount rh,cofactors rh,printedOctaveGuards,parentDenominatorLower rh,
    FifthChildRationalPopulation.arithmetic] with N tags cof bands den ar
  intro P band q
  have ⟨m32,v32,_,B⟩ := den
  have ⟨yp,vp,_,_⟩ := bands P band
  have qp := (FifthChildRationalPopulation.octData q).1
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have qy : y N<q.val := (ar q).cutoffGuard
  have mpos : 0<M N := (by decide : 0<32).trans_le m32
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr mpos
  have v0 : 0<(V N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have P0 : 0<(P:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le (v32.trans vp))
  have logV : 0<log (V N:ℝ) := log_pos (by exact_mod_cast ((by decide : 1<32).trans_le v32))
  have logP : 0<log (2*(P:ℝ)) := log_pos (by exact_mod_cast (show 1<2*P by omega))
  let E := exp (-3*H N)
  let F := (V N:ℝ)*(FifthOwnRationalPopulation.dens (V N)).card*E/(256*(P:ℝ))
  have Fz : 0≤F := div_nonneg
    (mul_nonneg (mul_nonneg v0.le (Nat.cast_nonneg _)) (exp_pos _).le)
    (mul_nonneg (by norm_num) P0.le)
  have one (p : ℕ) (hp : p∈sourcePrimes P) : F≤actualReference N p := by
    have ptag := sourcePrimeData hp
    have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr ptag.1.pos
    have ⟨_,_,Xr,A⟩ := cof P p band hp
    have pCap : (p:ℝ)≤2*(P:ℝ) := by exact_mod_cast ptag.2.2
    have Xmin : (M N:ℝ)*(V N:ℝ)/(32*(P:ℝ))≤cofactorTop N p :=
      (div_le_div_of_nonneg_left (mul_nonneg m0.le v0.le) (mul_pos (by norm_num : (0:ℝ)<16) p0)
        (by linarith only [pCap] : (16:ℝ)*p≤32*P)).trans Xr
    have low := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Xmin (exp_pos (-3*H N)).le)
      (by norm_num : (0:ℝ)≤8)).trans A
    have carry := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (FifthOwnRationalPopulation.dens (V N)).card)) m0.le
    have alg : F=(M N:ℝ)*(V N:ℝ)/(32*(P:ℝ))*exp (-3*H N)/8*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
      dsimp only [F,E]
      field_simp [m0.ne',P0.ne']
      ring
    exact alg.le.trans carry
  have total : ((sourcePrimes P).card:ℝ)*F≤(q.val:ℝ)*pool N q.val P := by
    rw [poolSum qp qy yp mpos,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum one
  have pts : ((P:ℝ)/(4*log (2*(P:ℝ))))*F≤(q.val:ℝ)*pool N q.val P :=
    (mul_le_mul_of_nonneg_right (tags P vp) Fz).trans total
  have Fmin : (V N:ℝ)*((V N:ℝ)/(8*log (V N:ℝ)))*E/(256*(P:ℝ))≤F :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B v0.le) (exp_pos _).le)
      (mul_nonneg (by norm_num) P0.le)
  have front := (mul_le_mul_of_nonneg_left Fmin (div_nonneg P0.le (mul_nonneg (by norm_num) logP.le))).trans pts
  apply le_of_mul_le_mul_right _ q0
  have alg : ((V N:ℝ)^2*exp (-3*H N)/(8192*(q.val:ℝ)*log (V N:ℝ)*log (2*(P:ℝ))))*(q.val:ℝ)=
      ((P:ℝ)/(4*log (2*(P:ℝ))))* ((V N:ℝ)*((V N:ℝ)/(8*log (V N:ℝ)))*E/(256*(P:ℝ))) := by
    dsimp only [E]
    field_simp [q0.ne',P0.ne',logV.ne',logP.ne']
    ring
  rw [alg]
  simpa only [mul_comm] using front

theorem poolLog (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ), PrintedOctave N P → ∀q : FifthChildRationalPopulation.Octave N,
      0<pool N q.val P ∧ 2*log (V N:ℝ)-log (q.val:ℝ)-10*H N≤log (pool N q.val P) := by
  filter_upwards [poolLower rh,printedOctaveGuards,parentDenominatorLower rh,geometry,mainRanges,
    scaleTop.eventually_ge_atTop 4096,timeTop.eventually_ge_atTop 8192] with N lower guard den geo main root Hbig
  intro P band q
  obtain ⟨_,Vp,pM,_⟩ := guard P band
  have ⟨_,v32,_,_⟩ := den
  have oneV : (1:ℝ)<V N := by exact_mod_cast ((by decide : 1<32).trans_le v32)
  have oneP : (1:ℝ)<2*(P:ℝ) := by exact_mod_cast (show 1<2*P by omega)
  have logV := log_pos oneV
  have logP := log_pos oneP
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (FifthChildRationalPopulation.octData q).1.pos
  have v0 := zero_lt_one.trans oneV
  have w0 : 0<workScale N := mul_pos ((by norm_num : (0:ℝ)<4096).trans_le root) (by linarith only [Hbig])
  have lN : (5/4:ℝ)*workScale N≤log (N:ℝ) := by
    exact (mul_le_mul_of_nonneg_right ((by norm_num : (5/4:ℝ)≤4096).trans root) w0.le).trans_eq
      (rootIdentity geo.1 geo.2.1)
  have lV : log (log (V N:ℝ))≤lam N := log_le_log logV (by linarith only [main.2.2.2.1,lN,w0])
  have lP : log (log (2*(P:ℝ)))≤lam N := log_le_log logP
    ((log_le_log (zero_lt_one.trans oneP) (by exact_mod_cast (show 2*P≤M N by omega))).trans
      (main.2.2.2.2.2.1.trans lN))
  have lamH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1) (one_le_rpow geo.1 (by norm_num))
  have qp : 0<8192*(q.val:ℝ)*log (V N:ℝ)*log (2*(P:ℝ)) :=
    mul_pos (mul_pos (mul_pos (by norm_num) q0) logV) logP
  have pos := div_pos (mul_pos (sq_pos_of_pos v0) (exp_pos (-3*H N))) qp
  have u := log_le_log pos (lower P band q)
  rw [log_div (mul_ne_zero (pow_ne_zero _ v0.ne') (exp_pos _).ne') qp.ne',
    log_mul (pow_ne_zero _ v0.ne') (exp_pos _).ne',log_pow,log_exp,
    log_mul (mul_ne_zero (mul_ne_zero (by norm_num) q0.ne') logV.ne') logP.ne',
    log_mul (mul_ne_zero (by norm_num) q0.ne') logV.ne',log_mul (by norm_num : (8192:ℝ)≠0) q0.ne'] at u
  norm_num only [Nat.cast_ofNat] at u
  exact ⟨pos.trans_le (lower P band q),by
    linarith only [u,lV,lP,lamH,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8192)]⟩

theorem incomingDensityFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀q : ℕ, 0<q → q≤childY N → exp (-(2048*H N))≤ incomingDensity N q := by
  filter_upwards [FifthSourcePositiveRows.axisMargins rh,FifthSourcePositiveRows.boxDensityNear rh 1 zero_lt_one,
    firstOctaveUnderParent,parentDenominatorLower rh] with N axis near qv den
  intro q qp qy
  obtain ⟨m32,v32,_,_⟩ := den
  let h := M N*V N
  have vp : 0<V N := (by decide : 0<32).trans_le v32
  have mp : 0<M N := (by decide : 0<32).trans_le m32
  have hp : 0<h := Nat.mul_pos mp vp
  have ht : h≤ShortScorePhysicalWidth.fieldM N*V N := le_rfl
  have hb : (ShortScorePhysicalWidth.fieldM N:ℝ)*(V N:ℝ)/8≤h := by
    push_cast [h]
    exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have vb : (V N:ℝ)/2≤V N := div_le_self (Nat.cast_nonneg _) (by norm_num)
  have prod : q*1≤2*childY N*(V N)^2 := by
    rw [mul_one]
    exact qy.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos vp)))
  have a := axis q h (V N) 1 0 qp hp Nat.one_pos vb le_rfl prod le_rfl zero_le_one ht
  have b := near q h (V N) 1 0 mp ((by decide : 2≤32).trans v32) qp
    (qy.trans (qv.trans (Nat.div_le_self _ _))) hp Nat.one_pos vb le_rfl prod le_rfl zero_le_one hb ht
  exact a.2.2.2.2.2.2.trans b.2.2

theorem incomingDensityLower (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀q : FifthChildRationalPopulation.Octave N, exp (-(2048*H N))≤ incomingDensity N q.val := by
  filter_upwards [incomingDensityFloor rh] with N floor
  intro q
  obtain ⟨qp,_,qy⟩ := FifthChildRationalPopulation.octData q
  exact floor q.val qp.pos qy

theorem diagonalBudgets (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ), PrintedOctave N P → ∀q : FifthChildRationalPopulation.Octave N,
      (q.val:ℝ)≤pool N q.val P*(incomingDensity N q.val)^2 ∧
      (q.val:ℝ)*exp (-((N.size:ℝ)^10))≤(incomingDensity N q.val)^2 := by
  filter_upwards [poolLog rh,incomingDensityLower rh,widthLogGap,rootLogBounds,
    scaleTop.eventually_ge_atTop 100000,geometry,InputDegreeScale.sizeTop.eventually_ge_atTop 4097,
    eventually_gt_atTop (0:ℕ)] with N pool cd gap root scale geo jlarge np
  intro P band q
  obtain ⟨μ0,m⟩ := pool P band q
  have c := cd q
  have c0 : 0< incomingDensity N q.val := (exp_pos _).trans_le c
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (FifthChildRationalPopulation.octData q).1.pos
  have lc := log_le_log (exp_pos _) c
  rw [log_exp] at lc
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have WH : 100000*H N≤workScale N := mul_le_mul_of_nonneg_right scale (zero_le_one.trans H1)
  have w0 : 0<workScale N := by linarith only [WH,H1]
  have WN : workScale N≤log (N:ℝ) := by
    rw [←rootIdentity geo.1 geo.2.1]
    exact le_mul_of_one_le_left w0.le ((by norm_num : (1:ℝ)≤100000).trans scale)
  have HN : H N≤log (N:ℝ) := by linarith only [WH,H1,WN]
  have nlog := log_le_log (Nat.cast_pos.mpr np : (0:ℝ)<N)
    (by exact_mod_cast (Nat.lt_size_self N).le : (N:ℝ)≤2^N.size)
  rw [log_pow] at nlog
  have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have jlog := nlog.trans ((mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)).trans_eq (mul_one _))
  constructor
  · apply (log_le_log_iff q0 (mul_pos μ0 (sq_pos_of_pos c0))).mp
    rw [log_mul μ0.ne' (pow_ne_zero _ c0.ne'),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [lc,m,gap q,WH,H1]
  · apply (log_le_log_iff (mul_pos q0 (exp_pos _)) (sq_pos_of_pos c0)).mp
    rw [log_mul q0.ne' (exp_pos _).ne',log_exp,log_pow]
    norm_num only [Nat.cast_ofNat]
    have j : (4097:ℝ)≤N.size := by exact_mod_cast jlarge
    have j1 : (1:ℝ)≤N.size := (by norm_num : (1:ℝ)≤4097).trans j
    have price : 4097*(N.size:ℝ)≤(N.size:ℝ)^10 :=
      (mul_le_mul_of_nonneg_right j (Nat.cast_nonneg _)).trans
        (by rw [←sq]; exact pow_le_pow_right₀ j1 (by decide : (2:ℕ)≤10))
    linarith only [lc,price,HN,jlog,WN,(root q).2,w0]

theorem parentVolume : ∀ᶠ N : ℕ in atTop, (V N)^2≤M N ∧ V N≤3*M N/4 := by
  filter_upwards [mainRanges,fieldAndWidthTop.1.eventually_ge_atTop 32,
    fieldAndWidthTop.2.eventually_ge_atTop 32,workTop.eventually_ge_atTop 4096]
    with N m m32 v32 w
  have vp : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have vM : (V N)^2≤M N := by
    have r : (V N:ℝ)^2≤M N := (log_le_log_iff (sq_pos_of_pos vp) mp).mp (by
      rw [log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [m.2.2.2.1,m.2.2.2.2.1,w])
    exact_mod_cast r
  have b := Nat.mul_le_mul_left (V N) ((by decide : 2≤32).trans v32)
  have lv : 2*V N≤(V N)^2 := by simpa only [pow_two,mul_comm] using b
  have z := lv.trans vM
  exact ⟨vM,by omega⟩

private theorem finiteResidual (rh : RiemannHypothesis) {N q P : ℕ}
    (q0 : 0<q) (m32 : 32≤M N) (mPrice : primePrice (M N)≤(M N:ℝ)/32)
    (volume : (V N)^2≤M N) :
    sourceResidualPrice q (y N) (M N) (V N) P/(((3*M N/4:ℕ):ℝ)*envSize (M N)*q)≤
      (4224*log (M N:ℝ)*(productEnd (M N) (V N)).size)*pool N q P := by
  let Ql := ((3*M N/4:ℕ):ℝ)
  let X := (M N:ℝ)
  let T := productEnd (M N) (V N)
  let A : ℝ := (pooledNumerators q (y N) (M N) (V N) P).card
  let B : ℝ := (childDenominators (V N)).card
  let m := pool N q P
  have X1 : 1<X := by dsimp only [X];exact_mod_cast ((by decide : 1<32).trans_le m32)
  have xp := zero_lt_one.trans X1
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr q0
  have lp := log_pos X1
  have e := envLower rh m32 mPrice
  have ql : X/2≤Ql := by
    have r : (M N:ℝ)≤2*((3*M N/4:ℕ):ℝ) := by exact_mod_cast (show M N≤2*(3*M N/4) by omega)
    linarith only [r]
  have room : T≤(M N)^2 := by
    dsimp only [T,productEnd,numeratorEnd]
    calc
      _ ≤ M N*V N*V N := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ = M N*((V N)^2) := by ring
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left (M N) volume
  have t : (T:ℝ)≤X^2 := by dsimp only [X]; exact_mod_cast room
  have t0 : 0≤(T:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
  have pad : X^2+4*Real.pi*((T:ℝ)+1)≤33*X^2 := by
    have p := mul_le_mul_of_nonneg_right pi_le_four t0
    have x := one_le_pow₀ (n := 2) X1.le
    nlinarith only [p,x,t]
  have product : A*B=m*((q:ℝ)*X) := by
    change A*B=(A*B/((q:ℝ)*X))*((q:ℝ)*X)
    rw [div_mul_cancel₀ _ (mul_pos qp xp).ne']
  have scalar : 0≤(T.size:ℝ)*(A*B) := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have bound := mul_le_mul_of_nonneg_right pad scalar
  have denLo : (X/2)*(X^2/(64*log X))*(q:ℝ)≤Ql*envSize (M N)*(q:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul ql e (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) lp.le))
      ((div_pos xp (by norm_num)).trans_le ql).le) qp.le
  have day : 0<(X/2)*(X^2/(64*log X))*(q:ℝ) :=
    mul_pos (mul_pos (div_pos xp (by norm_num)) (div_pos (sq_pos_of_pos xp) (mul_pos (by norm_num) lp))) qp
  have priceLo : 0≤33*X^2*((T.size:ℝ)*(A*B)) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) scalar
  unfold sourceResidualPrice
  have rearrange : (T.size:ℝ)*A*B=(T.size:ℝ)*(A*B) := by ring
  change (X^2+4*Real.pi*((T:ℝ)+1))*((T.size:ℝ)*A*B)/(Ql*envSize (M N)*q)≤_
  rw [rearrange]
  apply (div_le_div₀ priceLo bound day denLo).trans_eq
  rw [product]
  change 33*X^2*((T.size:ℝ)*(m*((q:ℝ)*X)))/((X/2)*(X^2/(64*log X))*(q:ℝ))=
    (4224*log X*(T.size:ℝ))*m
  field_simp [qp.ne',xp.ne',lp.ne']
  ring

theorem residualBudget (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ), PrintedOctave N P → ∀q : FifthChildRationalPopulation.Octave N,
      sourceResidualPrice q.val (y N) (M N) (V N) P/(((3*M N/4:ℕ):ℝ)*envSize (M N)*q.val)≤(pool N q.val P)^2 := by
  have growth := (tendsto_exp_mul_div_rpow_atTop 2 (1/5) (by norm_num : (0:ℝ)<1/5)).comp workTop
  filter_upwards [poolLog rh,rootLogBounds,parentVolume,parentDenominatorLower rh,primeMargins,
    mainRanges,scaleTop.eventually_ge_atTop 10000,workTop.eventually_ge_atTop 4096,geometry,
    growth.eventually_ge_atTop 40000] with N pl qlog vol den prime main scale large geo grow
  intro P band q
  have ⟨m32,_,_,_⟩ := den
  have ⟨mp,ml⟩ := pl P band q
  have qp := (FifthChildRationalPopulation.octData q).1.pos
  let T := productEnd (M N) (V N)
  let W := workScale N
  have wp : 0<W := (by norm_num : (0:ℝ)<4096).trans_le large
  have M0 : 0<M N := (by decide : 0<32).trans_le m32
  have Tbound : T≤(M N)^2 := by
    dsimp only [T,productEnd,numeratorEnd]
    calc
      _ ≤ M N*V N*V N := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ = M N*((V N)^2) := by ring
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left (M N) vol.1
  have size := (Nat.cast_le.mpr (Nat.size_le_size Tbound) : (T.size:ℝ)≤((M N)^2).size).trans
    (logSize (Nat.pow_pos M0 : 0<(M N)^2))
  rw [Nat.cast_pow,log_pow] at size
  norm_num only [Nat.cast_ofNat] at size
  have zz : (T.size:ℝ)≤6*W := by linarith only [size,main.2.2.2.2.2.1,large]
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have wh : 10000*H N≤W := mul_le_mul_of_nonneg_right scale (zero_le_one.trans H1)
  have logPool : W/5≤log (pool N q.val P) := by linarith only [ml,qlog q |>.2,main.2.2.1,wh,H1]
  have v := exp_le_exp.mpr logPool
  rw [exp_log mp] at v
  have payment : 4224*log (M N:ℝ)*(T.size:ℝ)≤exp (W/5) := by
    have g : 40000≤exp ((1/5:ℝ)*W)/W^(2:ℝ) := grow
    rw [rpow_two] at g
    have w := (le_div_iff₀ (sq_pos_of_pos wp)).mp g
    have m := mul_le_mul main.2.2.2.2.2.1 zz (Nat.cast_nonneg T.size : (0:ℝ)≤T.size)
      (mul_nonneg (by norm_num : (0:ℝ)≤5/4) wp.le)
    have a := mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ)≤4224)
    rw [show (1/5:ℝ)*W=W/5 by ring] at w
    nlinarith only [a,w,sq_nonneg W]
  exact (finiteResidual rh qp m32 prime.2.1 vol.1).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right (payment.trans v) mp.le)

theorem balancedInput : ∀ᶠ N : ℕ in atTop,∀ A B : ℕ,
    A.Prime → B.Prime → N=A*B → 3*A<2*B → 4*B<7*A →
      M N*V N<8*A ∧ M N*V N<8*B ∧
      (∀ p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) := by
  filter_upwards [mainRanges,fieldAndWidthTop.1.eventually_ge_atTop 32,geometry,
    scaleTop.eventually_ge_atTop 4096,workTop.eventually_ge_atTop 4096,eventually_gt_atTop (0:ℕ)]
    with N m m32 geo grow Wbig np
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have vp : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have wp : 0<workScale N := (by norm_num : (0:ℝ)<4096).trans_le Wbig
  have big : 4096*workScale N≤log (N:ℝ) :=
    (mul_le_mul_of_nonneg_right grow wp.le).trans_eq (rootIdentity geo.1 geo.2.1)
  have n0 : 0<(N:ℝ) := Nat.cast_pos.mpr np
  have square : (M N*V N)^2≤N := by
    have a : ((M N:ℝ)*V N)^2≤N := (log_le_log_iff (sq_pos_of_pos (mul_pos mp vp)) n0).mp (by
      rw [log_pow,log_mul mp.ne' vp.ne']
      norm_num only [Nat.cast_ofNat]
      linarith only [m.2.2.2.2.2.1,m.2.2.2.1,big,wp])
    exact_mod_cast a
  let Y := FifthOwnSeparated.roughCutoff N
  have yp : 0<(Y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ylog : log (Y:ℝ)=(topBits N:ℝ)*log 2 := by simp [Y,FifthOwnSeparated.roughCutoff,log_pow]
  have ysq : 4*Y^2≤N := by
    have t : log ((2*(Y:ℝ))^2)≤log (N:ℝ) := by
      rw [log_pow,log_mul (by norm_num) yp.ne',ylog]
      norm_num only [Nat.cast_ofNat]
      linarith only [m.2.1,big,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have a := (log_le_log_iff (sq_pos_of_pos (mul_pos (by norm_num) yp)) n0).mp t
    rw [mul_pow,show (2:ℝ)^2=4 by norm_num] at a
    exact_mod_cast a
  intro A B ap bp shape lt hi
  have upperA : N≤2*A^2 := by
    rw [shape,show 2*A^2=A*(2*A) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have upperB : N≤B^2 := by
    rw [shape,sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have y0 : 0<Y := Nat.cast_pos.mp yp
  have y2 : 0<Y^2 := Nat.pow_pos y0
  have yA : Y<A := by
    by_contra! bad
    have t := Nat.pow_le_pow_left bad 2
    omega
  have yB : Y<B := by
    by_contra! bad
    have t := Nat.pow_le_pow_left bad 2
    omega
  have one (p : ℕ) (pn : N≤2*p^2) : M N*V N<8*p := by
    by_contra! bad
    have s := Nat.pow_le_pow_left bad 2
    rw [mul_pow,show (8:ℕ)^2=64 by decide] at s
    omega
  refine ⟨one A upperA,one B (upperB.trans (by omega)),?_⟩
  intro p hp psmall divides
  rw [shape] at divides
  rcases hp.dvd_mul.mp divides with a|b
  · exact (not_le_of_gt yA) ((Nat.prime_dvd_prime_iff_eq hp ap).mp a ▸ psmall)
  · exact (not_le_of_gt yB) ((Nat.prime_dvd_prime_iff_eq hp bp).mp b ▸ psmall)

theorem actualWeightedEnergy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (P n A B : ℕ),PrintedOctave N P → n+2=mainDegree N →
    A.Prime → B.Prime → N=A*B → 3*A<2*B → 4*B<7*A →
    ∀q : FifthChildRationalPopulation.Octave N,
    ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀ (base : FifthIncomingPublic.BaseFamily N n (M N) F)
      (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
    (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
        exact sourceCoefficientEnergy (FifthIncomingPublic.originalSampler N large sp)
          q.val (y N) (childY N) (M N) (V N) P base.form
          (fun Q r s => FifthIncomingPublic.sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) (keep Q r s))≤
            (66+624*(N.size:ℝ)^30760)*((D N)^(194:ℝ)/(q.val:ℝ))^2) := by
  obtain ⟨C,C0,weighted⟩ := FifthIncomingPublic.fifthWeightedCount rh grh
  filter_upwards [weighted,actualAllowance rh C0,residualBudget rh,diagonalBudgets rh,poolLog rh,
    normalizePrinted rh,balancedInput,parentVolume,parentDenominatorLower rh,FifthChildRationalPopulation.arithmetic]
    with N weighted allow residual diagonal pop norm balanced volume den ar
  intro P n A B band deg ap bp shape low high q F monic irr fd base large sp keep
  letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
  have ⟨m32,_,env,_⟩ := den
  have ⟨Va,Vb,_⟩ := balanced A B ap bp shape low high
  obtain ⟨h,yp,vp,pM,qv,a0,c0,_,priced,wcap⟩ := norm P band q
  have q2 := ((by decide : 2<32).trans_le (ar q).widthLarge).trans (ar q).widthGuard
  obtain ⟨diag,finite⟩ := diagonal P band q
  let w := fun Q r s => FifthIncomingPublic.sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)
  have wBound (Q : ℕ) (_ : Q∈fieldPrimes (M N)) (r : ℕ) (_ : r∈offsets (M N))
      (s : ZMod q.val) (v : ℕ×ℕ) (hv : v∈sourcePoints q.val (y N) (M N) (V N) P Q r s)
      (xs : List (Option ℤ)) : 0≤w Q r s v xs ∧ w Q r s v xs≤capWeight N P h := by
    with_reducible exact wcap Q r s v xs (keep Q r s) hv
  have eqM : ShortScorePhysicalWidth.fieldM N=M N := rfl
  rw [eqM] at weighted
  exact weighted n q.val (y N) P A B deg ap bp shape ((by decide : 4≤32).trans m32) env yp vp pM Va Vb volume.2
      q2 qv (allow P band q) (pop P band q).1 (residual P band q) diag finite F monic irr fd base
      (capWeight N P h) ((D N)^(194:ℝ)) a0 c0.le priced w wBound large sp

end FifthIncomingPooledBudget

#print axioms FifthIncomingPooledBudget.actualWeightedEnergy
