module

public import MainRoutedTopNormalization
public import Mathlib.Data.Nat.Size
public import FifthIncomingAllPrimes
public import MainInternalSpectral

@[expose] public section

/-! Astra 6.2. Numerical and rational budgets for the original marked
incoming law on the actual top source bands. -/
noncomputable section
namespace MainRoutedTopBudget
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData baseLog topComparator sourceDensitySharp tagDeletion scaleConstant)
open FifthIncomingPooledBudget (parentDenominatorLower rootLogBounds widthLogGap incomingDensityFloor)
open MainRoutedSchedule MainRoutedRational MainRoutedTopOwn
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000

theorem cofactors (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p≤sourceUpper N →
      let X := cofactorTop N p
      let W := workScale N
      0<X ∧ (37/50:ℝ)*W≤log (X:ℝ) ∧
      (M N:ℝ)*(V N:ℝ)/(16*(p:ℝ))≤X ∧
      (X:ℝ)*exp (-3*H N)/8≤(nums (y N) (M N) (V N) p).card := by
  obtain ⟨u0,h⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [actualRanges,mainRanges,rationalLogDensity rh,
    scaleTop.eventually_ge_atTop (4096*u0),workTop.eventually_ge_atTop 4096]
    with N ranges main density large Wbig
  intro p pp capP X W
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
  have card : (X:ℝ)*exp (-3*H N)/8≤(nums (y N) (M N) (V N) p).card :=
    (div_le_div_of_nonneg_right (by simpa only [mul_comm,X,y,rationalCutoff,cofactorTop,M,V] using mult) (by norm_num : (0:ℝ)≤8)).trans num
  exact ⟨X0,lower,(log_le_log_iff (div_pos (mul_pos M0 V0) (mul_pos (by norm_num) P0)) X0').mp logFloor,card⟩

theorem tagHalf (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀q : Incoming N, ∀p : ℕ,p.Prime → p≤sourceUpper N →
      ((nums (y N) (M N) (V N) p).card:ℝ)/2≤(tagNumerators q.val (y N) (M N) (V N) p).card := by
  filter_upwards [sourceDensitySharp rh,baseLog,timeTop.eventually_ge_atTop 1024] with N density bLow Hbig
  intro q p pp cap
  have ⟨qp,base,_⟩ := incomingData q
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have w := bLow.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr base.le))
  have sizable : 16*exp (H N/100)≤(q.val:ℝ) := (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) q0).mp (by
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [w,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)])
  let X := (cofactorTop N p:ℝ)
  have red := tagDeletion (y:=y N) (M:=M N) (V:=V N) qp pp
  have b : ((nums (y N) (M N) (V N) p).card:ℝ)≤
      ((tagNumerators q.val (y N) (M N) (V N) p).card:ℝ)+((tops (M N) (V N) p/q.val:ℕ):ℝ) := by exact_mod_cast red
  have box : ((tops (M N) (V N) p/q.val:ℕ):ℝ)≤X/q.val :=
    (le_div_iff₀ q0).mpr (by dsimp only [X,cofactorTop]; exact_mod_cast Nat.div_mul_le_self (tops (M N) (V N) p) q.val)
  have small : X/(q.val:ℝ)≤X*exp (-H N/100)/16 := calc
    _ ≤ X/(16*exp (H N/100)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (exp_pos _)) sizable
    _ = _ := by rw [show -H N/100=-(H N/100) by ring,exp_neg];ring
  have low := density p pp cap
  linarith only [b,box,small,low]

theorem poolByTag {N q P : ℕ} (qp : 0<q) (mp : 0<M N) (yp : y N≤P) :
    (q:ℝ)*pool N q P=∑p∈sourcePrimes P,
      ((tagNumerators q (y N) (M N) (V N) p).card:ℝ)*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  have M0 : (M N:ℝ)≠0 := Nat.cast_ne_zero.mpr mp.ne'
  unfold pool sourceReference
  rw [pooledCard yp,Nat.cast_sum]
  calc
    _ = (∑p∈sourcePrimes P,((tagNumerators q (y N) (M N) (V N) p).card:ℝ))*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
      unfold FifthOwnRationalPopulation.dens
      field_simp [q0,M0]
    _ = _ := by simp only [sum_mul,sum_div]

private theorem sourcePrimeCount (rh : RiemannHypothesis) : ∀ᶠ P : ℕ in atTop, (P:ℝ)/(4*log (2*(P:ℝ)))≤(sourcePrimes P).card := by
  obtain ⟨n0,pnt⟩ := eventually_atTop.mp primePriceSmall
  filter_upwards [eventually_ge_atTop (max 32 (max n0 (32^4)))] with P big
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


theorem qRanges : ∀ᶠ N : ℕ in atTop,∀q : Incoming N,
    H N/2≤log (q.val:ℝ) ∧ log (q.val:ℝ)≤workScale N/3 ∧
    log (q.val:ℝ)+workScale N/40≤log (V N:ℝ) := by
  filter_upwards [baseLog,topComparator,rootLogBounds,widthLogGap] with N base top logs gap
  intro q
  obtain ⟨prime,lo,_⟩ := incomingData q
  obtain ⟨t,leT,_,_⟩ := top q
  have qp : 0<(q.val:ℝ) := Nat.cast_pos.mpr prime.pos
  have l := log_le_log qp (Nat.cast_le.mpr leT)
  exact ⟨base.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr lo.le)),
    l.trans (logs t).2,(add_le_add_left l _).trans (gap t)⟩

theorem rootLarge : ∀ᶠ N : ℕ in atTop,∀q : Incoming N,16*log (V N:ℝ)≤(q.val:ℝ) := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/2) (by norm_num : (0:ℝ)<1/2)).comp timeTop
  filter_upwards [qRanges,mainRanges,IntegerInputScales.geometry,timeTop.eventually_ge_atTop 1,
    grow.eventually_ge_atTop 16] with N ranges main geo big grow
  intro q
  have hp : 0<H N := by linarith only [big]
  have l := exp_le_exp.mpr (ranges q).1
  rw [exp_log (Nat.cast_pos.mpr (incomingData q).1.pos)] at l
  change (16:ℝ)≤exp ((1/2:ℝ)*H N)/(H N)^(2:ℝ) at grow
  rw [rpow_two] at grow
  have g := (le_div_iff₀ (sq_pos_of_pos hp)).mp grow
  have w : workScale N≤(H N)^2 := by
    have b : rootScale N≤H N := le_mul_of_one_le_right
      (rpow_nonneg (zero_le_one.trans geo.1) _) geo.2.1
    exact (mul_le_mul_of_nonneg_right b hp.le).trans_eq (by ring)
  have z : log (V N:ℝ)≤workScale N := by
    have t := main.2.2.2.1
    have wp : 0≤workScale N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) hp.le
    linarith only [t,wp]
  exact (mul_le_mul_of_nonneg_left (z.trans w) (by norm_num)).trans
    (g.trans (by simpa only [div_eq_mul_inv,one_mul,mul_comm (H N)] using l))

/-- The true pooled tagged reference after eliminating multiples of the
incoming prime, including when the latter is below the smooth cutoff. -/
theorem poolLog (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),route j=0 → Bands N j s → ∀q : Incoming N,
    let P := lowEdge s
    0<pool N q.val P ∧ 2*log (V N:ℝ)-log (q.val:ℝ)-2*H N≤log (pool N q.val P) := by
  obtain ⟨T,primeCount⟩ := eventually_atTop.mp (sourcePrimeCount rh)
  filter_upwards [MainRoutedTopNormalization.bandTags,actualGuards,topGeometry,MainRoutedOwn.referencePrice rh,
    tagHalf rh,mainRanges,IntegerInputScales.geometry,timeTop.eventually_ge_atTop
    (max 64 (log ((T+1:ℕ):ℝ)+1)),scaleTop.eventually_ge_atTop 4096] with
    N tags guards geometry ref half main geo Hbig root
  intro j s top band q P
  obtain ⟨_,tag⟩ := tags j s band
  obtain ⟨wid,_⟩ := geometry j top
  obtain ⟨qp,_,_⟩ := incomingData q
  have g := guards j s band
  have Tle : T≤P := by
    have Ylo : 1000*H N≤log (y N:ℝ) := main.2.2.2.2.2.2.1
    have Yp : 0<(y N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have Tp : 0<((T+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h := (le_max_right _ _).trans Hbig
    have l : ((T+1:ℕ):ℝ)≤(y N:ℝ) :=
      (log_le_log_iff Tp Yp).mp (by linarith only [Ylo,h,(le_max_left _ _).trans Hbig])
    exact (Nat.le_succ _).trans ((Nat.cast_le.mp l).trans g.tagAboveSmooth)
  have Hl := (le_max_left _ _).trans Hbig
  have H0 : 0<H N := by linarith only [Hl]
  have Wp : 0<workScale N := mul_pos (zero_lt_one.trans_le (one_le_rpow geo.1 (by norm_num))) H0
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have mp : 0<M N := (by decide : 0<32).trans_le g.fieldLarge
  have vp : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p0 : 0<(P:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p1 : 1≤(P:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have lp : 0<log (2*(P:ℝ)) := log_pos (by linarith only [p1])
  let E := exp (-((419/1000000:ℝ)*H N))
  let F := ((V N:ℝ)^2/(2*(P:ℝ)))*E/2
  have F0 : 0≤F := div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) p0.le))
    (exp_pos _).le) (by norm_num)
  have each (p : ℕ) (hp : p∈sourcePrimes P) : F≤
      ((tagNumerators q.val (y N) (M N) (V N) p).card:ℝ)*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
    have pp := (sourcePrimeData hp).1
    have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
    have h := ref j p (tag p hp).1
    rw [wid] at h
    have e : ((V N:ℝ)^2/p)*E≤actualReference N p := h
    have upper : (p:ℝ)≤2*(P:ℝ) := by exact_mod_cast (sourcePrimeData hp).2.2
    have Epos : 0<E := exp_pos _
    have front : F≤((V N:ℝ)^2/p)*E/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg (V N:ℝ)) ppos upper) Epos.le)
      (by norm_num : (0:ℝ)≤2)
    have b := (front.trans (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ)≤2)))
    have hhalf := half q p pp (tag p hp).2
    have lift := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg ((FifthOwnRationalPopulation.dens (V N)).card)))
      (Nat.cast_nonneg (M N))
    have eq : actualReference N p/2=((nums (y N) (M N) (V N) p).card:ℝ)/2*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
      unfold actualReference reference
      ring
    exact b.trans (eq.le.trans lift)
  have total : ((sourcePrimes P).card:ℝ)*F≤(q.val:ℝ)*pool N q.val P := by
    rw [poolByTag qp.pos mp g.tagAboveSmooth,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum each
  have pay := (mul_le_mul_of_nonneg_right (primeCount P Tle) F0).trans total
  have pp : 0<16*(q.val:ℝ)*log (2*(P:ℝ)) := mul_pos (mul_pos (by norm_num) q0) lp
  let L := (V N:ℝ)^2*E/(16*(q.val:ℝ)*log (2*(P:ℝ)))
  have lp' : 0<L := div_pos (mul_pos (sq_pos_of_pos vp) (exp_pos _)) pp
  have cond : L≤pool N q.val P := by
    apply (mul_le_mul_iff_left₀ q0).mp
    have a : L*(q.val:ℝ)=(P:ℝ)/(4*log (2*(P:ℝ)))*F := by
      dsimp only [L,F]
      field_simp [p0.ne',q0.ne',lp.ne']
      ring
    rw [a,mul_comm _ (q.val:ℝ)]
    exact pay
  have lo := log_le_log lp' cond
  have eL : log L=2*log (V N:ℝ)-(419/1000000:ℝ)*H N-log 16-log (q.val:ℝ)-log (log (2*(P:ℝ))) := by
    dsimp only [L,E]
    rw [log_div (mul_pos (sq_pos_of_pos vp) (exp_pos _)).ne' pp.ne',
      log_mul (sq_pos_of_pos vp).ne' (exp_pos _).ne',log_exp,log_pow,
      log_mul (mul_pos (by norm_num) q0).ne' lp.ne',log_mul (by norm_num) q0.ne']
    push_cast
    ring
  rw [eL] at lo
  have ratio : 3*M N/4≤M N := by omega
  have topM : 2*P≤M N := g.upperTag.trans ratio
  have logP : log (2*(P:ℝ))≤log (M N:ℝ) := log_le_log (mul_pos (by norm_num) p0)
    (by exact_mod_cast topM)
  have lN : (5/4:ℝ)*workScale N≤log (N:ℝ) := by
    exact (mul_le_mul_of_nonneg_right ((by norm_num : (5/4:ℝ)≤4096).trans root) Wp.le).trans_eq
      (rootIdentity geo.1 geo.2.1)
  have lP : log (log (2*(P:ℝ)))≤lam N := log_le_log lp (logP.trans (main.2.2.2.2.2.1.trans lN))
  have lH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1) (one_le_rpow geo.1 (by norm_num))
  have l16 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
  exact ⟨lp'.trans_le cond,by linarith only [lo,lP,lH,Hl,l16]⟩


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
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ),route j=0 → Bands N j s → ∀q : Incoming N,
    ∀Q∈fieldPrimes (M N),sourceAllowance C q.val (M N) (V N) (lowEdge s) Q≤pool N q.val (lowEdge s) := by
  let K := max (2*C) 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  have C2 : 0≤2*C := mul_nonneg (by norm_num) C0
  filter_upwards [cofactors rh,qRanges,rootLarge,parentDenominatorLower rh,MainRoutedTopNormalization.bandTags,
    actualGuards,tagHalf rh,scaleTop.eventually_ge_atTop 10000,
    workTop.eventually_ge_atTop (1000*log (256*K)),IntegerInputScales.geometry]
    with N cof qlog large denom tags guards half scale work geo
  intro j s _ band q Q hQ
  let P := lowEdge s
  obtain ⟨m32,v32,_,den⟩ := denom
  obtain ⟨_,tag⟩ := tags j s band
  obtain ⟨qp,_,_⟩ := incomingData q
  have qp' : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have M0 : 0<M N := (by decide : 0<32).trans_le m32
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr M0
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have WH : 10000*H N≤workScale N := mul_le_mul_of_nonneg_right scale (zero_le_one.trans H1)
  have wp : 0<workScale N := by linarith only [WH,H1]
  have each (p : ℕ) (hp : p∈sourcePrimes P) :
      OriginalSmoothRationalGrid.allowance (2*C) Q q.val (cofactorTop N p) (V N+1) (FifthOwnRationalPopulation.dens (V N))≤
          actualReference N p/(q.val:ℝ) := by
    have pp := (sourcePrimeData hp).1
    obtain ⟨xp,lh,_,count⟩ := cof p pp (tag p hp).2
    let X := (cofactorTop N p:ℝ)
    have Xp : 0<X := Nat.cast_pos.mpr xp
    have price : log (256*K)+(33/32:ℝ)*log (q.val:ℝ)+(17/32:ℝ)*log X+3*H N≤log X := by
      linarith only [work,WH,wp,lh,(qlog q).2.1]
    have expPrice := exp_le_exp.mpr price
    rw [exp_add,exp_add,exp_add,exp_log (mul_pos (by norm_num) Kp),exp_log Xp] at expPrice
    have power : 256*K*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ)*exp (3*H N)≤X := by
      rw [rpow_def_of_pos qp',rpow_def_of_pos Xp]
      simpa only [mul_comm (log (q.val:ℝ)),mul_comm (log X)] using expPrice
    have core := mul_le_mul_of_nonneg_right ((le_div_iff₀ (exp_pos (3*H N))).mpr power)
      (by norm_num : (0:ℝ)≤1/8)
    have id : (X/exp (3*H N))*(1/8:ℝ)=X*exp (-3*H N)/8 := by
      rw [show -3*H N=-(3*H N) by ring,exp_neg]
      ring
    rw [id] at core
    have coef : 32*(2*C)*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ)≤
        (256*K*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ))*(1/8:ℝ) := by
      have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left (2*C) 1) (by norm_num : (0:ℝ)≤32))
        (rpow_nonneg qp'.le (33/32:ℝ))) (rpow_nonneg Xp.le (17/32:ℝ))
      exact b.trans_eq (by ring)
    exact finiteTagAllowance C2 m32 v32 qp.pos hQ den (large q) (coef.trans (core.trans count))
  have kept (p : ℕ) (hp : p∈sourcePrimes P) : actualReference N p/2≤
      ((tagNumerators q.val (y N) (M N) (V N) p).card:ℝ)*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
    have lo := half q p (sourcePrimeData hp).1 (tag p hp).2
    have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg ((FifthOwnRationalPopulation.dens (V N)).card))) mp.le
    have eq : actualReference N p/2=((nums (y N) (M N) (V N) p).card:ℝ)/2*(FifthOwnRationalPopulation.dens (V N)).card/(M N:ℝ) := by
      unfold actualReference reference
      ring
    exact eq.le.trans z
  have T : (∑p∈sourcePrimes P,actualReference N p)/2≤(q.val:ℝ)*pool N q.val P := by
    rw [poolByTag qp.pos M0 (guards j s band).tagAboveSmooth,sum_div]
    exact sum_le_sum kept
  have lhs : sourceAllowance (2*C) q.val (M N) (V N) P Q≤
      (∑p∈sourcePrimes P,actualReference N p)/(q.val:ℝ) := by
    unfold sourceAllowance
    rw [sum_div]
    exact sum_le_sum each
  have b : (∑p∈sourcePrimes P,actualReference N p)≤2*(q.val:ℝ)*pool N q.val P := by linarith only [T]
  have a := lhs.trans (div_le_div_of_nonneg_right b qp'.le)
  rw [scaleConstant] at a
  change 2*sourceAllowance C q.val (M N) (V N) P Q≤_ at a
  have e : 2*(q.val:ℝ)*pool N q.val P/(q.val:ℝ)=2*pool N q.val P := by
    field_simp [qp'.ne']
  rw [e] at a
  exact le_of_mul_le_mul_left a (by norm_num)

theorem diagonalBudgets (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀(j : Fin 5) (s : ℕ),route j=0 → Bands N j s → ∀q : Incoming N,
      let P := lowEdge s
      (q.val:ℝ)≤pool N q.val P*(incomingDensity N q.val)^2 ∧
      (q.val:ℝ)*exp (-((N.size:ℝ)^10))≤(incomingDensity N q.val)^2 := by
  filter_upwards [poolLog rh,incomingDensityFloor rh,qRanges,
    scaleTop.eventually_ge_atTop 100000,geometry,InputDegreeScale.sizeTop.eventually_ge_atTop 4097,
    eventually_gt_atTop (0:ℕ)] with N pool cd root scale geo jlarge np
  intro j s top band q P
  obtain ⟨μ0,m⟩ := pool j s top band q
  obtain ⟨qp,_,qy⟩ := incomingData q
  have c := cd q.val qp.pos qy
  have c0 : 0< incomingDensity N q.val := (exp_pos _).trans_le c
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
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
    linarith only [lc,m,(root q).2.2,WH,H1]
  · apply (log_le_log_iff (mul_pos q0 (exp_pos _)) (sq_pos_of_pos c0)).mp
    rw [log_mul q0.ne' (exp_pos _).ne',log_exp,log_pow]
    norm_num only [Nat.cast_ofNat]
    have j : (4097:ℝ)≤N.size := by exact_mod_cast jlarge
    have j1 : (1:ℝ)≤N.size := (by norm_num : (1:ℝ)≤4097).trans j
    have price : 4097*(N.size:ℝ)≤(N.size:ℝ)^10 :=
      (mul_le_mul_of_nonneg_right j (Nat.cast_nonneg _)).trans
        (by rw [←sq]; exact pow_le_pow_right₀ j1 (by decide : (2:ℕ)≤10))
    linarith only [lc,price,HN,jlog,WN,(root q).2.1,w0]


theorem residualToSquare {C : ℝ} {q y M V P : ℕ} [Fact q.Prime]
    (m4 : 4≤M) (env : 0<envSize M)
    (principal : ∀Q∈fieldPrimes M,∀t : ℕ×ZMod q,
      |sourcePrincipalValue q y M V P Q t-
        OriginalSmoothRationalGrid.reference Q q (pooledNumerators q y M V P) (childDenominators V)|≤
          sourceAllowance C q M V P Q)
    (allowance : ∀Q∈fieldPrimes M,sourceAllowance C q M V P Q≤sourceReference q y M V P) :
    sourceSquareMean q y M V P≤50*(sourceReference q y M V P)^2+2*residualMean q y M V P := by
  let m := sourceReference q y M V P
  let den := envSize M*(q:ℝ)
  have dp : 0<den := mul_pos env (Nat.cast_pos.mpr (Fact.out : q.Prime).pos)
  have ct (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) :
      (sourceCount q y M V P Q t.1 t.2:ℝ)^2≤50*m^2+2*(sourceResidualValue q y M V P Q t)^2 := by
    let H := sourceResidualValue q y M V P Q t
    have base := sourceReferenceCap (q:=q) (y:=y) (V:=V) (P:=P) m4 hQ
    have diff := (abs_le.mp (principal Q hQ t)).2
    have raw : (sourceCount q y M V P Q t.1 t.2:ℝ)≤5*m+|H| := by
      have z := le_abs_self (sourceResidualValue q y M V P Q t)
      change (sourceCount q y M V P Q t.1 t.2:ℝ)-sourcePrincipalValue q y M V P Q t≤|sourceResidualValue q y M V P Q t| at z
      dsimp only [H,m]
      linarith only [z,base,diff,allowance Q hQ]
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) raw 2
    nlinarith only [sq,sq_abs H,sq_nonneg (5*m-|H|)]
  let E := ∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceResidualValue q y M V P Q t)^2
  have all : (∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceCount q y M V P Q t.1 t.2:ℝ)^2)≤
      50*m^2*den+2*E := by
    refine (sum_le_sum (fun Q hQ => sum_le_sum (fun t _ => ct Q hQ t))).trans ?_
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul,E]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right numberAdmissible
      (by positivity : (0:ℝ)≤50*m^2)) _).trans_eq (by dsimp [den];ring)
  calc
    _ ≤ (50*m^2*den+2*E)/den := div_le_div_of_nonneg_right all dp.le
    _ = _ := by change _=50*m^2+2*(E/den);field_simp [dp.ne']

theorem originalSquare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ),route j=0 → Bands N j s → ∀q : Incoming N,
    let P := lowEdge s
    letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
    sourceSquareMean q.val (y N) (M N) (V N) P≤52*(pool N q.val P)^2 := by
  obtain ⟨C,C0,principal⟩ := sourcePrincipal grh
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/5) (by norm_num : (0:ℝ)<1/5)).comp workTop
  filter_upwards [actualAllowance rh C0,MainRoutedRational.originalResidual rh,
    MainRoutedTopNormalization.actual rh,topGeometry,actualGuards,
    parentDenominatorLower rh,poolLog rh,qRanges,MainInternalSpectral.sourceWidth,
    mainRanges,workTop.eventually_ge_atTop 10000,scaleTop.eventually_ge_atTop 100000,
    timeTop.eventually_ge_atTop 1,grow.eventually_ge_atTop 32000]
    with N allow energy norm geo guards den logs root wide main Wbig scale H1 grow
  intro j s top band q P
  letI qp : Fact q.val.Prime := ⟨(incomingData q).1⟩
  obtain ⟨_,_,qY⟩ := incomingData q
  obtain ⟨_,yp,qP,qV,_,_,_,_,_,_⟩ := norm j s q.val top band qp.out.pos qY
  obtain ⟨m32,v32,env,_⟩ := den
  obtain ⟨wid,cut⟩ := geo j top
  have z := energy j s q.val band (cut.symm ▸ qY)
  rw [wid] at z
  have G := guards j s band
  have cap : (V N)^2≤M N := by have a := G.widthCap;rw [wid] at a;exact a
  let T := productEnd (M N) (V N)
  let m := pool N q.val P
  let W := workScale N
  have vp : 0<V N := (by decide : 0<32).trans_le v32
  have Tp : 0<T := by
    dsimp only [T,productEnd,numeratorEnd]
    exact Nat.mul_pos (Nat.div_pos ((by decide : 8≤32).trans (m32.trans
      (Nat.le_mul_of_pos_right _ vp))) (by decide)) vp
  have TM : T≤(M N)^2 := calc
    _ ≤ M N*V N*V N := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = M N*((V N)^2) := by ring
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left (M N) cap
  have Mu : log (M N:ℝ)≤(5/4:ℝ)*W := main.2.2.2.2.2.1
  have Wp : 0<W := by linarith only [Wbig]
  have Tl : (T.size:ℝ)≤6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M N:ℝ)^2 by exact_mod_cast TM)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,Mu,Wbig]
  have poly : 4224*log (M N:ℝ)*(T.size:ℝ)≤32000*W^2 := by
    have t := mul_le_mul Mu Tl (Nat.cast_nonneg _) (by positivity : 0≤(5/4:ℝ)*W)
    nlinarith only [t,sq_nonneg W]
  have eg : 32000*W^2≤exp (W/5) := by
    change 32000≤exp ((1/5:ℝ)*W)/W^(2:ℝ) at grow
    rw [rpow_two] at grow
    have o := (le_div_iff₀ (sq_pos_of_pos Wp)).mp grow
    simpa only [div_eq_mul_inv,one_mul,mul_comm W] using o
  obtain ⟨m0,mLog⟩ := logs j s top band q
  have wh : 100000*H N≤W := mul_le_mul_of_nonneg_right scale (by linarith only [H1])
  have mFloor : exp (W/5)≤m := by
    apply (log_le_log_iff (exp_pos _) m0).mp
    rw [log_exp]
    linarith only [mLog,wh,wide,(root q).2.1,Wp,H1]
  have small : residualMean q.val (y N) (M N) (V N) P≤m^2 := by
    change residualMean q.val (y N) (M N) (V N) P≤(4224*log (M N:ℝ)*(T.size:ℝ))*m at z
    exact z.trans ((mul_le_mul_of_nonneg_right ((poly.trans eg).trans mFloor) m0.le).trans_eq (by ring))
  have pc (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (t : ℕ×ZMod q.val) :
      |sourcePrincipalValue q.val (y N) (M N) (V N) P Q t-
        OriginalSmoothRationalGrid.reference Q q.val (pooledNumerators q.val (y N) (M N) (V N) P)
          (childDenominators (V N))|≤sourceAllowance C q.val (M N) (V N) P Q := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    rw [sourcePrincipalValueEq]
    exact principal Q q.val (y N) (M N) (V N) P yp qP qV (phaseUnit q.val (M N) Q t)
  have bound := residualToSquare ((by decide : 4≤32).trans m32) env pc (allow j s top band q)
  change _≤50*m^2+2*residualMean q.val (y N) (M N) (V N) P at bound
  refine bound.trans ?_
  linarith only [small]

#print axioms MainRoutedTopBudget.originalSquare
#print axioms MainRoutedTopBudget.diagonalBudgets
#print axioms MainRoutedTopBudget.actualAllowance
#print axioms MainRoutedTopBudget.poolLog
end MainRoutedTopBudget
