module

public import FifthActiveRational
public import FifthIncomingRough

@[expose] public section

/-! Astra 6.2. Pooled source estimates throughout the actual incoming range. -/
noncomputable section
namespace FifthIncomingAllPrimes
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthIncomingPooledBudget FifthOwnRationalPopulation FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def incomingPrimes (N : ℕ) := (Ioc (2^baseBits N) (childY N)).filter Nat.Prime
abbrev Incoming (N : ℕ) := {q : ℕ // q∈incomingPrimes N}

theorem incomingData {N : ℕ} (q : Incoming N) : q.val.Prime ∧ 2^baseBits N<q.val ∧ q.val≤childY N := by
  obtain ⟨h,p⟩ := mem_filter.mp q.property
  exact ⟨p,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem baseLog : ∀ᶠ N : ℕ in atTop, H N/2≤log ((2^baseBits N:ℕ):ℝ) := by
  have time := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (lt_mem_nhds (by norm_num : (4/5:ℝ)<83/100))
  filter_upwards [time,geometry] with N time geo
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have Hp := zero_lt_one.trans_le H1
  have t : (4/5:ℝ)*(H N)≤(timeBits N:ℝ)*log 2 := by
    have cmp : (4/5:ℝ)<(timeBits N:ℝ)*log 2/H N := by simpa [timeBits,mainDegree] using time
    exact ((lt_div_iff₀ Hp).mp cmp).le
  have ceil := mul_le_mul_of_nonneg_right (Nat.le_ceil ((9614997/10000000:ℝ)*timeBits N/(83/100))) (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  change _≤(baseBits N:ℝ)*log 2
  change _≤(baseBits N:ℝ)*log 2 at ceil
  rw [div_mul_eq_mul_div,mul_assoc (9614997/10000000:ℝ)] at ceil
  nlinarith only [t,ceil,H1]

theorem activeIncoming : ∀ᶠ N : ℕ in atTop, ∀q : FifthActiveRational.Active N,
    q.val∈incomingPrimes N := by
  filter_upwards [FifthActiveRational.activeArithmetic,mainRanges,ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100) |>.2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1)),geometry] with N ar main time geo
  intro q
  obtain ⟨pr,_,hi⟩ := FifthActiveRational.activeData q
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have Hp := zero_lt_one.trans_le H1
  have T : (timeBits N:ℝ)*log 2≤H N := by
    have cmp : (timeBits N:ℝ)*log 2/H N<1 := by simpa [timeBits,mainDegree] using time
    simpa only [one_mul] using ((div_lt_iff₀ Hp).mp cmp).le
  have a := Nat.ceil_lt_add_one (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)
  change (baseBits N:ℝ)<_ at a
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have b := mul_le_mul_of_nonneg_right a.le l2.le
  have v : log ((2^baseBits N:ℕ):ℝ)≤3*H N := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_assoc (9614997/10000000:ℝ)] at b
    nlinarith only [b,T,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have r : log ((2^baseBits N:ℕ):ℝ)<log (y N:ℝ) := by
    have u : 1000*H N≤log (y N:ℝ) := main.2.2.2.2.2.2.1
    linarith only [u,v,H1]
  have g : (2^baseBits N:ℕ)<y N := by
    exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp r
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨g.trans (ar q).1,hi⟩,pr⟩

theorem topComparator : ∀ᶠ N : ℕ in atTop,∀q : Incoming N,
    ∃t : FifthChildRationalPopulation.Octave N, q.val≤t.val ∧ y N<t.val ∧ (q.val≤y N → 2*q.val≤t.val) := by
  filter_upwards [FifthActiveRational.topExists,FifthChildRationalPopulation.arithmetic,
    rootLogBounds,mainRanges,scaleTop.eventually_ge_atTop 200000,geometry] with N top ar logs ranges scale geo
  intro q
  obtain ⟨pr,_,up⟩ := incomingData q
  have h : (y N:ℝ)>0 := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have Wbig : 200000*H N≤workScale N := mul_le_mul_of_nonneg_right scale (zero_le_one.trans H1)
  have small (t : FifthChildRationalPopulation.Octave N) : 2*y N≤t.val := by
    have r := (logs t).1
    have v : log (2*(y N:ℝ))≤log (t.val:ℝ) := by
      rw [log_mul (by norm_num) h.ne']
      have b : log (y N:ℝ)≤1100*H N := ranges.2.2.2.2.2.2.2
      linarith only [r,b,Wbig,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (log_le_log_iff (mul_pos (by norm_num) h) (Nat.cast_pos.mpr (FifthChildRationalPopulation.octData t).1.pos)).mp v
  by_cases wide : childY N/2<q.val
  · let t : FifthChildRationalPopulation.Octave N := ⟨q.val,mem_filter.mpr ⟨mem_Ioc.mpr ⟨wide,up⟩,pr⟩⟩
    exact ⟨t,le_rfl,(ar t).cutoffGuard,fun b => (Nat.mul_le_mul_left _ b).trans (small t)⟩
  · obtain ⟨t⟩ := top
    have tl := (FifthChildRationalPopulation.octData t).2.1
    exact ⟨t,by omega,(ar t).cutoffGuard,fun b => (Nat.mul_le_mul_left _ b).trans (small t)⟩

theorem sourceDensitySharp (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p≤sourceUpper N →
    (cofactorTop N p:ℝ)*exp (-H N/100)/8≤(nums (y N) (M N) (V N) p).card := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp ((PhysicalSmoothDensity.fromRH rh).and (numeratorFromRH rh))
  filter_upwards [actualRanges,mainRanges,geometry,scaleTop.eventually_ge_atTop (max 4400 (4096*u0)),
    lamTop.eventually_ge_atTop 530,timeTop.eventually_ge_atTop 1] with N shapes main g scaleBig lamBig H1
  intro p pp bound
  obtain ⟨_,_,e64,_,Xp,_,_,Xhi,ul,uh,uy,yu,eq,_,_⟩ := shapes p pp bound
  let u := cofactorIndex N p
  let x := rootScale N
  let X := (cofactorTop N p:ℝ)
  have big : (4400:ℝ)≤x := (le_max_left _ _).trans scaleBig
  have up : 0<u := by linarith only [big,ul]
  have large : u0≤u := by linarith only [ul,(le_max_right _ _).trans scaleBig]
  have xl : 0<X := Nat.cast_pos.mpr Xp
  have Ylo : 1000*H N≤log (y N:ℝ) := main.2.2.2.2.2.2.1
  have uEq : u*log (y N:ℝ)=log X := by
    have hp : 0<log (y N:ℝ) := by linarith only [Ylo,H1]
    dsimp only [u,cofactorIndex]
    exact div_mul_cancel₀ _ hp.ne'
  have index : 500*u*H N≤x*H N := by
    have a := mul_le_mul_of_nonneg_left Ylo up.le
    rw [uEq] at a
    have b := a.trans Xhi
    change _≤2*(x*H N) at b
    nlinarith only [b]
  have hu : 500*u≤x := le_of_mul_le_mul_right index (zero_lt_one.trans_le H1)
  have Lpos : 0<TiltedPrimeBand.L u := log_pos (by change (1:ℝ)<8*u;linarith only [big,ul])
  have w8 : 8≤workScale N := by
    have v := mul_le_mul_of_nonneg_left H1 ((by norm_num : (0:ℝ)≤4400).trans big)
    change x*1≤workScale N at v
    linarith only [big,v]
  have uLog : 8*u≤log (N:ℝ) := by
    rw [←rootIdentity g.1 g.2.1]
    have a := mul_le_mul_of_nonneg_left w8 ((by norm_num : (0:ℝ)≤4400).trans big)
    change x*8≤_ at a
    linarith only [a,show u≤x from uh]
  have l : TiltedPrimeBand.L u≤lam N := log_le_log (mul_pos (by norm_num) up) uLog
  have l' : log u≤lam N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have LL : log (TiltedPrimeBand.L u)≤lam N := by
    have h := log_le_sub_one_of_pos Lpos
    linarith only [h,l]
  have hh : 500*(u*lam N)≤H N := by
    have h := mul_le_mul_of_nonneg_right hu (zero_le_one.trans g.2.1)
    rwa [mul_assoc] at h
  have first := mul_le_mul_of_nonneg_left l' up.le
  have second := mul_le_mul_of_nonneg_left LL up.le
  have third := mul_le_mul_of_nonneg_left lamBig up.le
  have h := (valid u large).1 (rationalBits N) e64 uy yu
  change |log (SmoothRatios.Ψ (y N) (exp (u*log (y N:ℝ)))/exp (u*log (y N:ℝ)))+u*log u|≤
    u*(530+log (TiltedPrimeBand.L u)) at h
  have ex : X=exp (u*log (y N:ℝ)) := eq
  rw [←ex] at h
  have lower : -H N/100≤log (SmoothRatios.Ψ (y N) X/X) := by
    rw [mul_add] at h
    linarith only [(abs_le.mp h).1,first,second,third,hh,H1]
  have rho := (le_log_iff_exp_le (div_pos (SmoothRatios.positive (Nat.one_le_cast.mpr Xp)) xl)).mp lower
  have cnt := ((valid u large).2 (rationalBits N) (M N) (V N) p e64 uy yu eq).1
  exact (div_le_div_of_nonneg_right (by simpa only [X,y,M,V,cofactorTop,rationalCutoff,mul_comm] using (le_div_iff₀ xl).mp rho)
    (by norm_num : (0:ℝ)≤8)).trans cnt

theorem tagDeletion {q y M V p : ℕ} (qp : q.Prime) (pp : p.Prime) :
    (nums y M V p).card≤(tagNumerators q y M V p).card+tops M V p/q := by
  let A := nums y M V p
  let B := A.filter (fun n => q∣n)
  have good : A.filter (fun n => ¬q∣n)=tagNumerators q y M V p := by
    ext n
    simp only [A,nums,tagNumerators,SmoothDenominatorMarginal.numerators,mem_filter,Nat.coprime_one_right,and_true]
    exact ⟨fun ⟨⟨h,sm,_⟩,d⟩ => ⟨h,sm,(qp.coprime_iff_not_dvd.mpr d).symm⟩,
      fun ⟨h,sm,c⟩ => ⟨⟨h,sm,by simp⟩,qp.coprime_iff_not_dvd.mp c.symm⟩⟩
  have cover : B⊆(Icc 1 (tops M V p/q)).image (fun n => q*n) := by
    intro n hn
    obtain ⟨inA,hd⟩ := mem_filter.mp hn
    obtain ⟨pos,_,_,_,_⟩ := tagData pp.pos inA
    have eq : (n/q)*q=n := Nat.div_mul_cancel hd
    have j_pos : 0<n/q := by
      by_contra! no
      have z : n/q=0 := Nat.eq_zero_of_le_zero no
      rw [z,zero_mul] at eq
      omega
    have upper' : n≤tops M V p := (mem_Ioc.mp (mem_filter.mp inA).1).2
    exact mem_image.mpr ⟨n/q,mem_Icc.mpr ⟨j_pos,Nat.div_le_div_right upper'⟩,by rw [mul_comm,eq]⟩
  have bad := (card_le_card cover).trans card_image_le
  have cap : B.card≤tops M V p/q := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using bad
  have split := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun n => q∣n)
  rw [good] at split
  exact split.symm.trans_le (by simpa only [B,Nat.add_comm] using Nat.add_le_add_right cap (tagNumerators q y M V p).card)

theorem tagHalf (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀q : Incoming N, ∀P p : ℕ,PrintedOctave N P → p∈sourcePrimes P →
      ((nums (y N) (M N) (V N) p).card:ℝ)/2≤(tagNumerators q.val (y N) (M N) (V N) p).card := by
  filter_upwards [sourceDensitySharp rh,baseLog,actualWindowCap,timeTop.eventually_ge_atTop 1024] with N density bLow cap Hbig
  intro q P p band hp
  have ⟨qp,base,_⟩ := incomingData q
  have pp := (sourcePrimeData hp).1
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
  have low := density p pp (cap p (printedTag band hp))
  linarith only [b,box,small,low]

private theorem poolByTag {N q P : ℕ} (qp : 0<q) (mp : 0<M N) (yp : y N≤P) :
    (q:ℝ)*pool N q P=∑p∈sourcePrimes P,
      ((tagNumerators q (y N) (M N) (V N) p).card:ℝ)*(dens (V N)).card/(M N:ℝ) := by
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  have M0 : (M N:ℝ)≠0 := Nat.cast_ne_zero.mpr mp.ne'
  unfold pool sourceReference
  rw [pooledCard yp,Nat.cast_sum]
  calc
    _ = (∑p∈sourcePrimes P,((tagNumerators q (y N) (M N) (V N) p).card:ℝ))*(dens (V N)).card/(M N:ℝ) := by
      unfold FifthOwnRationalPopulation.dens
      field_simp [q0,M0]
    _ = _ := by simp only [sum_mul,sum_div]

theorem poolCompare (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ),PrintedOctave N P → ∀q : Incoming N,
    ∃t : FifthChildRationalPopulation.Octave N, q.val≤t.val ∧
      ((t.val:ℝ)*pool N t.val P)/2≤(q.val:ℝ)*pool N q.val P ∧
      0<pool N t.val P ∧ pool N t.val P≤pool N q.val P := by
  filter_upwards [topComparator,tagHalf rh,poolLog rh,printedOctaveGuards,parentDenominatorLower rh] with N top half logs band den
  intro P printed q
  obtain ⟨t,qle,yt,small⟩ := top q
  have qp := (incomingData q).1
  have tp := (FifthChildRationalPopulation.octData t).1
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have m_t := (logs P printed t).1
  have m0 : 0<M N := (by decide : 0<32).trans_le den.1
  have yp := (band P printed).1
  have all (p : ℕ) (hp : p∈sourcePrimes P) : actualReference N p/2≤
      ((tagNumerators q.val (y N) (M N) (V N) p).card:ℝ)*(dens (V N)).card/(M N:ℝ) := by
    have t := half q P p printed hp
    have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg ((dens (V N)).card))) (Nat.cast_nonneg (M N))
    refine le_trans ?_ z
    change (((nums (y N) (M N) (V N) p).card:ℝ)*(dens (V N)).card/(M N:ℝ))/2≤_
    apply le_of_eq
    ring
  have cmp : ((t.val:ℝ)*pool N t.val P)/2≤(q.val:ℝ)*pool N q.val P := by
    rw [poolSum tp yt yp m0,poolByTag qp.pos m0 yp,sum_div]
    exact sum_le_sum all
  refine ⟨t,qle,cmp,m_t,?_⟩
  by_cases yq : y N<q.val
  · have eq : (q.val:ℝ)*pool N q.val P=(t.val:ℝ)*pool N t.val P := by rw [poolSum qp yq yp m0,poolSum tp yt yp m0]
    have z : (q.val:ℝ)≤t.val := Nat.cast_le.mpr qle
    exact le_of_mul_le_mul_left (((mul_le_mul_of_nonneg_right z m_t.le).trans_eq eq.symm)) q0
  · have z : 2*(q.val:ℝ)≤t.val := by exact_mod_cast small (le_of_not_gt yq)
    have d : (q.val:ℝ)≤(t.val:ℝ)/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm] using z)
    have e := mul_le_mul_of_nonneg_right d m_t.le
    rw [div_mul_eq_mul_div] at e
    exact le_of_mul_le_mul_left (e.trans cmp) q0

private theorem scaledCellAllowance {C : ℝ} (C0 : 0≤C) {q t Q L X : ℕ}
    (qpos : 0<q) (qt : q≤t) (B : Finset ℕ) :
    (q:ℝ)*OriginalSmoothRationalGrid.allowance C Q q X L B≤
      (t:ℝ)*OriginalSmoothRationalGrid.allowance C Q t X L B := by
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr qpos
  have tp : 0<(t:ℝ) := Nat.cast_pos.mpr (qpos.trans_le qt)
  have comp : (q:ℝ)≤t := Nat.cast_le.mpr qt
  let F (z : ℕ) : ℝ := 2*(C*(z:ℝ)^SmoothPrefixTransfer.loss)*(X:ℝ)^(1/2+SmoothPrefixTransfer.loss)
  let S (z : ℕ) : ℝ := sqrt ((B.card:ℝ)*(1+(L:ℝ)/z))
  have bp : 0≤(B.card:ℝ) := Nat.cast_nonneg _
  have lp : 0≤(L:ℝ) := Nat.cast_nonneg _
  have x0 : 0≤(X:ℝ)^(1/2+SmoothPrefixTransfer.loss) := rpow_nonneg (Nat.cast_nonneg X) _
  have fd : F q≤F t := by
    have loss0 : 0≤SmoothPrefixTransfer.loss := by norm_num [SmoothPrefixTransfer.loss]
    have b := mul_le_mul_of_nonneg_left (rpow_le_rpow qp.le comp loss0) C0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2)) x0
  have f0 : 0≤F t := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg C0 (rpow_nonneg tp.le _))) x0
  have form (a : ℕ) (ap : 0<(a:ℝ)) : (a:ℝ)*S a=sqrt ((B.card:ℝ)*((a:ℝ)^2+(L:ℝ)*a)) := by
    have eq : (B.card:ℝ)*((a:ℝ)^2+(L:ℝ)*a)=(a:ℝ)^2*((B.card:ℝ)*(1+(L:ℝ)/a)) := by
      field_simp [ap.ne']
    rw [eq,sqrt_mul (sq_nonneg (a:ℝ)),sqrt_sq_eq_abs,abs_of_pos ap]
  have sd : (q:ℝ)*S q≤(t:ℝ)*S t := by
    rw [form q qp,form t tp]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ qp.le comp 2)
      (mul_le_mul_of_nonneg_left comp lp)) bp)
  have body (a : ℕ) : (a:ℝ)*OriginalSmoothRationalGrid.allowance C Q a X L B=
      F a*((a:ℝ)*S a)/(Q.totient:ℝ) := by unfold OriginalSmoothRationalGrid.allowance; dsimp only [F,S]; ring
  rw [body q,body t]
  exact div_le_div_of_nonneg_right (mul_le_mul fd sd (mul_nonneg qp.le (sqrt_nonneg _)) f0) (Nat.cast_nonneg _)

theorem scaledAllowance {C : ℝ} (C0 : 0≤C) {q t M V P Q : ℕ} (qp : 0<q) (qt : q≤t) :
    (q:ℝ)*sourceAllowance C q M V P Q≤(t:ℝ)*sourceAllowance C t M V P Q := by
  simp only [sourceAllowance,mul_sum]
  exact sum_le_sum (fun _ _ => scaledCellAllowance C0 qp qt _)

theorem scaleConstant (C a : ℝ) (q M V P Q : ℕ) :
    sourceAllowance (a*C) q M V P Q=a*sourceAllowance C q M V P Q := by
  unfold sourceAllowance
  rw [mul_sum]
  exact sum_congr rfl (fun p _ => by unfold OriginalSmoothRationalGrid.allowance;ring)

private theorem residualFactor {N q P : ℕ} (qp : 0<q) (mp : 0<M N) (env : 0<envSize (M N))
    (ql : 0<3*M N/4) :
    sourceResidualPrice q (y N) (M N) (V N) P/(((3*M N/4:ℕ):ℝ)*envSize (M N)*q)=
      ((M N:ℝ)^2+4*Real.pi*((productEnd (M N) (V N):ℝ)+1))*
        ((productEnd (M N) (V N)).size:ℝ)*(M N:ℝ)/(((3*M N/4:ℕ):ℝ)*envSize (M N))*pool N q P := by
  unfold sourceResidualPrice pool sourceReference
  dsimp only
  field_simp [Nat.cast_ne_zero.mpr qp.ne',Nat.cast_ne_zero.mpr mp.ne',Nat.cast_ne_zero.mpr ql.ne',env.ne']

theorem wideBudgets (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ),PrintedOctave N P → ∀q : Incoming N,
    0<pool N q.val P ∧
    (∀Q∈fieldPrimes (M N),sourceAllowance C q.val (M N) (V N) P Q≤pool N q.val P) ∧
    sourceResidualPrice q.val (y N) (M N) (V N) P/(((3*M N/4:ℕ):ℝ)*envSize (M N)*q.val)≤(pool N q.val P)^2 ∧
    (q.val:ℝ)≤pool N q.val P*(incomingDensity N q.val)^2 ∧
    (q.val:ℝ)*exp (-((N.size:ℝ)^10))≤(incomingDensity N q.val)^2 := by
  filter_upwards [poolCompare rh,actualAllowance rh (show 0≤2*C from mul_nonneg (by norm_num) C0),
    residualBudget rh,parentDenominatorLower rh,poolLog rh,incomingDensityFloor rh,widthLogGap,rootLogBounds,
    geometry,scaleTop.eventually_ge_atTop 100000,InputDegreeScale.sizeTop.eventually_ge_atTop 4097,
    eventually_gt_atTop (0:ℕ),timeTop.eventually_ge_atTop 1]
    with N compare allow residual den logs floor gap qlogs geo root jlarge np H1
  intro P printed q
  obtain ⟨t,qt,comp,tpos,mono⟩ := compare P printed q
  obtain ⟨m32,_,env,_⟩ := den
  obtain ⟨qp,_,up⟩ := incomingData q
  have tp := (FifthChildRationalPopulation.octData t).1
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have t0 : 0<(t.val:ℝ) := Nat.cast_pos.mpr tp.pos
  have mp : 0<M N := (by decide : 0<32).trans_le m32
  have ql : 0<3*M N/4 := by omega
  have pos := tpos.trans_le mono
  refine ⟨pos,?_,?_,?_,?_⟩
  · intro Q hQ
    have tC := allow P printed t Q hQ
    rw [scaleConstant] at tC
    have tt := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm] using tC)
    have tt' : (t.val:ℝ)*sourceAllowance C t.val (M N) (V N) P Q≤((t.val:ℝ)*pool N t.val P)/2 :=
      (mul_le_mul_of_nonneg_left tt t0.le).trans_eq (by ring)
    have qC := (scaledAllowance C0 qp.pos qt (M:=M N) (V:=V N) (P:=P) (Q:=Q)).trans tt'
    exact le_of_mul_le_mul_left (qC.trans comp) q0
  · let F := ((M N:ℝ)^2+4*Real.pi*((productEnd (M N) (V N):ℝ)+1))*
        ((productEnd (M N) (V N)).size:ℝ)*(M N:ℝ)/(((3*M N/4:ℕ):ℝ)*envSize (M N))
    have b := residual P printed t
    rw [residualFactor tp.pos mp env ql] at b
    change F*pool N t.val P≤(pool N t.val P)^2 at b
    have a : F*pool N t.val P≤pool N t.val P*pool N t.val P := by simpa only [pow_two] using b
    rw [residualFactor qp.pos mp env ql]
    change F*pool N q.val P ≤ (pool N q.val P)^2
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right ((le_of_mul_le_mul_right a tpos).trans mono) pos.le
  · have lc := log_le_log (exp_pos _) (floor q.val qp.pos up)
    rw [log_exp] at lc
    have c0 := (exp_pos _).trans_le (floor q.val qp.pos up)
    have ln := log_le_log (half_pos (mul_pos t0 tpos)) comp
    rw [log_div (mul_ne_zero t0.ne' tpos.ne') (by norm_num),log_mul t0.ne' tpos.ne',log_mul q0.ne' pos.ne'] at ln
    have qlog := log_le_log q0 (Nat.cast_le.mpr qt)
    have WH : 100000*H N≤workScale N := mul_le_mul_of_nonneg_right root (zero_le_one.trans H1)
    apply (log_le_log_iff q0 (mul_pos pos (sq_pos_of_pos c0))).mp
    rw [log_mul pos.ne' (pow_ne_zero _ c0.ne'),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [lc,ln,qlog,(logs P printed t).2,gap t,WH,H1,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · have lc := log_le_log (exp_pos _) (floor q.val qp.pos up)
    rw [log_exp] at lc
    have c0 := (exp_pos _).trans_le (floor q.val qp.pos up)
    have WH : 100000*H N≤workScale N := mul_le_mul_of_nonneg_right root (zero_le_one.trans H1)
    have w0 : 0<workScale N := by linarith only [WH,H1]
    have WN : workScale N≤log (N:ℝ) := by
      rw [←rootIdentity geo.1 geo.2.1]
      exact le_mul_of_one_le_left w0.le ((by norm_num : (1:ℝ)≤100000).trans root)
    have HN : H N≤log (N:ℝ) := by linarith only [WH,H1,WN]
    have nlog := log_le_log (Nat.cast_pos.mpr np : (0:ℝ)<N)
      (by exact_mod_cast (Nat.lt_size_self N).le : (N:ℝ)≤2^N.size)
    rw [log_pow] at nlog
    have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have jlog := nlog.trans ((mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)).trans_eq (mul_one _))
    have j : (4097:ℝ)≤N.size := by exact_mod_cast jlarge
    have j1 : (1:ℝ)≤N.size := (by norm_num : (1:ℝ)≤4097).trans j
    have price : 4097*(N.size:ℝ)≤(N.size:ℝ)^10 :=
      (mul_le_mul_of_nonneg_right j (Nat.cast_nonneg _)).trans
        (by rw [←sq]; exact pow_le_pow_right₀ j1 (by decide : (2:ℕ)≤10))
    have qlog := (log_le_log q0 (Nat.cast_le.mpr qt)).trans (qlogs t).2
    apply (log_le_log_iff (mul_pos q0 (exp_pos _)) (sq_pos_of_pos c0)).mp
    rw [log_mul q0.ne' (exp_pos _).ne',log_exp,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [lc,price,HN,jlog,WN,qlog,w0]

theorem incomingRootGuard : ∀ᶠ N : ℕ in atTop, ∀q : Incoming N,
    2<q.val ∧ q.val≤ShortScorePhysicalWidth.sigma N ∧ (q.val:ℝ)≤exp ((N.size:ℝ)^2) := by
  filter_upwards [baseLog,timeTop.eventually_ge_atTop 1024,FifthChildRootLaw.width] with N bLow Hbig widths
  intro q
  have ⟨qp,base,up⟩ := incomingData q
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have logq := bLow.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr base.le))
  have two : (2:ℝ)<q.val := (log_lt_log_iff (by norm_num) q0).mp
    (by linarith only [logq,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  obtain ⟨wide,_,small⟩ := widths q.val qp.pos up
  have h := (le_div_iff₀ q0).mp wide
  have wide' : (q.val:ℝ)≤ShortScorePhysicalWidth.sigma N := by linarith only [h,q0]
  exact ⟨by exact_mod_cast two,Nat.cast_le.mp wide',small⟩

theorem actualEnergy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (P n : ℕ),PrintedOctave N P → n+2=mainDegree N →
    (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀q : Incoming N,∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀ (base : BaseFamily N n (M N) F)
      (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      (by letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
          exact sourceCoefficientEnergy (originalSampler N large sp)
            q.val (y N) (childY N) (M N) (V N) P base.form
            (fun Q r s => sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) (keep Q r s))≤
              (66+624*(N.size:ℝ)^30760)*((D N)^(194:ℝ)/(q.val:ℝ))^2) := by
  obtain ⟨C,C0,weighted⟩ := fifthWeightedCountOfUnits rh grh
  filter_upwards [weighted,wideBudgets rh C0,normalize rh,firstOctaveUnderParent,parentDenominatorLower rh,
    printedOctaveGuards,incomingRootGuard,FifthIncomingRough.pointUnit rh] with N weighted wide norm yV den bounds guard units
  intro P n printed degree rough q F monic irr fd base large sp keep
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have ⟨m32,_,env,_⟩ := den
  have ⟨yp,vp,pM,hn⟩ := bounds P printed
  have ⟨pr,_,qy⟩ := incomingData q
  have qv := qy.trans yV
  have ⟨a0,c0,each,budget⟩ := norm P q.val printed pr.pos qy (qv.trans (Nat.div_le_self _ _)) hn
  have ⟨pos,al,res,diag,finite⟩ := wide P printed q
  have τ0 (p : ℕ) (hp : p∈sourcePrimes P) := (each p hp).1
  have τcap (p : ℕ) (hp : p∈sourcePrimes P) := (each p hp).2
  let w := fun Q r s => sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)
  have wBound (Q : ℕ) (_ : Q∈fieldPrimes (M N)) (r : ℕ) (_ : r∈offsets (M N))
      (s : ZMod q.val) (v : ℕ×ℕ) (hv : v∈sourcePoints q.val (y N) (M N) (V N) P Q r s)
      (xs : List (Option ℤ)) : 0≤w Q r s v xs ∧ w Q r s v xs≤capWeight N P hn := by
    with_reducible
      exact @sourceWeightCap q.val (y N) (M N) (V N) P Q r yp (capWeight N P hn) a0 (threshold N) τ0 τcap (keep Q r s) s v hv xs
  have eqM : ShortScorePhysicalWidth.fieldM N=M N := rfl
  rw [eqM] at weighted
  have unitq (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) (s : ZMod q.val)
      (v : ℕ×ℕ) (hv : v∈sourcePoints q.val (y N) (M N) (V N) P Q r s) :
      IsCoprime (FieldIncidences.evaluation (base.form Q r) v) (FifthSourceUnit.step Q r v) := by
    with_reducible exact units q.val P n Q r F base printed rough monic irr fd hQ hr s v hv
  exact weighted n q.val (y N) P degree ((by decide : 4≤32).trans m32) env yp vp pM
    (guard q).1 qv al pos res diag finite F monic irr fd base unitq (capWeight N P hn) ((D N)^(194:ℝ)) a0 c0.le budget w wBound large sp

end FifthIncomingAllPrimes

#print axioms FifthIncomingAllPrimes.actualEnergy
