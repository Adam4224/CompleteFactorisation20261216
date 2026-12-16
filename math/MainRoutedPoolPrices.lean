module

public import MainRoutedPooledCells
public import MainRoutedTopBudget
public import MainInternalMarked

@[expose] public section

/-! Astra 6.2. Actual cofactor deletion and rational grid margins
on the pooled bands of the printed routed sources. -/
noncomputable section
namespace MainRoutedPoolPrices
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open MainRoutedSchedule MainRoutedRational MainRoutedPooledCells
open MainRoutedOwn (divided index)
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData tagDeletion)
open RationalGridEnergy
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem cofactorFloor (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p →
    let V := sourceWidth N j
    let X := divided N j p
    (X:ℝ)*exp (-(1/1000:ℝ)*H N)≤(nums (y N) (M N) V p).card := by
  filter_upwards [MainRoutedOwn.referencePrice rh,MainRoutedOwn.ownInputs,timeTop.eventually_ge_atTop 1]
    with N price input H1
  intro j p hp V X
  let A : ℝ := (nums (y N) (M N) V p).card
  let B : ℝ := (FifthOwnRationalPopulation.dens V).card
  obtain ⟨m32,v32,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := input j p hp
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr hp.1.pos
  have Bcap : B≤V := by
    have sub : FifthOwnRationalPopulation.dens V⊆Icc 1 V := fun _ hk =>
      mem_Icc.mpr ⟨(denominatorData hk).1.pos,denominatorLe hk⟩
    have h := card_le_card sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    dsimp only [B]
    exact_mod_cast h
  have a := price j p hp
  change (V:ℝ)^2/(p:ℝ)*exp (-((419/1000000:ℝ)*H N))≤A*B/(M N:ℝ) at a
  have A0 : 0≤A := by dsimp only [A];exact Nat.cast_nonneg _
  have AB : A*B≤A*(V:ℝ) := mul_le_mul_of_nonneg_left Bcap A0
  have B' : A*B/(M N:ℝ)≤A*(V:ℝ)/(M N:ℝ) := div_le_div_of_nonneg_right AB m0.le
  have b := a.trans B'
  have c := mul_le_mul_of_nonneg_right b (div_nonneg m0.le v0.le)
  have id : ((V:ℝ)^2/(p:ℝ)*exp (-((419/1000000:ℝ)*H N)))*((M N:ℝ)/(V:ℝ))=
      ((M N:ℝ)*V/p)*exp (-((419/1000000:ℝ)*H N)) := by
    field_simp [v0.ne',p0.ne']
  have cancel : (A*(V:ℝ)/(M N:ℝ))*((M N:ℝ)/(V:ℝ))=A := by
    field_simp [m0.ne',v0.ne']
  rw [id,cancel] at c
  have x0 : (X:ℝ)≤(M N:ℝ)*V/p := by
    apply (le_div_iff₀ p0).mpr
    have v := (Nat.div_mul_le_self (M N*V) (8*p))
    change X*(8*p)≤M N*V at v
    have w : X*p≤M N*V := (Nat.mul_le_mul_left X (by omega : p≤8*p)).trans v
    exact_mod_cast w
  exact (mul_le_mul x0 (exp_le_exp.mpr (by linarith only [H1])) (exp_pos _).le
    (div_nonneg (mul_nonneg m0.le v0.le) p0.le)).trans c

theorem tagHalf (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p → ∀q : Incoming N,
      let V := sourceWidth N j
      ((nums (y N) (M N) V p).card:ℝ)/2≤(tagNumerators q.val (y N) (M N) V p).card := by
  filter_upwards [cofactorFloor rh,MainRoutedTopBudget.qRanges,timeTop.eventually_ge_atTop 4] with N floor roots Hbig
  intro j p hp q V
  let X := (divided N j p:ℝ)
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (incomingData q).1.pos
  have sizable : 2*exp ((1/1000:ℝ)*H N)≤(q.val:ℝ) :=
    (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) q0).mp (by
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
      linarith only [(roots q).1,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have red := tagDeletion (y:=y N) (M:=M N) (V:=V) (incomingData q).1 hp.1
  have b : ((nums (y N) (M N) V p).card:ℝ)≤
      ((tagNumerators q.val (y N) (M N) V p).card:ℝ)+((tops (M N) V p/q.val:ℕ):ℝ) := by exact_mod_cast red
  have box : ((tops (M N) V p/q.val:ℕ):ℝ)≤X/q.val :=
    (le_div_iff₀ q0).mpr (by dsimp only [X,divided];exact_mod_cast Nat.div_mul_le_self (tops (M N) V p) q.val)
  have small : X/(q.val:ℝ)≤X*exp (-(1/1000:ℝ)*H N)/2 := calc
    _ ≤ X/(2*exp ((1/1000:ℝ)*H N)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (exp_pos _)) sizable
    _ = _ := by rw [show -(1/1000:ℝ)*H N=-((1/1000:ℝ)*H N) by ring,exp_neg];ring
  have h : X*exp (-(1/1000:ℝ)*H N)≤(nums (y N) (M N) V p).card := floor j p hp
  linarith only [b,box,small,h]

theorem actualCaps (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,
    let V := sourceWidth N j
    let P := lowEdge s
    let J := mesh N
    (∀i,((numCell q.val (y N) J (M N) V P i).card:ℝ)≤4096*(pooledNumerators q.val (y N) (M N) V P).card/(J:ℝ)) ∧
    (∀k,((denCell J V k).card:ℝ)≤64*(childDenominators V).card/(J:ℝ)) := by
  obtain ⟨u0,cells⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  filter_upwards [MainRoutedOwn.ownInputs,MainRoutedTopNormalization.bandTags,actualGuards,tagHalf rh,
    MainRoutedOwn.widthMargins,meshRanges,scaleTop.eventually_ge_atTop (4096*u0)]
    with N input tags guard half width meshInfo large
  intro j s hs q V P J
  have J0 : 0<(J:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  obtain ⟨_,tags⟩ := tags j s hs
  have g := guard j s hs
  refine ⟨?_,fun k => denominatorCell rh (Nat.cast_pos.mp J0) (width j s hs).1 g.widthLarge
    (width j s hs).2 k⟩
  intro i
  rw [numCell_card g.tagAboveSmooth,pooledCard g.tagAboveSmooth,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro p hp
  have tp := (tags p hp).1
  obtain ⟨_,_,e64,_,xp,_,_,_,ul,uh,uy,yu,eq,_,_⟩ := input j p tp
  have big : u0≤ index N j p := by linarith only [ul,large]
  obtain ⟨ra,rb⟩ := meshInfo.2.2 (index N j p) ul uh
  have a := cells (index N j p) big (rationalBits N) J (M N) V p e64 meshInfo.1 tp.1.pos xp uy yu eq ra rb i
  have sub : cofactors q.val (y N) J (M N) V p i⊆cell (nums (y N) (M N) V p) (numeratorBin J (M N) V p) i := by
    intro k hk
    obtain ⟨kn,hi⟩ := mem_filter.mp hk
    obtain ⟨kr,sm,_⟩ := mem_filter.mp kn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨kr,sm,Nat.coprime_one_right _⟩,hi⟩
  let A : ℝ := (nums (y N) (M N) V p).card
  let B : ℝ := (tagNumerators q.val (y N) (M N) V p).card
  have h : A/2≤B := half j p tp q
  have cut : A≤2*B := calc
    A = 2*(A/2) := by ring
    _ ≤ 2*B := mul_le_mul_of_nonneg_left h (by norm_num)
  have inc : ((cofactors q.val (y N) J (M N) V p i).card:ℝ)≤
      (cell (nums (y N) (M N) V p) (numeratorBin J (M N) V p) i).card :=
    Nat.cast_le.mpr (card_le_card sub)
  change ((cofactors q.val (y N) J (M N) V p i).card:ℝ)≤4096*B/(J:ℝ)
  calc
    _ ≤ _ := inc
    _ ≤ 2048*A/(J:ℝ) := a
    _ ≤ 4096*B/(J:ℝ) := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left cut (by norm_num : (0:ℝ)≤2048)).trans_eq (by ring)) J0.le

theorem poolByTag {N q P V : ℕ} (qp : 0<q) (mp : 0<M N) (yp : y N≤P) :
    (q:ℝ)*sourceReference q (y N) (M N) V P=∑p∈sourcePrimes P,
      ((tagNumerators q (y N) (M N) V p).card:ℝ)*(FifthOwnRationalPopulation.dens V).card/(M N:ℝ) := by
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  have M0 : (M N:ℝ)≠0 := Nat.cast_ne_zero.mpr mp.ne'
  unfold sourceReference
  rw [pooledCard yp,Nat.cast_sum]
  calc
    _ = (∑p∈sourcePrimes P,((tagNumerators q (y N) (M N) V p).card:ℝ))*(FifthOwnRationalPopulation.dens V).card/(M N:ℝ) := by
      unfold FifthOwnRationalPopulation.dens
      field_simp [q0,M0]
    _ = _ := by simp only [sum_mul,sum_div]

theorem poolLog (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,
    let P := lowEdge s
    let V := sourceWidth N j
    0<sourceReference q.val (y N) (M N) V P ∧ 2*log (V:ℝ)-log (q.val:ℝ)-2*H N≤log (sourceReference q.val (y N) (M N) V P) := by
  obtain ⟨T,primeCount⟩ := eventually_atTop.mp (PhysicalParentBand.population rh grh)
  filter_upwards [MainRoutedTopNormalization.bandTags,actualGuards,MainRoutedOwn.referencePrice rh,
    tagHalf rh,mainRanges,IntegerInputScales.geometry,timeTop.eventually_ge_atTop
    (max 64 (log ((T+1:ℕ):ℝ)+1)),scaleTop.eventually_ge_atTop 4096] with
    N tags guards ref half main geo Hbig root
  intro j s band q P V
  obtain ⟨_,tag⟩ := tags j s band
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
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p0 : 0<(P:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p1 : 1≤(P:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have lp : 0<log (2*(P:ℝ)) := log_pos (by linarith only [p1])
  let E := exp (-((419/1000000:ℝ)*H N))
  let F := ((V:ℝ)^2/(2*(P:ℝ)))*E/2
  have F0 : 0≤F := div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) p0.le))
    (exp_pos _).le) (by norm_num)
  have each (p : ℕ) (hp : p∈sourcePrimes P) : F≤
      ((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(FifthOwnRationalPopulation.dens V).card/(M N:ℝ) := by
    have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr (sourcePrimeData hp).1.pos
    have h := ref j p (tag p hp).1
    have e : ((V:ℝ)^2/p)*E≤reference (y N) (M N) V p := h
    have upper : (p:ℝ)≤2*(P:ℝ) := by exact_mod_cast (sourcePrimeData hp).2.2
    have Epos : 0<E := exp_pos _
    have front : F≤((V:ℝ)^2/p)*E/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg (V:ℝ)) ppos upper) Epos.le)
      (by norm_num : (0:ℝ)≤2)
    have b := (front.trans (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ)≤2)))
    have hhalf := half j p (tag p hp).1 q
    have lift := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg ((FifthOwnRationalPopulation.dens V).card)))
      (Nat.cast_nonneg (M N))
    have eq : reference (y N) (M N) V p/2=((nums (y N) (M N) V p).card:ℝ)/2*(FifthOwnRationalPopulation.dens V).card/(M N:ℝ) := by
      unfold reference
      ring
    exact b.trans (eq.le.trans lift)
  have total : ((sourcePrimes P).card:ℝ)*F≤(q.val:ℝ)*sourceReference q.val (y N) (M N) V P := by
    rw [poolByTag qp.pos mp g.tagAboveSmooth,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum each
  have a := primeCount P Tle 1 (by decide) (by rw [Nat.cast_one,log_one]; positivity)
  have b : PhysicalParentBand.parents P 1=sourcePrimes P := by
    ext p; simp [PhysicalParentBand.parents,sourcePrimes,PrimeCharacteristic.primes]
  rw [b,Nat.cast_mul,Nat.cast_ofNat] at a
  have pay := (mul_le_mul_of_nonneg_right a F0).trans total
  have pp : 0<32*(q.val:ℝ)*log (2*(P:ℝ)) := mul_pos (mul_pos (by norm_num) q0) lp
  let L := (V:ℝ)^2*E/(32*(q.val:ℝ)*log (2*(P:ℝ)))
  have lp' : 0<L := div_pos (mul_pos (sq_pos_of_pos vp) (exp_pos _)) pp
  have cond : L≤sourceReference q.val (y N) (M N) V P := by
    apply (mul_le_mul_iff_left₀ q0).mp
    have a : L*(q.val:ℝ)=(P:ℝ)/(8*log (2*(P:ℝ)))*F := by
      dsimp only [L,F]
      field_simp [p0.ne',q0.ne',lp.ne']
      ring
    rw [a,mul_comm _ (q.val:ℝ)]
    exact pay
  have lo := log_le_log lp' cond
  have eL : log L=2*log (V:ℝ)-(419/1000000:ℝ)*H N-log 32-log (q.val:ℝ)-log (log (2*(P:ℝ))) := by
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
  have l32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  exact ⟨lp'.trans_le cond,by linarith only [lo,lP,lH,Hl,l32]⟩



theorem poolFloor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,
    q.val≤childCeiling N j →
    exp (workScale N/400)≤sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s) := by
  filter_upwards [poolLog rh grh,actualBands,scaleTop.eventually_ge_atTop 1000,timeTop.eventually_ge_atTop 1]
    with N pop geom scale Hbig
  intro j s band q hq
  have ⟨m0,lo⟩ := pop j s band q
  have a := log_le_log (Nat.cast_pos.mpr (incomingData q).1.pos) (Nat.cast_le.mpr hq)
  have b := (geom j s band).pooledVolume
  have c := mul_le_mul_of_nonneg_right scale (by linarith only [Hbig] : 0≤H N)
  change 1000*H N≤workScale N at c
  apply (log_le_log_iff (exp_pos _) m0).mp
  rw [log_exp]
  linarith only [a,b,c,lo,Hbig]

private theorem finiteTagAllowance {C : ℝ} (C0 : 0≤C) {q Q X M V : ℕ} (A : ℝ)
    (m32 : 32≤M) (v32 : 32≤V) (qp : 0<q) (hQ : Q∈fieldPrimes M)
    (b : (V:ℝ)/(8*log (V:ℝ))≤(FifthOwnRationalPopulation.dens V).card) (large : 16*log (V:ℝ)≤(q:ℝ))
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(X:ℝ)^(17/32:ℝ)≤A) :
    OriginalSmoothRationalGrid.allowance C Q q X (V+1) (FifthOwnRationalPopulation.dens V)≤A*(FifthOwnRationalPopulation.dens V).card/(M:ℝ)/(q:ℝ) := by
  let B : ℝ := (FifthOwnRationalPopulation.dens V).card
  let F := C*(q:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)
  let G := sqrt (B*(1+((V+1:ℕ):ℝ)/q))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have v1 : (1:ℝ)≤V := Nat.one_le_cast.mpr ((by decide : 1≤32).trans v32)
  have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have logv : 0<log (V:ℝ) := log_pos (by exact_mod_cast ((by decide : 1<32).trans_le v32))
  have b0 : 0<B := (div_pos v0 (mul_pos (by norm_num) logv)).trans_le b
  have b1 : 1≤B := Nat.one_le_cast.mpr (Nat.cast_pos.mp b0)
  have f0 : 0≤F := mul_nonneg (mul_nonneg C0 (rpow_nonneg q0.le _)) (rpow_nonneg (Nat.cast_nonneg _) _)
  have width : ((V+1:ℕ):ℝ)/q≤B := calc
    _ ≤ (2*(V:ℝ))/q := div_le_div_of_nonneg_right
      (by rw [Nat.cast_add,Nat.cast_one]; linarith only [v1]) q0.le
    _ = (V:ℝ)/(q/2:ℝ) := by field_simp [q0.ne'] <;> ring
    _ ≤ (V:ℝ)/(8*log (V:ℝ)) :=
      div_le_div_of_nonneg_left v0.le (mul_pos (by norm_num) logv) (by linarith only [large])
    _ ≤ B := b
  have maxG : G≤2*B := by
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) b0.le,?_⟩
    have w := mul_le_mul_of_nonneg_left (add_le_add_right width 1) b0.le
    have r := mul_le_mul_of_nonneg_left b1 b0.le
    nlinarith only [w,r,sq_nonneg B]
  have halfQ : (M:ℝ)/2≤((Q-1:ℕ):ℝ) := by
    have h := (fieldPrimeData hQ).2.1
    have c : (M:ℝ)≤2*((Q-1:ℕ):ℝ) := by exact_mod_cast (show M≤2*(Q-1) by omega)
    linarith only [c]
  have bar : 32*F*q≤A := by
    have fac : (q:ℝ)^(1/32:ℝ)*(q:ℝ)=(q:ℝ)^(33/32:ℝ) := by
      nth_rw 2 [←rpow_one (q:ℝ)]
      rw [←rpow_add q0]
      norm_num
    dsimp only [F]
    calc
      _ = 32*C*((q:ℝ)^(1/32:ℝ)*(q:ℝ))*(X:ℝ)^(17/32:ℝ) := by ring
      _ ≤ _ := by rwa [fac]
  have allow : OriginalSmoothRationalGrid.allowance C Q q X (V+1) (FifthOwnRationalPopulation.dens V)=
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
  change 2*F*(2*B)/((M:ℝ)/2)≤A*B/(M:ℝ)/(q:ℝ)
  have t : 8*F*(q:ℝ)≤A := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ)≤32) f0) q0.le).trans bar
  calc
    _ = (8*F*q)*(B/((M:ℝ)*q)) := by field_simp [m0.ne',q0.ne'] <;> ring
    _ ≤ A*(B/((M:ℝ)*q)) := mul_le_mul_of_nonneg_right t (div_nonneg b0.le (mul_nonneg m0.le q0.le))
    _ = _ := by field_simp [m0.ne',q0.ne']


theorem internalCofactorLog :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ), j.val<3 → Tagged N j p →
      (4/5:ℝ)*workScale N≤log (divided N j p:ℝ) := by
  filter_upwards [MainRoutedOwn.ownInputs,windowBounds,MainInternalPhysicalScale.bounds,mainRanges,
    workTop.eventually_ge_atTop 2000] with N data edges phy base big
  intro j p deep tag
  obtain ⟨_,v32,_,_,_,_,_,_,_,_,_,_,_,shift,_⟩ := data j p tag
  obtain ⟨s,band,hp⟩ := tag.2
  have pp := tag.1
  have frac : xfrac j≤(1/4:ℝ) := by
    fin_cases j <;> norm_num [xfrac] at deep <;> norm_num [xfrac]
  have sl := (edges j s band).2
  have sp : (s:ℝ)≤(1/4:ℝ)*(topBits N:ℝ) :=
    sl.trans (mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg _))
  have pp0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have pl := log_le_log pp0 (Nat.cast_le.mpr (mem_Ioc.mp hp).2)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at pl
  have mul := mul_le_mul_of_nonneg_right sp (log_nonneg (by norm_num : (1:ℝ)≤2))
  have logp : log (p:ℝ)≤(7/40:ℝ)*workScale N := by
    have c := mul_le_mul_of_nonneg_left phy.top (by norm_num : (0:ℝ)≤1/4)
    change 1/4*((topBits N:ℝ)*log 2)≤_ at c
    nlinarith only [pl,mul,c,big]
  have vp : 0<(sourceWidth N j:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have vl : 0≤log (sourceWidth N j:ℝ) :=
    log_nonneg (Nat.one_le_cast.mpr ((by decide : 1≤32).trans v32))
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le (data j p tag).1)
  change log ((M N:ℝ)*(sourceWidth N j:ℝ)/(8*p))-log 2≤log (divided N j p:ℝ) at shift
  rw [log_div (mul_ne_zero mp.ne' vp.ne') (mul_ne_zero (by norm_num) pp0.ne'),
    log_mul mp.ne' vp.ne',log_mul (by norm_num) pp0.ne'] at shift
  linarith only [shift,logp,vl,base.2.2.2.2.1,big,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem routedRootLarge : ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,
    16*log (sourceWidth N j:ℝ)≤(q.val:ℝ) := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/2) (by norm_num : (0:ℝ)<1/2)).comp timeTop
  filter_upwards [MainRoutedTopBudget.qRanges,mainRanges,actualBands,geometry,timeTop.eventually_ge_atTop 1,
    grow.eventually_ge_atTop 16] with N ranges main band geom big grow
  intro j s hs q
  have hp : 0<H N := by linarith only [big]
  have l := exp_le_exp.mpr (ranges q).1
  rw [exp_log (Nat.cast_pos.mpr (incomingData q).1.pos)] at l
  change (16:ℝ)≤exp ((1/2:ℝ)*H N)/(H N)^(2:ℝ) at grow
  rw [rpow_two] at grow
  have g := (le_div_iff₀ (sq_pos_of_pos hp)).mp grow
  have w : workScale N≤(H N)^2 := by
    have b : rootScale N≤H N := le_mul_of_one_le_right
      (rpow_nonneg (zero_le_one.trans geom.1) _) geom.2.1
    exact (mul_le_mul_of_nonneg_right b hp.le).trans_eq (by ring)
  have z : log (sourceWidth N j:ℝ)≤workScale N := by
    have t := mul_le_mul_of_nonneg_left main.2.1 (by norm_num : (0:ℝ)≤501/1000)
    have wp : 0≤workScale N := mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) hp.le
    have b := (band j s hs).widthSmall
    change log (sourceWidth N j:ℝ)≤(501/1000:ℝ)*((topBits N:ℝ)*log 2) at b
    linarith only [t,wp,b]
  exact (mul_le_mul_of_nonneg_left (z.trans w) (by norm_num)).trans
    (g.trans (by simpa only [div_eq_mul_inv,one_mul,mul_comm (H N)] using l))

theorem cofactorLog (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p →
      (37/50:ℝ)*workScale N≤log (divided N j p:ℝ) := by
  filter_upwards [internalCofactorLog,MainRoutedTopBudget.cofactors rh,MainRoutedTopOwn.topTagCap,
    MainRoutedTopOwn.topGeometry,workTop.eventually_ge_atTop 0] with N internal top tag width pos
  intro j p known
  by_cases early : j.val<3
  · linarith only [internal j p early known,pos]
  have atTop : route j=0 := by fin_cases j <;> norm_num [route] at early <;> norm_num [route]
  have same : divided N j p=FifthOwnRationalPopulation.cofactorTop N p := by
    unfold divided;rw [(width j atTop).1];rfl
  rw [same]
  exact (top p known.1 (tag j p known)).2.1

theorem allowanceAll (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ), Bands N j s → ∀q : Incoming N,
      let V := sourceWidth N j
      let P := lowEdge s
      ∀Q∈fieldPrimes (M N),sourceAllowance C q.val (M N) V P Q≤
        sourceReference q.val (y N) (M N) V P/(mesh N:ℝ)^2 := by
  let K := max (64*C) 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [cofactorFloor rh,tagHalf rh,cofactorLog rh,MainRoutedTopBudget.qRanges,
    MainRoutedTopNormalization.bandTags,actualGuards,MainRoutedOwn.widthMargins,meshRanges,routedRootLarge,MainRoutedOwn.ownInputs,
    scaleTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 1,
    workTop.eventually_ge_atTop (1000*log K)]
    with N floor half size qRange tags guard denPrice meshInfo rootLarge own scale Hbig big
  intro j s band q V P Q hQ
  let J := (mesh N:ℝ)
  obtain ⟨_,tags⟩ := tags j s band
  have geo := guard j s band
  have qp := (incomingData q).1.pos
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp
  have H0 : 0≤H N := by linarith only [Hbig]
  have WH : 10000*H N≤workScale N := mul_le_mul_of_nonneg_right scale H0
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le geo.fieldLarge)
  have dLo := denominatorCount rh geo.widthLarge ((denPrice j s band).2.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num : (0:ℝ)<32)
      (by
        have j1 : (1:ℝ)≤J := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshInfo.1)
        change 32≤32*J
        linarith only [j1])))
  have dPrice : ∀p∈sourcePrimes P,
      OriginalSmoothRationalGrid.allowance C Q q.val (divided N j p) (V+1) (FifthOwnRationalPopulation.dens V)≤
        ((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(FifthOwnRationalPopulation.dens V).card/(M N:ℝ)/(q.val:ℝ)/J^2 := by
    intro p hp
    have tp := (tags p hp).1
    let X := (divided N j p:ℝ)
    have x0 : 0<X := Nat.cast_pos.mpr (by
      have h := (own j p tp).2.2.2.2.1
      omega)
    have lq := (qRange q).2.1
    have pX := size j p tp
    have jX := meshInfo.2.1
    change log J≤workScale N/10000 at jX
    have logPrice : log K+2*log J+(33/32:ℝ)*log (q.val:ℝ)+(17/32:ℝ)*log X+(1/1000:ℝ)*H N≤log X := by
      change (37/50:ℝ)*workScale N≤log X at pX
      linarith only [big,jX,lq,pX,WH,H0]
    have pay := exp_le_exp.mpr logPrice
    have jj : exp (2*log J)=J^2 := by
      have h : log (J^2)=2*log J := by rw [log_pow,Nat.cast_ofNat]
      rw [←h,exp_log (sq_pos_of_pos jp)]
    rw [exp_add,exp_add,exp_add,exp_add,exp_log Kp,jj,exp_log x0] at pay
    have content : 32*(C*J^2)*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ)≤
        ((tagNumerators q.val (y N) (M N) V p).card:ℝ) := by
      have a : (K*J^2*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ))*exp ((1/1000:ℝ)*H N)≤X := by
        rw [rpow_def_of_pos q0,rpow_def_of_pos x0]
        simpa only [mul_comm (log (q.val:ℝ)),mul_comm (log X)] using pay
      have pw := (le_div_iff₀ (exp_pos ((1/1000:ℝ)*H N))).mpr a
      have id : X/exp ((1/1000:ℝ)*H N)=X*exp (-(1/1000:ℝ)*H N) := by
        rw [show -(1/1000:ℝ)*H N=-((1/1000:ℝ)*H N) by ring,exp_neg,div_eq_mul_inv]
      rw [id] at pw
      have k := mul_le_mul_of_nonneg_right (le_max_left (64*C) 1)
        (mul_nonneg (mul_nonneg (sq_nonneg J) (rpow_nonneg q0.le (33/32:ℝ))) (rpow_nonneg x0.le (17/32:ℝ)))
      have f : X*exp (-(1/1000:ℝ)*H N)≤(nums (y N) (M N) V p).card := floor j p tp
      have h : ((nums (y N) (M N) V p).card:ℝ)/2≤(tagNumerators q.val (y N) (M N) V p).card := half j p tp q
      nlinarith only [pw,k,f,h]
    have z := finiteTagAllowance (X:=divided N j p) (M:=M N) (V:=V) (q:=q.val) (Q:=Q) (mul_nonneg C0 (sq_nonneg J))
      ((tagNumerators q.val (y N) (M N) V p).card:ℝ)
      geo.fieldLarge geo.widthLarge qp hQ dLo (rootLarge j s band q) content
    have eq : OriginalSmoothRationalGrid.allowance (C*J^2) Q q.val (divided N j p) (V+1) (FifthOwnRationalPopulation.dens V)=
        J^2*OriginalSmoothRationalGrid.allowance C Q q.val (divided N j p) (V+1) (FifthOwnRationalPopulation.dens V) := by
      unfold OriginalSmoothRationalGrid.allowance
      ring
    rw [eq,mul_comm] at z
    exact (le_div_iff₀ (sq_pos_of_pos jp)).mpr z
  unfold sourceAllowance
  apply (sum_le_sum dPrice).trans_eq
  simp_rw [←sum_div]
  have id := poolByTag (N:=N) (V:=V) qp (Nat.cast_pos.mp m0) geo.tagAboveSmooth
  rw [←sum_div] at id
  change (q.val:ℝ)*sourceReference q.val (y N) (M N) V P=
    (∑p∈sourcePrimes P,((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(FifthOwnRationalPopulation.dens V).card)/(M N:ℝ) at id
  rw [←id]
  change (q.val:ℝ)*sourceReference q.val (y N) (M N) V P/q.val/J^2=_
  rw [mul_div_cancel_left₀ _ q0.ne']


theorem actualAllowance (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ), j.val<3 → Bands N j s → ∀q : Incoming N,
      let V := sourceWidth N j
      let P := lowEdge s
      ∀Q∈fieldPrimes (M N),sourceAllowance C q.val (M N) V P Q≤
        sourceReference q.val (y N) (M N) V P/(mesh N:ℝ)^2 := by
  filter_upwards [allowanceAll rh C0] with N all
  exact fun j s _ band=>all j s band

theorem paidGrid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming N,
    q.val≤childCeiling N j →
    let V := sourceWidth N j
    let P := lowEdge s
    paidError q.val (y N) (M N) V P≤(sourceReference q.val (y N) (M N) V P)^2/(mesh N:ℝ)^2 := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/1000) (by norm_num : (0:ℝ)<1/1000)).comp workTop
  filter_upwards [poolFloor rh grh,actualGuards,mainRanges,primeMargins,meshRanges,
    workTop.eventually_ge_atTop 10000,grow.eventually_ge_atTop 32000]
    with N floor guard main prices meshInfo wBig grow
  intro j s hs q hq V P
  let W := workScale N
  let T := productEnd (M N) V
  let m := sourceReference q.val (y N) (M N) V P
  let J := (mesh N:ℝ)
  have G := guard j s hs
  have vp : 0<V := (by decide : 0<32).trans_le G.widthLarge
  have Tp : 0<T := by
    dsimp only [T,productEnd,numeratorEnd]
    exact Nat.mul_pos (Nat.div_pos ((by decide : 8≤32).trans (G.fieldLarge.trans
      (Nat.le_mul_of_pos_right _ vp))) (by decide)) vp
  have TM : T≤(M N)^2 := calc
    _ ≤ M N*V*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = M N*V^2 := by ring
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left (M N) G.widthCap
  have Mu : log (M N:ℝ)≤(5/4:ℝ)*W := main.2.2.2.2.2.1
  have Wp : 0<W := by linarith only [wBig]
  have Tl : (T.size:ℝ)≤6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M N:ℝ)^2 by exact_mod_cast TM)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,Mu,wBig]
  have poly : 4224*log (M N:ℝ)*(T.size:ℝ)≤32000*W^2 := by
    have t := mul_le_mul Mu Tl (Nat.cast_nonneg _) (by positivity : 0≤(5/4:ℝ)*W)
    nlinarith only [t,sq_nonneg W]
  have eg : 32000*W^2≤exp (W/1000) := by
    change 32000≤exp ((1/1000:ℝ)*W)/W^(2:ℝ) at grow
    rw [rpow_two] at grow
    have o := (le_div_iff₀ (sq_pos_of_pos Wp)).mp grow
    simpa only [div_eq_mul_inv,one_mul,mul_comm W] using o
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have m0 : 0<m := (exp_pos _).trans_le (floor j s hs q hq)
  have mainPrice : (4224*log (M N:ℝ)*(T.size:ℝ))*J^2≤m := by
    have Jlog := meshInfo.2.1
    change log J≤W/10000 at Jlog
    have ab : exp (W/1000)*J^2≤exp (W/400) := by
      apply (log_le_log_iff (mul_pos (exp_pos _) (sq_pos_of_pos jp)) (exp_pos _)).mp
      rw [log_mul (exp_pos _).ne' (sq_pos_of_pos jp).ne',log_pow,log_exp,log_exp,Nat.cast_ofNat]
      linarith only [Jlog,Wp]
    exact ((mul_le_mul_of_nonneg_right (poly.trans eg) (sq_nonneg J)).trans ab).trans (floor j s hs q hq)
  have E := MainRoutedRational.finiteResidual rh (q:=q.val) (y:=y N) (M:=M N) (V:=V) (P:=P)
    (incomingData q).1.pos G.fieldLarge prices.2.1 G.widthCap
  change paidError q.val (y N) (M N) V P≤(4224*log (M N:ℝ)*(T.size:ℝ))*m at E
  change _≤m^2/J^2
  apply (le_div_iff₀ (sq_pos_of_pos jp)).mpr
  have e := mul_le_mul_of_nonneg_right E (sq_nonneg J)
  refine e.trans ?_
  calc
    _ = ((4224*log (M N:ℝ)*(T.size:ℝ))*J^2)*m := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right mainPrice m0.le).trans_eq (by ring)

open FifthChildRationalGrid (markedMean markedMono markedScale)

theorem gridAll (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ), Bands N j s → ∀q : Incoming N,
    q.val≤childCeiling N j →
    let V := sourceWidth N j
    let P := lowEdge s
    let J := mesh N
    letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
    let m := sourceReference q.val (y N) (M N) V P
    markedMean q.val (M N) (fun Q r t => ∑i∈range J,∑k∈range J,(gridCount q.val (y N) J (M N) V P Q r i k t:ℝ)^2)≤
      (2*(1048577:ℝ)^2+2)*m^2/(J:ℝ)^2 ∧
    markedMean q.val (M N) (fun Q r t =>
      ((FifthChildSlopeGrid.pairSet J (sourcePoints q.val (y N) (M N) V P Q r t)).card:ℝ))≤
      (13*(2*(1048577:ℝ)^2+2))*m^2/(J:ℝ) := by
  obtain ⟨C,C0,pc⟩ := cellPrincipal grh
  filter_upwards [allowanceAll rh C0,paidGrid rh grh,actualCaps rh,actualGuards,
    FifthIncomingPooledBudget.parentDenominatorLower rh,meshRanges]
    with N allow rem caps geo den meshInfo
  intro j s band q hq V P J m
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have jp : 0<J := (by decide : 0<2).trans_le meshInfo.1
  have jr : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have g := geo j s band
  have vp : 0<V := (by decide : 0<32).trans_le g.widthLarge
  have qv := hq.trans g.childUnderWidth
  have qP := (hq.trans_lt g.childAboveTag).le
  obtain ⟨a,b⟩ := caps j s band q
  have base := cellsMoment jp g.fieldLarge vp den.2.2.1 g.tagAboveSmooth qv qP g.widthPrime g.upperTag
    (fun Q hQ i k t => by
      letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
      exact pc Q q.val (y N) J (M N) V P i k g.tagAboveSmooth qP qv (phaseUnit q.val (M N) Q t))
    (allow j s band q) (fun i _ => a i) (fun k _ => b k)
  have bound : markedMean q.val (M N) (fun Q r t => ∑i∈range J,∑k∈range J,(gridCount q.val (y N) J (M N) V P Q r i k t:ℝ)^2)≤
      (2*(1048577:ℝ)^2+2)*m^2/(J:ℝ)^2 := by
    apply base.trans
    have d : paidError q.val (y N) (M N) V P≤m^2/(J:ℝ)^2 := rem j s band q hq
    exact (add_le_add_right (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ)≤2))
      (2*(1048577:ℝ)^2*m^2/(J:ℝ)^2)).trans_eq (by ring)
  refine ⟨bound,?_⟩
  have close := markedMono q.val (M N) _ _ (fun Q hQ r hr t ht => physicalClose jp vp g.tagAboveSmooth hQ hr t ht)
  rw [markedScale] at close
  refine close.trans ((mul_le_mul_of_nonneg_left bound (by positivity : 0≤13*(J:ℝ))).trans_eq ?_)
  field_simp [jr.ne']


theorem actualGrid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ), j.val<3 → Bands N j s → ∀q : Incoming N,
    q.val≤childCeiling N j →
    let V := sourceWidth N j
    let P := lowEdge s
    let J := mesh N
    letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
    let m := sourceReference q.val (y N) (M N) V P
    markedMean q.val (M N) (fun Q r t => ∑i∈range J,∑k∈range J,(gridCount q.val (y N) J (M N) V P Q r i k t:ℝ)^2)≤
      (2*(1048577:ℝ)^2+2)*m^2/(J:ℝ)^2 ∧
    markedMean q.val (M N) (fun Q r t =>
      ((FifthChildSlopeGrid.pairSet J (sourcePoints q.val (y N) (M N) V P Q r t)).card:ℝ))≤
      (13*(2*(1048577:ℝ)^2+2))*m^2/(J:ℝ) := by
  filter_upwards [gridAll rh grh] with N all
  exact fun j s _ band=>all j s band

theorem markedCloseAll (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ), Bands N j s →
    ∀q : Incoming N,q.val≤childCeiling N j →
    ∀(n : ℕ) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
      (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let V := sourceWidth N j
    let P := lowEdge s
    let J := mesh N
    letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
    let m := sourceReference q.val (y N) (M N) V P
    FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) (M N) base
      (fun Q r t _ => ((FifthChildSlopeGrid.pairSet J (sourcePoints q.val (y N) (M N) V P Q r t)).card:ℝ))≤
      (78*(2*(1048577:ℝ)^2+2))*m^2/(J:ℝ) := by
  filter_upwards [gridAll rh grh,FifthIncomingAllPrimes.incomingRootGuard] with N grid root
  intro j s band q hq n base large sp V P J m
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have ⟨q2,wide,small⟩ := root q
  let g (Q r : ℕ) (t : ZMod q.val) : ℝ :=
    ((FifthChildSlopeGrid.pairSet J (sourcePoints q.val (y N) (M N) V P Q r t)).card:ℝ)
  have h := MainInternalMarked.weighted (FifthIncomingPublic.originalSampler N large sp)
    (M N) base q2 wide small g (fun _ _ _ _ _ _ => Nat.cast_nonneg _)
  have price : markedMean q.val (M N) g≤(13*(2*(1048577:ℝ)^2+2))*m^2/(J:ℝ) :=
    (grid j s band q hq).2
  exact h.trans ((mul_le_mul_of_nonneg_left price (by norm_num : (0:ℝ)≤6)).trans_eq (by ring))

theorem actualMarkedClose (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ), j.val<3 → Bands N j s →
    ∀q : Incoming N,q.val≤childCeiling N j →
    ∀(n : ℕ) (base : ℕ→ℕ→FieldIncidences.Form (n+2))
      (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let V := sourceWidth N j
    let P := lowEdge s
    let J := mesh N
    letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
    let m := sourceReference q.val (y N) (M N) V P
    FifthIncomingPublic.markedMean (FifthIncomingPublic.originalSampler N large sp) (M N) base
      (fun Q r t _ => ((FifthChildSlopeGrid.pairSet J (sourcePoints q.val (y N) (M N) V P Q r t)).card:ℝ))≤
      (78*(2*(1048577:ℝ)^2+2))*m^2/(J:ℝ) := by
  filter_upwards [markedCloseAll rh grh] with N all
  exact fun j s _ band=>all j s band

#print axioms MainRoutedPoolPrices.actualMarkedClose
#print axioms MainRoutedPoolPrices.actualGrid
#print axioms MainRoutedPoolPrices.actualAllowance
#print axioms MainRoutedPoolPrices.poolFloor
#print axioms MainRoutedPoolPrices.cofactorFloor
#print axioms MainRoutedPoolPrices.tagHalf
#print axioms MainRoutedPoolPrices.actualCaps
end MainRoutedPoolPrices
