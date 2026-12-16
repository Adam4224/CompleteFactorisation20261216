module

public import NativeLateMainIncoming
public import MainRoutedPoolPrices

@[expose] public section

/-! Astra 6.2. Paid pooled source and grid bounds for every actual late main
route on the original rational sampling law. -/
noncomputable section
namespace NativeLateMainPoolPrices

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open MainRoutedSchedule (Bands Tagged)
open MainRoutedRational (lowEdge)
open MainRoutedPooledCells
open MainRoutedPoolPrices (poolByTag)
open NativeLateMainSchedule NativeLateMainOwn NativeLateMainIncoming
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (tagDeletion)
open RationalGridEnergy
open scoped Classical BigOperators Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

theorem cofactorFloor {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p →
    let V := sourceWidth k N j
    let X := divided k N j p
    (X:ℝ)*exp (-(1/1000:ℝ)*H N)≤(nums (y N) (M N) V p).card := by
  filter_upwards [referencePrice late rh,ownInputs late,timeTop.eventually_ge_atTop 1]
    with N price input H1
  intro j p hp V X
  let A : ℝ := (nums (y N) (M N) V p).card
  let B : ℝ := (dens V).card
  obtain ⟨m32,v32,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := input j p hp
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr hp.1.pos
  have Bcap : B≤V := by
    have sub : dens V⊆Icc 1 V := fun _ hk =>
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

theorem tagHalf {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p → ∀q : Incoming k N,
      let V := sourceWidth k N j
      ((nums (y N) (M N) V p).card:ℝ)/2≤(tagNumerators q.val (y N) (M N) V p).card := by
  filter_upwards [cofactorFloor late rh,rootLogRanges late,timeTop.eventually_ge_atTop 4] with N floor roots Hbig
  intro j p hp q V
  let X := (divided k N j p:ℝ)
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

theorem poolLog {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming k N,
    let P := lowEdge s
    let V := sourceWidth k N j
    0<sourceReference q.val (y N) (M N) V P ∧ 2*log (V:ℝ)-log (q.val:ℝ)-2*H N≤log (sourceReference q.val (y N) (M N) V P) := by
  obtain ⟨T,primeCount⟩ := eventually_atTop.mp (PhysicalParentBand.population rh grh)
  filter_upwards [MainRoutedTopNormalization.bandTags,actualGuards late,referencePrice late rh,
    tagHalf late rh,mainRanges,IntegerInputScales.geometry,timeTop.eventually_ge_atTop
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
      ((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(dens V).card/(M N:ℝ) := by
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
    have lift := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg ((dens V).card)))
      (Nat.cast_nonneg (M N))
    have eq : reference (y N) (M N) V p/2=((nums (y N) (M N) V p).card:ℝ)/2*(dens V).card/(M N:ℝ) := by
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



theorem poolFloor {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming k N,
    q.val≤childCeiling k N j →
    exp (workScale N/400)≤sourceReference q.val (y N) (M N) (sourceWidth k N j) (lowEdge s) := by
  filter_upwards [poolLog late rh grh,actualBands late,scaleTop.eventually_ge_atTop 1000,timeTop.eventually_ge_atTop 1]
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

theorem paidGrid {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming k N,
    q.val≤childCeiling k N j →
    let V := sourceWidth k N j
    let P := lowEdge s
    paidError q.val (y N) (M N) V P≤(sourceReference q.val (y N) (M N) V P)^2/(mesh N:ℝ)^2 := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/1000) (by norm_num : (0:ℝ)<1/1000)).comp workTop
  filter_upwards [poolFloor late rh grh,actualGuards late,mainRanges,primeMargins,meshRanges,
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


end NativeLateMainPoolPrices
