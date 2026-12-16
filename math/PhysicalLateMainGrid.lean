module

public import NativeLateMainPoolPrices
public import Batteries.Tactic.OpenPrivate
import all MainRoutedPoolPrices

@[expose] public section

/-! Astra 6.2. Cell populations and almost parallel pairs over every actual complete late main band. -/
noncomputable section
namespace PhysicalLateMainGrid
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open MainRoutedSchedule (Bands Tagged)
open MainRoutedPooledCells
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule NativeLateMainOwn NativeLateMainIncoming NativeLateMainPoolPrices
open FifthIncomingNormalization (M y)
open MainRoutedPoolPrices (poolByTag)
open private finiteTagAllowance from MainRoutedPoolPrices
open RationalGridEnergy
open scoped Classical BigOperators Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 9500000

theorem actualCaps {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming k N,
    let V := sourceWidth k N j
    let P := lowEdge s
    let J := mesh N
    (∀i,((numCell q.val (y N) J (M N) V P i).card:ℝ)≤4096*(pooledNumerators q.val (y N) (M N) V P).card/(J:ℝ)) ∧
    (∀cellId,((denCell J V cellId).card:ℝ)≤64*(childDenominators V).card/(J:ℝ)) := by
  obtain ⟨u0,cells⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  filter_upwards [ownInputs late,MainRoutedTopNormalization.bandTags,actualGuards late,tagHalf late rh,
    widthMargins late,meshRanges,scaleTop.eventually_ge_atTop (4096*u0)]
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
  have big : u0≤ index k N j p := by linarith only [ul,large]
  obtain ⟨ra,rb⟩ := meshInfo.2.2 (index k N j p) ul uh
  have a := cells (index k N j p) big (rationalBits N) J (M N) V p e64 meshInfo.1 tp.1.pos xp uy yu eq ra rb i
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

theorem routedRootLarge {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming k N,
    16*log (sourceWidth k N j:ℝ)≤(q.val:ℝ) := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/2) (by norm_num : (0:ℝ)<1/2)).comp timeTop
  filter_upwards [rootLogRanges late,mainRanges,actualBands late,geometry,timeTop.eventually_ge_atTop 1,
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
  have z : log (sourceWidth k N j:ℝ)≤workScale N := by
    have t := mul_le_mul_of_nonneg_left main.2.1 (by norm_num : (0:ℝ)≤501/1000)
    have wp : 0≤workScale N := mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) hp.le
    have b := (band j s hs).widthSmall
    change log (sourceWidth k N j:ℝ)≤(501/1000:ℝ)*((topBits N:ℝ)*log 2) at b
    linarith only [t,wp,b]
  exact (mul_le_mul_of_nonneg_left (z.trans w) (by norm_num)).trans
    (g.trans (by simpa only [div_eq_mul_inv,one_mul,mul_comm (H N)] using l))

theorem allowanceAll {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ), Bands N j s → ∀q : Incoming k N,
      let V := sourceWidth k N j
      let P := lowEdge s
      ∀Q∈fieldPrimes (M N),sourceAllowance C q.val (M N) V P Q≤
        sourceReference q.val (y N) (M N) V P/(mesh N:ℝ)^2 := by
  let K := max (64*C) 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [cofactorFloor late rh,tagHalf late rh,cofactorLog late,rootLogRanges late,
    MainRoutedTopNormalization.bandTags,actualGuards late,widthMargins late,meshRanges,routedRootLarge late,ownInputs late,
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
      OriginalSmoothRationalGrid.allowance C Q q.val (divided k N j p) (V+1) (dens V)≤
        ((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(dens V).card/(M N:ℝ)/(q.val:ℝ)/J^2 := by
    intro p hp
    have tp := (tags p hp).1
    let X := (divided k N j p:ℝ)
    have x0 : 0<X := Nat.cast_pos.mpr (by
      have h := (own j p tp).2.2.2.2.1
      omega)
    have lq := (qRange q).2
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
    have z := finiteTagAllowance (X:=divided k N j p) (M:=M N) (V:=V) (q:=q.val) (Q:=Q) (mul_nonneg C0 (sq_nonneg J))
      ((tagNumerators q.val (y N) (M N) V p).card:ℝ)
      geo.fieldLarge geo.widthLarge qp hQ dLo (rootLarge j s band q) content
    have eq : OriginalSmoothRationalGrid.allowance (C*J^2) Q q.val (divided k N j p) (V+1) (dens V)=
        J^2*OriginalSmoothRationalGrid.allowance C Q q.val (divided k N j p) (V+1) (dens V) := by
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
    (∑p∈sourcePrimes P,((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(dens V).card)/(M N:ℝ) at id
  rw [←id]
  change (q.val:ℝ)*sourceReference q.val (y N) (M N) V P/q.val/J^2=_
  rw [mul_div_cancel_left₀ _ q0.ne']


open FifthChildRationalGrid (markedMean markedMono markedScale)

theorem gridAll {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s : ℕ), Bands N j s → ∀q : Incoming k N,
    q.val≤childCeiling k N j →
    let V := sourceWidth k N j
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
  filter_upwards [allowanceAll late rh C0,paidGrid late rh grh,actualCaps late rh,actualGuards late,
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



end PhysicalLateMainGrid
#print axioms PhysicalLateMainGrid.gridAll
