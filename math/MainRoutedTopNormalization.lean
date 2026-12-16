module

public import MainRoutedTopOwn
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! Astra 6.2. The actual same-field incoming tag weights at the two
top-source windows, with normalization by the complete dyadic band. -/
noncomputable section
namespace MainRoutedTopNormalization
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational MainRoutedTopOwn
open scoped Classical Topology BigOperators
set_option maxRecDepth 11000
set_option maxHeartbeats 2600000

theorem bandTags : ∀ᶠ N : ℕ in atTop,∀j s,Bands N j s →
    (sourcePrimes (lowEdge s)).Nonempty ∧
    ∀p∈sourcePrimes (lowEdge s), Tagged N j p ∧ p≤sourceUpper N := by
  filter_upwards [MainRoutedSchedule.actualBands,MainRoutedTopOwn.topTagCap] with N geom cap
  intro j s hs
  have g := geom j s hs
  have sp : 1≤s := by
    by_contra! h
    have z : s=0 := by omega
    have a := g.routeLow
    rw [z] at a
    simp only [Nat.zero_sub,pow_zero] at a
    exact (not_lt.mpr (Nat.succ_le_of_lt (Nat.pow_pos (by decide) : 0<childCeiling N j))) a
  let P := lowEdge s
  have Pp : 0<P := Nat.pow_pos (by decide)
  obtain ⟨p,pp,lp,up⟩ := Nat.exists_prime_lt_and_le_two_mul P Pp.ne'
  have even : 2*P=2^s := by dsimp only [P,lowEdge];rw [mul_comm,←pow_succ,Nat.sub_add_cancel sp]
  refine ⟨⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lp,up⟩,pp⟩⟩,?_⟩
  intro z hz
  obtain ⟨prime,low,high⟩ := sourcePrimeData hz
  have h : Tagged N j z := ⟨prime,s,hs,mem_Ioc.mpr ⟨low,high.trans_eq even⟩⟩
  exact ⟨h,cap j z h⟩

private theorem toleranceOne : ∀ᶠ u : ℝ in atTop,4*TiltedPrefix.tolerance u≤1/2 := by
  let K := TiltedCentralScale.errorConst+42
  filter_upwards [TiltedLimits.polylog (16*K) 12 (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (192:ℝ)] with u small large
  rw [rpow_one] at small
  have up : 0<u := by linarith only [large]
  change 4*(K*(TiltedPrimeBand.L u)^12/u+9/u+3/u)≤1/2
  rw [←add_div,←add_div,←mul_div_assoc,div_le_iff₀ up]
  have budget : 16*(K*(TiltedPrimeBand.L u)^12)≤u := by simpa only [mul_assoc] using small
  rw [show 4*(K*(TiltedPrimeBand.L u)^12+9+3)=4*(K*(TiltedPrimeBand.L u)^12)+48 by ring]
  have lin := mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ)≤1/4)
  rw [show (1/4:ℝ)*(16*(K*(TiltedPrimeBand.L u)^12))=4*(K*(TiltedPrimeBand.L u)^12) by ring] at lin
  have extra : (48:ℝ)≤(1/4)*u := by linarith only [large]
  exact (add_le_add lin extra).trans_eq (by ring)

private theorem topWithin {N P p p' : ℕ} (hp : p∈sourcePrimes P) (hp' : p'∈sourcePrimes P)
    (xp' : 1≤cofactorTop N p') :
    (cofactorTop N p:ℝ) ≤ 4*(cofactorTop N p':ℝ) := by
  obtain ⟨pr,pl,_⟩ := sourcePrimeData hp
  obtain ⟨pr',_,pu'⟩ := sourcePrimeData hp'
  let A := (M N:ℝ)*V N
  let b := A/(8*(p:ℝ))
  let b' := A/(8*(p':ℝ))
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr pr.pos
  have pp' : 0<(p':ℝ) := Nat.cast_pos.mpr pr'.pos
  have rel : (p':ℝ)≤2*(p:ℝ) := by exact_mod_cast (show p'≤2*p by omega)
  have A0 : 0≤A := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have b0 : 0≤b := div_nonneg A0 (mul_nonneg (by norm_num) pp.le)
  have bound : b≤2*b' := by
    dsimp only [b,b']
    rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos (by norm_num) pp) (mul_pos (by norm_num) pp')]
    have k := mul_le_mul_of_nonneg_left rel (mul_nonneg (by norm_num : (0:ℝ)≤8) A0)
    nlinarith only [k]
  have eq : cofactorTop N p=⌊b⌋₊ := topsFloor _ _ _ pr.pos
  have eq' : cofactorTop N p'=⌊b'⌋₊ := topsFloor _ _ _ pr'.pos
  have X1 : (1:ℝ)≤cofactorTop N p' := Nat.one_le_cast.mpr xp'
  have lower := Nat.floor_le b0
  have upper := Nat.lt_floor_add_one b'
  rw [←eq] at lower
  rw [←eq'] at upper
  linarith only [bound,lower,upper,X1]

theorem prefixCompare (rh : RiemannHypothesis) : ∀ᶠ u : ℝ in atTop,
    ∀ (e : ℕ) (X x : ℕ), 64≤e → 0<x → x≤X → (X:ℝ)≤4*(x:ℝ) →
      u≤log (2^e:ℕ) → log (2^e:ℕ)≤u^4 → (X:ℝ)=exp (u*log (2^e:ℕ)) →
      SmoothRatios.Ψ (2^e) X≤8*SmoothRatios.Ψ (2^e) x := by
  filter_upwards [PhysicalSmoothShift.ratio rh,TiltedPhysicalBand.parameters,toleranceOne,
    eventually_ge_atTop (2048:ℝ)] with u shift par err big
  intro e X x e64 xp xX close uY Yu eq
  let Y := log (2^e:ℕ)
  let J := log ((X:ℝ)/x)
  let β := SmoothRatios.saddle e (u*Y)
  have p : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have P : 0<(X:ℝ) := Nat.cast_pos.mpr (xp.trans_le xX)
  have J0 : 0≤J := log_nonneg ((one_le_div p).mpr (Nat.cast_le.mpr xX))
  have J4 : J≤log 4 := log_le_log (div_pos P p) ((div_le_iff₀ p).mpr (by simpa only using close))
  have log4Bound := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have rad : |J|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    rw [abs_of_nonneg J0]
    have a := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 5) par.2.1)
      (show 0≤Y by dsimp only [Y]; linarith only [big,uY])
    dsimp only [Y] at *
    linarith only [J4,log4Bound,uY,big,a,show (1:ℝ)*log (2^e:ℕ)=log (2^e:ℕ) by ring]
  have bb := (TiltedPhysicalPrefix.saddleAt e e64 par.1 par.2.2 uY).2.1
  change β≤1 at bb
  have lower : (1/4:ℝ)≤exp (-β*J) := by
    have t : -log 4≤ -β*J := by nlinarith only [J4,mul_le_mul_of_nonneg_right bb J0]
    have v := exp_le_exp.mpr t
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<4)] at v
    norm_num at v ⊢
    exact v
  have h := shift e J e64 uY Yu rad
  change |SmoothRatios.Ψ (2^e) (exp (u*Y-J))/(SmoothRatios.Ψ (2^e) (exp (u*Y))*exp (-β*J))-1|≤_ at h
  have s : exp (u*Y-J)=(x:ℝ) := by
    rw [exp_sub,←eq,show exp J=(X:ℝ)/x from exp_log (div_pos P p)]
    field_simp [P.ne',p.ne']
  rw [s,←eq] at h
  have Ψp : 0<SmoothRatios.Ψ (2^e) X := SmoothRatios.positive (Nat.one_le_cast.mpr (xp.trans_le xX))
  have pos := mul_pos Ψp (exp_pos (-β*J))
  have a : (1/2:ℝ)≤SmoothRatios.Ψ (2^e) x/(SmoothRatios.Ψ (2^e) X*exp (-β*J)) := by
    have b := abs_le.mp h
    linarith only [b.1,err]
  have b := (le_div_iff₀ pos).mp a
  have c := mul_le_mul_of_nonneg_left lower Ψp.le
  linarith only [b,c]

theorem individualReferences (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P p p' : ℕ), (∀l∈sourcePrimes P,l≤sourceUpper N) → p∈sourcePrimes P → p'∈sourcePrimes P →
      actualReference N p≤64*actualReference N p' := by
  obtain ⟨umin,h⟩ := eventually_atTop.mp ((prefixCompare rh).and (numeratorFromRH rh))
  filter_upwards [actualRanges,scaleTop.eventually_ge_atTop (4096*umin)] with N range big
  intro P p p' hP hp hp'
  have ap := range p (sourcePrimeData hp).1 (hP p hp)
  have ap' := range p' (sourcePrimeData hp').1 (hP p' hp')
  obtain ⟨_,_,e64,_,_,_,_,_,ul,_,uy,yu,eq,_,_⟩ := ap
  obtain ⟨_,_,_,_,xp',_,_,_,ul',_,uy',yu',eq',_,_⟩ := ap'
  have large : umin≤cofactorIndex N p := by linarith only [big,ul]
  have large' : umin≤cofactorIndex N p' := by linarith only [big,ul']
  have numerator := (h _ large).2 (rationalBits N) (M N) (V N) p e64 uy yu eq
  have numerator' := (h _ large').2 (rationalBits N) (M N) (V N) p' e64 uy' yu' eq'
  have psiBound : SmoothRatios.Ψ (y N) (cofactorTop N p)≤8*SmoothRatios.Ψ (y N) (cofactorTop N p') := by
    by_cases cmp : cofactorTop N p'≤cofactorTop N p
    · exact (h _ large).1 (rationalBits N) _ _ e64 (Nat.succ_le_iff.mp xp') cmp (topWithin hp hp' xp') uy yu eq
    · have t : (cofactorTop N p:ℝ)≤(cofactorTop N p':ℝ) := Nat.cast_le.mpr (le_of_not_ge cmp)
      have a : SmoothRatios.Ψ (y N) (cofactorTop N p)≤SmoothRatios.Ψ (y N) (cofactorTop N p') := by
        unfold SmoothRatios.Ψ
        exact Nat.cast_le.mpr (card_le_card (fun n hn =>
          Nat.mem_smoothNumbersUpTo.mpr ⟨(Nat.mem_smoothNumbersUpTo.mp hn).1.trans (Nat.floor_mono t),
            (Nat.mem_smoothNumbersUpTo.mp hn).2⟩))
      have b : 0<SmoothRatios.Ψ (y N) (cofactorTop N p') := SmoothRatios.positive (Nat.one_le_cast.mpr xp')
      linarith only [a,b]
  have bound : ((nums (y N) (M N) (V N) p).card:ℝ)≤64*(nums (y N) (M N) (V N) p').card := by
    have hi : ((nums (y N) (M N) (V N) p).card:ℝ)≤SmoothRatios.Ψ (y N) (cofactorTop N p) := numerator.2
    have lo : SmoothRatios.Ψ (y N) (cofactorTop N p')/8≤(nums (y N) (M N) (V N) p').card := numerator'.1
    linarith only [hi,lo,psiBound]
  unfold actualReference reference
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg ((dens (V N)).card)))
    (Nat.cast_nonneg (M N)) using 1
  ring

theorem normalize (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P q : ℕ), (∀l∈sourcePrimes P,l≤sourceUpper N) → 0<q → q≤childY N → q≤V N →
    ∀ (h : (sourcePrimes P).Nonempty),
    0≤capWeight N P h ∧ 0< incomingDensity N q ∧
    (∀p∈sourcePrimes P,0<threshold N p ∧ 1/((sourcePrimes P).card*threshold N p)≤capWeight N P h) ∧
    capWeight N P h*(pool N q P*incomingDensity N q)≤(D N)^(194:ℝ)/(q:ℝ) := by
  filter_upwards [individualReferences rh,densityPrice rh,fifthSourceOriginalLaw rh,actualRanges,
    Dtop.eventually_ge_atTop (64*exp 4)] with N ind densLaw own ranges large
  intro P q hP qp qy qv hn
  obtain ⟨d0,densLaw⟩ := densLaw
  obtain ⟨c0,cPrice⟩ := densLaw q qp qy qv
  have tags0 : 0<((sourcePrimes P).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have each (p : ℕ) (hp : p∈sourcePrimes P) : 0<threshold N p ∧
      1/((sourcePrimes P).card*threshold N p)≤capWeight N P hn := by
    refine ⟨mul_pos (own p (sourcePrimeData hp).1 (hP p hp)).1.positive d0,?_⟩
    unfold capWeight
    exact le_sup' (fun i => (1:ℝ)/((sourcePrimes P).card*threshold N i)) hp
  obtain ⟨p,hp,aEq⟩ := exists_mem_eq_sup' hn (fun p => (1:ℝ)/((sourcePrimes P).card*threshold N p))
  change capWeight N P hn=1/((sourcePrimes P).card*threshold N p) at aEq
  have z := (each p hp).1
  have a0 : 0≤capWeight N P hn := by rw [aEq];exact div_nonneg zero_le_one (mul_nonneg tags0.le z.le)
  refine ⟨a0,c0,each,?_⟩
  have Mp : 0<M N := by
    have x := (ranges p (sourcePrimeData hp).1 (hP p hp)).1
    exact (by decide : 0<32).trans_le x
  have total : (q:ℝ)*pool N q P≤((sourcePrimes P).card:ℝ)*(64*actualReference N p) :=
    (pooledUpper qp Mp).trans (by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun r hr => ind P r p hP hr hp))
  have D0 : 0<D N := (mul_pos (by norm_num) (exp_pos _)).trans_le large
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have top := mul_le_mul total cPrice c0.le (mul_nonneg tags0.le
    (mul_nonneg (by norm_num) (own p (sourcePrimeData hp).1 (hP p hp)).1.positive.le))
  have a := mul_le_mul_of_nonneg_left top a0
  have right : capWeight N P hn*(((sourcePrimes P).card:ℝ)*(64*actualReference N p)*(exp 4*(D N)^(193:ℝ)*d N))=
      64*exp 4*(D N)^(193:ℝ) := by
    rw [aEq]
    unfold threshold
    field_simp [tags0.ne',d0.ne',(own p (sourcePrimeData hp).1 (hP p hp)).1.positive.ne']
  rw [right] at a
  apply (le_div_iff₀ q0).mpr
  calc
    _ = capWeight N P hn*((q:ℝ)*pool N q P*incomingDensity N q) := by ring
    _ ≤ 64*exp 4*(D N)^(193:ℝ) := a
    _ ≤ (D N)^(194:ℝ) := by
      have b := mul_le_mul_of_nonneg_right large (rpow_nonneg D0.le (193:ℝ))
      rw [show (D N)*(D N)^(193:ℝ)=(D N)^(194:ℝ) by
        nth_rw 1 [←rpow_one (D N)]
        rw [←rpow_add D0]
        norm_num] at b
      exact b

theorem actual (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s q : ℕ),route j=0 → Bands N j s → 0<q → q≤childY N →
    let P := lowEdge s
    ∃ h : (sourcePrimes P).Nonempty,
      y N≤P ∧ q≤P ∧ q≤V N/2 ∧ 2*P≤3*M N/4 ∧
      0≤capWeight N P h ∧ 0< incomingDensity N q ∧
      (∀p∈sourcePrimes P,0<threshold N p) ∧
      capWeight N P h*(pool N q P*incomingDensity N q)≤(D N)^(194:ℝ)/(q:ℝ) ∧
      ∀ Q r (t : ZMod q) (v : ℕ×ℕ) (xs : List (Option ℤ))
        (keep : ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
        v∈sourcePoints q (y N) (M N) (V N) P Q r t →
        0≤FifthIncomingPublic.sourceWeight q (y N) (M N) (V N) P Q r (threshold N) keep v xs ∧
        FifthIncomingPublic.sourceWeight q (y N) (M N) (V N) P Q r (threshold N) keep v xs≤capWeight N P h := by
  filter_upwards [normalize rh,bandTags,actualGuards,topGeometry] with N norm tags guards geom
  intro j s q routeTop band qp qY P
  obtain ⟨hn,cap⟩ := tags j s band
  obtain ⟨wid,cut⟩ := geom j routeTop
  have g := guards j s band
  have qv : q≤V N/2 := qY.trans ((cut ▸ g.childUnderWidth).trans_eq (by rw [wid]))
  have qP : q≤P := qY.trans (cut ▸ g.childAboveTag).le
  have yp : y N≤P := g.tagAboveSmooth
  obtain ⟨a0,c0,each,pricing⟩ := norm P q (fun l hl => (cap l hl).2) qp qY (qv.trans (Nat.div_le_self _ _)) hn
  have τ0 (p : ℕ) (hp : p∈sourcePrimes P) := (each p hp).1
  have τcap (p : ℕ) (hp : p∈sourcePrimes P) := (each p hp).2
  refine ⟨hn,yp,qP,qv,g.upperTag,a0,c0,τ0,pricing,?_⟩
  intro Q r t v xs keep hx
  with_reducible
    exact @FifthIncomingPublic.sourceWeightCap q (y N) (M N) (V N) P Q r yp (capWeight N P hn)
      a0 (threshold N) τ0 τcap keep t v hx xs

#print axioms MainRoutedTopNormalization.actual
end MainRoutedTopNormalization
