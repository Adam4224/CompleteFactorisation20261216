module

public import FifthIncomingPublic
public import FifthChildRationalPopulation
public import FifthOwnGlobalMoment
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! Astra 6.2. Exact source weights and their normalization on the first incoming octave. -/
noncomputable section
namespace FifthIncomingNormalization
open Finset Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open scoped BigOperators Classical Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

abbrev M := fieldHeight
abbrev V := parentV
abbrev y := rationalCutoff
abbrev d := FifthOwnGlobalMoment.commonDensity

def PrintedOctave (N P : ℕ) : Prop :=
  ∃ s : ℕ, s ∈ Icc (windowCentre N-windowRadius N) (windowCentre N+windowRadius N) ∧
    0<s ∧ P=2^(s-1)

theorem printedTag {N P p : ℕ} (h : PrintedOctave N P) (hp : p∈sourcePrimes P) :
    printedWindow N p := by
  obtain ⟨s,hs,sp,rfl⟩ := h
  obtain ⟨pr,pl,pu⟩ := sourcePrimeData hp
  have two : 2*2^(s-1)=2^s := by
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1≤s)]
  exact ⟨pr,s,hs,mem_Ioc.mpr ⟨pl,two ▸ pu⟩⟩

def threshold (N p : ℕ) : ℝ := actualReference N p*d N

/-- The unchanged relative clean test implies a loss proportional to the
deterministic reference used in the source weight. -/
theorem lossGap {N p : ℕ} {ordinary clean μ : ℝ}
    (mean : (7/16:ℝ)*threshold N p≤μ) (good : |ordinary-μ|≤μ/2)
    (cleanLow : clean<μ/4) :
    (7/64:ℝ)*threshold N p<ordinary-clean := by
  linarith only [mean,(abs_le.mp good).1,cleanLow]

theorem ordinaryLower {N p : ℕ} {count μ : ℝ}
    (mean : (7/16:ℝ)*threshold N p≤μ) (good : |count-μ|≤μ/2) :
    (7/32:ℝ)*threshold N p≤count := by
  linarith only [mean,(abs_le.mp good).1]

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

private theorem prefixCompare (rh : RiemannHypothesis) : ∀ᶠ u : ℝ in atTop,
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
    ∀ (P p p' : ℕ), PrintedOctave N P → p∈sourcePrimes P → p'∈sourcePrimes P →
      actualReference N p≤64*actualReference N p' := by
  obtain ⟨umin,h⟩ := eventually_atTop.mp ((prefixCompare rh).and (numeratorFromRH rh))
  filter_upwards [actualWindowCap,actualRanges,scaleTop.eventually_ge_atTop (4096*umin)] with N cap range big
  intro P p p' hP hp hp'
  have ap := range p (sourcePrimeData hp).1 (cap p (printedTag hP hp))
  have ap' := range p' (sourcePrimeData hp').1 (cap p' (printedTag hP hp'))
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

def incomingDensity (N q : ℕ) : ℝ := exp 1*FifthSourcePositiveRows.boxDensity N q

theorem densityPrice (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    0<d N ∧ ∀q : ℕ,0<q → q≤childY N → q≤V N →
      0< incomingDensity N q ∧ incomingDensity N q≤exp 4*(D N)^(193:ℝ)*d N := by
  filter_upwards [FifthSourcePositiveRows.axisMargins rh,FifthSourcePositiveRows.boxDensityNear rh 1 zero_lt_one,
    FifthRadialDensity.polynomial rh 1 zero_le_one,mainRanges,workTop.eventually_ge_atTop 1024,geometry]
    with N axis near drift ranges W geo
  let h := M N*V N
  let L (q : ℕ) := ShortScorePhysicalWidth.outer N q h (V N) 0
  let X (q : ℕ) := ⌊L q⌋₊
  have Vp : 0<V N := Nat.pow_pos (by decide)
  have Mp : 0<M N := by
    by_contra! no
    have z : M N=0 := Nat.eq_zero_of_le_zero no
    have r := ranges.2.2.2.2.1
    rw [show fieldHeight N=0 from z,Nat.cast_zero,log_zero] at r
    linarith only [W,r]
  have V2 : 2≤V N := by
    by_contra! no
    have e : V N=1 := by omega
    have r := ranges.2.2.1
    rw [show parentV N=1 from e,Nat.cast_one,log_one] at r
    linarith only [W,r]
  have h0 : 0<h := Nat.mul_pos Mp Vp
  have hv : h≤ShortScorePhysicalWidth.fieldM N*V N := le_rfl
  have hl : (ShortScorePhysicalWidth.fieldM N:ℝ)*(V N:ℝ)/8≤h := by
    push_cast [h]
    exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have vl : (V N:ℝ)/2≤V N := div_le_self (Nat.cast_nonneg _) (by norm_num)
  have product (q : ℕ) (qy : q≤childY N) : q*1≤2*childY N*(V N)^2 := by
    rw [mul_one]
    exact qy.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos Vp)))
  have y1 : 1≤childY N := Nat.one_le_pow _ _ (by decide)
  have a1 := axis 1 h (V N) 1 0 Nat.one_pos h0 Nat.one_pos vl le_rfl (product 1 y1) le_rfl zero_le_one hv
  have n1 := near 1 h (V N) 1 0 Mp V2 Nat.one_pos (Nat.one_le_iff_ne_zero.mpr Vp.ne') h0 Nat.one_pos vl le_rfl
    (product 1 y1) le_rfl zero_le_one hl hv
  have d0 : 0<d N := mul_pos (exp_pos _) n1.1
  refine ⟨d0,?_⟩
  intro q qp qy qv
  have aq := axis q h (V N) 1 0 qp h0 Nat.one_pos vl le_rfl (product q qy) le_rfl zero_le_one hv
  have nq := near q h (V N) 1 0 Mp V2 qp qv h0 Nat.one_pos vl le_rfl
    (product q qy) le_rfl zero_le_one hl hv
  have xq : 0<X q := (by decide : 0<13).trans_le aq.1
  have x1 : 0<X 1 := (by decide : 0<13).trans_le a1.1
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have L1 : 0≤L 1 := by
    change 0≤ShortScorePhysicalWidth.outer N 1 h (V N) 0
    unfold ShortScorePhysicalWidth.outer
    exact div_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)) (Nat.cast_nonneg _)
  have lq : L q=L 1/q := by simp only [L,ShortScorePhysicalWidth.outer,Nat.cast_one,div_one]
  have order : X q≤X 1 := Nat.floor_mono (lq.symm ▸ div_le_self L1 (Nat.one_le_cast.mpr qp))
  have rel : (X 1:ℝ)/(X q:ℝ)≤2*(q:ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr xq)).mpr
    have up : L q<(X q:ℝ)+1 := Nat.lt_floor_add_one _
    have lower := Nat.floor_le L1
    change (X 1:ℝ)≤L 1 at lower
    have eq : L 1=L q*q := by rw [lq,div_mul_cancel₀ _ q0.ne']
    have qa := mul_le_mul_of_nonneg_right up.le q0.le
    have one : (1:ℝ)≤X q := Nat.one_le_cast.mpr xq
    rw [eq] at lower
    nlinarith only [qa,lower,mul_le_mul_of_nonneg_right one q0.le]
  have gap : FifthRadialDensity.gap (X 1) (X q)≤1*ShortDescent.smoothLog N+log 4 := by
    have w := log_le_log (div_pos (Nat.cast_pos.mpr x1) (Nat.cast_pos.mpr xq)) rel
    rw [log_mul (by norm_num : (2:ℝ)≠0) q0.ne'] at w
    have ll := log_le_log q0 (Nat.cast_le.mpr qy)
    have ylog : log (childY N:ℝ)=ShortDescent.smoothLog N := by simp [childY,ShortDescent.smoothLog,log_pow]
    rw [ylog] at ll
    have cl := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤4)
    change _≤_ at w
    change log ((X 1:ℝ)/X q)≤_
    linarith only [w,ll,cl]
  have bound := drift (X 1) (X q) xq order a1.2.1 a1.2.2.1 gap
  norm_num at bound
  have ro : 0<FifthRadialDensity.ρ N (X 1) :=
    div_pos (SmoothRatios.positive (Nat.one_le_cast.mpr x1)) (Nat.cast_pos.mpr x1)
  have B := (div_le_iff₀ ro).mp bound
  rw [←Real.rpow_natCast (D N) 193] at B
  have nql : exp (-1)*FifthSourcePositiveRows.boxDensity N q≤FifthRadialDensity.ρ N (X q) := nq.2.1
  have n1u : FifthRadialDensity.ρ N (X 1)≤exp 1*FifthSourcePositiveRows.boxDensity N 1 := n1.2.2
  have pz : 0≤(D N)^(193:ℝ) := rpow_nonneg (zero_le_one.trans geo.1) _
  have joined := (nql.trans B).trans (mul_le_mul_of_nonneg_left n1u pz)
  have out := mul_le_mul_of_nonneg_left joined (exp_pos 2).le
  rw [←mul_assoc,←exp_add,show (2:ℝ)+(-1)=1 by norm_num] at out
  have coef : exp 2*exp 1≤exp 4*exp (-(log 2/2)) := by
    rw [←exp_add,←exp_add,exp_le_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨mul_pos (exp_pos _) nq.1,out.trans ?_⟩
  unfold d FifthOwnGlobalMoment.commonDensity
  calc
    _ = (exp 2*exp 1)*((D N)^(193:ℝ)*FifthSourcePositiveRows.boxDensity N 1) := by ring
    _ ≤ (exp 4*exp (-(log 2/2)))*((D N)^(193:ℝ)*FifthSourcePositiveRows.boxDensity N 1) :=
      mul_le_mul_of_nonneg_right coef (mul_nonneg pz n1.1.le)
    _ = _ := by ring

def pool (N q P : ℕ) : ℝ := sourceReference q (y N) (M N) (V N) P

theorem pooledUpper {N q P : ℕ} (qp : 0<q) (Mp : 0<M N) :
    (q:ℝ)*pool N q P≤∑ p∈sourcePrimes P, actualReference N p := by
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  have M0 : (M N:ℝ)≠0 := Nat.cast_ne_zero.mpr Mp.ne'
  have each (p : ℕ) (hp : p∈sourcePrimes P) :
      (taggedNumerators q (y N) (M N) (V N) p).card≤(nums (y N) (M N) (V N) p).card := by
    rw [taggedCard (sourcePrimeData hp).1.pos]
    apply card_le_card
    intro n hn
    obtain ⟨inBox,hs,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨inBox,hs,by simp⟩
  have allCard : (pooledNumerators q (y N) (M N) (V N) P).card≤
      ∑ p∈sourcePrimes P,(nums (y N) (M N) (V N) p).card :=
    card_biUnion_le.trans (sum_le_sum each)
  have cast : ((pooledNumerators q (y N) (M N) (V N) P).card:ℝ)≤
      ∑ p∈sourcePrimes P,((nums (y N) (M N) (V N) p).card:ℝ) := by exact_mod_cast allCard
  calc
    _ = ((pooledNumerators q (y N) (M N) (V N) P).card:ℝ)*(dens (V N)).card/(M N:ℝ) := by
      unfold pool sourceReference FifthOwnRationalPopulation.dens
      field_simp [q0,M0] <;> ring
    _ ≤ (∑ p∈sourcePrimes P,((nums (y N) (M N) (V N) p).card:ℝ))*(dens (V N)).card/(M N:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cast (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by simp only [actualReference,reference,sum_div,sum_mul]

def capWeight (N P : ℕ) (h : (sourcePrimes P).Nonempty) : ℝ :=
  (sourcePrimes P).sup' h (fun p => 1/((sourcePrimes P).card*threshold N p))

/-- The exact least-tag cap, with the original cardinality of the tag set.
The incoming numerator test may delete terms without increasing this cap. -/
theorem normalize (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P q : ℕ), PrintedOctave N P → 0<q → q≤childY N → q≤V N →
    ∀ (h : (sourcePrimes P).Nonempty),
    0≤capWeight N P h ∧ 0< incomingDensity N q ∧
    (∀p∈sourcePrimes P,0<threshold N p ∧ 1/((sourcePrimes P).card*threshold N p)≤capWeight N P h) ∧
    capWeight N P h*(pool N q P*incomingDensity N q)≤(D N)^(194:ℝ)/(q:ℝ) := by
  filter_upwards [individualReferences rh,densityPrice rh,printedWindowOriginalLaw rh,actualWindowCap,actualRanges,
    Dtop.eventually_ge_atTop (64*exp 4)] with N ind densLaw own limit ranges large
  intro P q hP qp qy qv hn
  obtain ⟨d0,densLaw⟩ := densLaw
  obtain ⟨c0,cPrice⟩ := densLaw q qp qy qv
  have tags0 : 0<((sourcePrimes P).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have each (p : ℕ) (hp : p∈sourcePrimes P) : 0<threshold N p ∧
      1/((sourcePrimes P).card*threshold N p)≤capWeight N P hn := by
    refine ⟨mul_pos (own p (printedTag hP hp)).1.positive d0,?_⟩
    unfold capWeight
    exact le_sup' (fun i => (1:ℝ)/((sourcePrimes P).card*threshold N i)) hp
  obtain ⟨p,hp,aEq⟩ := exists_mem_eq_sup' hn (fun p => (1:ℝ)/((sourcePrimes P).card*threshold N p))
  change capWeight N P hn=1/((sourcePrimes P).card*threshold N p) at aEq
  have z := (each p hp).1
  have a0 : 0≤capWeight N P hn := by rw [aEq];exact div_nonneg zero_le_one (mul_nonneg tags0.le z.le)
  refine ⟨a0,c0,each,?_⟩
  have Mp : 0<M N := by
    have x := (ranges p (sourcePrimeData hp).1 (limit p (printedTag hP hp))).1
    exact (by decide : 0<32).trans_le x
  have total : (q:ℝ)*pool N q P≤((sourcePrimes P).card:ℝ)*(64*actualReference N p) :=
    (pooledUpper qp Mp).trans (by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun r hr => ind P r p hP hr hp))
  have D0 : 0<D N := (mul_pos (by norm_num) (exp_pos _)).trans_le large
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have top := mul_le_mul total cPrice c0.le (mul_nonneg tags0.le
    (mul_nonneg (by norm_num) (own p (printedTag hP hp)).1.positive.le))
  have a := mul_le_mul_of_nonneg_left top a0
  have right : capWeight N P hn*(((sourcePrimes P).card:ℝ)*(64*actualReference N p)*(exp 4*(D N)^(193:ℝ)*d N))=
      64*exp 4*(D N)^(193:ℝ) := by
    rw [aEq]
    unfold threshold
    field_simp [tags0.ne',d0.ne',(own p (printedTag hP hp)).1.positive.ne']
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

private theorem boxLogGuards : ∀ᶠ N : ℕ in atTop,
    log (V N:ℝ)≤(5001/10000:ℝ)*((topBits N:ℝ)*log 2)+3*H N ∧
    log (childY N:ℝ)+log 2≤log (V N:ℝ) := by
  have tu := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [mainRanges,geometry,tu,scaleTop.eventually_ge_atTop 10000] with N ranges g tu root
  let E := (topBits N:ℝ)*log 2
  let B := (baseBits N:ℝ)*log 2
  let T := (timeBits N:ℝ)*log 2
  let Y := log (childY N:ℝ)
  let Vlog := log (V N:ℝ)
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l2h : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1
  have H0 : 0<H N := zero_lt_one.trans_le H1
  have Wbig : 10000*H N≤workScale N := mul_le_mul_of_nonneg_right root H0.le
  have Elo : (3/5:ℝ)*workScale N≤E := ranges.1
  have T0 : 0≤T := mul_nonneg (Nat.cast_nonneg _) l2.le
  have Tbound : T≤H N := by
    have h : T/H N<1 := by simpa [T,timeBits,mainDegree] using tu
    simpa only [one_mul] using ((div_lt_iff₀ H0).mp h).le
  have Bbound : B≤3*H N := by
    have a := Nat.ceil_lt_add_one (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)
    change (baseBits N:ℝ)<_ at a
    have b := mul_le_mul_of_nonneg_right a.le l2.le
    dsimp only [B,T] at *
    linarith only [b,Tbound,l2h,H1]
  have boxEq : Vlog=(boxBits (topBits N) (baseBits N):ℝ)*log 2 := by simp [Vlog,V,parentV,log_pow]
  have boxLower : (5001/10000:ℝ)*E≤Vlog := by
    have z : (5001:ℝ)*(topBits N:ℝ)≤10000*(boxBits (topBits N) (baseBits N):ℝ) := by
      exact_mod_cast widthMargin (topBits N) (baseBits N)
    rw [boxEq]
    dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_right z l2.le]
  have boxUpper : Vlog≤(5001/10000:ℝ)*E+3*H N := by
    have z : (10000:ℝ)*(boxBits (topBits N) (baseBits N):ℝ)≤5001*(topBits N:ℝ)+5099*(baseBits N:ℝ)+10000 := by
      exact_mod_cast (show 10000*boxBits (topBits N) (baseBits N)≤5001*topBits N+5099*baseBits N+10000 by
        unfold boxBits;omega)
    rw [boxEq]
    dsimp only [E,B] at *
    nlinarith only [mul_le_mul_of_nonneg_right z l2.le,Bbound,l2h,H1]
  refine ⟨boxUpper,?_⟩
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
  change Y+log 2≤Vlog
  rw [Yeq,Nat.cast_max,max_mul_of_nonneg _ _ l2.le]
  apply (le_sub_iff_add_le).mp
  apply max_le
  · change B≤Vlog-log 2
    linarith only [boxLower,Elo,Wbig,H1,Bbound,l2h]
  · linarith only [boxLower,scaled,upper,l2h,Elo,Wbig,H1]

theorem firstOctaveUnderParent : ∀ᶠ N : ℕ in atTop, childY N≤V N/2 := by
  filter_upwards [boxLogGuards] with N g
  have ypos : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vpos : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have t : log (2*(childY N:ℝ))≤log (V N:ℝ) := by
    rw [log_mul (by norm_num) ypos.ne',add_comm];exact g.2
  have h : 2*(childY N:ℝ)≤(V N:ℝ) := (log_le_log_iff (mul_pos (by norm_num) ypos) vpos).mp t
  have hh : 2*childY N≤V N := by exact_mod_cast h
  exact (Nat.le_div_iff_mul_le (by decide : 0<(2:ℕ))).mpr (by simpa only [mul_comm] using hh)

private theorem printedBitsLower : ∀ᶠ N : ℕ in atTop,
    ∀ s∈Icc (windowCentre N-windowRadius N) (windowCentre N+windowRadius N),
      (13/20:ℝ)*(topBits N:ℝ)≤((s-1:ℕ):ℝ) := by
  have deg := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (lt_mem_nhds (by norm_num : (4/5:ℝ)<83/100))
  filter_upwards [mainRanges,deg,scaleTop.eventually_ge_atTop 10000,workTop.eventually_ge_atTop 4096,
    InputDegreeScale.sizeTop.eventually_ge_atTop (2^99)] with N range deg root work size
  intro s hs
  let t := (topBits N:ℝ)
  let e := (windowUpperBits N:ℝ)
  let b := (N.size.size:ℝ)
  let k := (windowPrimeCount N:ℝ)
  let a := (25/55:ℝ)*(normTargetBits N:ℝ)
  have t0 : 0≤t := Nat.cast_nonneg _
  have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have tlarge : 1024≤t := by
    have lo : (3/5:ℝ)*workScale N≤t*log 2 := range.1
    linarith only [lo,work,mul_le_mul_of_nonneg_left l2 t0]
  have el : (25/36:ℝ)*t-1≤e := by
    have l : (25:ℝ)*topBits N<36*((windowUpperBits N:ℝ)+1) := by
      exact_mod_cast (show 25*topBits N<36*(windowUpperBits N+1) by unfold windowUpperBits; omega)
    linarith only [l,show t=(topBits N:ℝ) from rfl]
  have eu : e≤t := Nat.cast_le.mpr (show windowUpperBits N≤topBits N by unfold windowUpperBits; omega)
  have ep : 0<e := by linarith only [el,tlarge]
  have largeSize : 100≤N.size.size := Nat.succ_le_of_lt (Nat.lt_size.mpr size)
  have blarge : 100≤b := Nat.cast_le.mpr largeSize
  have bp : 0<b := by linarith only [blarge]
  have normLower : (N.size:ℝ)/4≤normTargetBits N := by
    have l : (N.size:ℝ)≤4*(normTargetBits N:ℝ) := by
      exact_mod_cast (show N.size≤4*normTargetBits N by unfold normTargetBits; omega)
    linarith only [l]
  have aLower : (N.size:ℝ)/10≤a := by
    dsimp only [a]
    linarith only [normLower,show (0:ℝ)≤N.size from Nat.cast_nonneg _]
  have rootp : 0<rootScale N := (by norm_num : (0:ℝ)<10000).trans_le root
  have degreeLower : (4/5:ℝ)*rootScale N≤mainDegree N := by
    exact ((lt_div_iff₀ rootp).mp deg).le
  have ko : (359/415:ℝ)*(mainDegree N:ℝ)≤kTop N := by
    have z : (359:ℝ)*(mainDegree N:ℝ)≤415*(kTop N:ℝ) := by
      exact_mod_cast (show 359*mainDegree N≤415*kTop N by unfold kTop;omega)
    linarith only [z]
  have kl : (500:ℝ)≤kTop N := by linarith only [root,degreeLower,ko]
  have nt : 2*kTop N*topBits N≤N.size := by
    calc
      _ ≤ 2*kTop N*((N.size-5)/(2*kTop N)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ _ := by rw [mul_comm]; exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have nBound : (1000:ℝ)*t≤N.size := by
    have nt' : 2*(kTop N:ℝ)*t≤N.size := by dsimp only [t]; exact_mod_cast nt
    have kt := mul_le_mul_of_nonneg_right kl t0
    calc
      _ = 2*(500*t) := by ring
      _ ≤ 2*((kTop N:ℝ)*t) := mul_le_mul_of_nonneg_left kt (by norm_num)
      _ ≤ _ := by simpa only [mul_assoc] using nt'
  have aE : 100*e≤a := by linarith only [aLower,nBound,eu]
  have ap : 0<a := by linarith only [aE,ep]
  have kEq : k=(⌈(1+1/b)*a/e⌉₊:ℕ) := by
    dsimp only [k,windowPrimeCount,a,b,e]
    congr 2
    ring
  have onePlus : 0<1+1/b := add_pos zero_lt_one (one_div_pos.mpr bp)
  have parameter : 0≤(1+1/b)*a/e := div_nonneg (mul_nonneg onePlus.le ap.le) ep.le
  have kpos : 0<k := by
    rw [kEq]
    exact (div_pos (mul_pos onePlus ap) ep).trans_le (Nat.le_ceil _)
  have inv : 1/b≤(1/100:ℝ) := one_div_le_one_div_of_le (by norm_num) blarge
  have biga : 100≤a/e := (le_div_iff₀ ep).mpr aE
  have kup : k≤(51/50:ℝ)*(a/e) := by
    have c := (Nat.ceil_lt_add_one parameter).le
    rw [←kEq,mul_div_assoc] at c
    have m := mul_le_mul_of_nonneg_right inv (div_nonneg ap.le ep.le)
    nlinarith only [m,biga,c]
  have ca : (49/50:ℝ)*e≤a/k := by
    apply (le_div_iff₀ kpos).mpr
    have ex := mul_le_mul_of_nonneg_left kup (mul_nonneg (by norm_num : (0:ℝ)≤49/50) ep.le)
    have eq : (49/50:ℝ)*e*((51/50:ℝ)*(a/e))=(2499/2500:ℝ)*a := by field_simp [ep.ne'] <;> ring
    rw [eq] at ex
    linarith only [ex,ap]
  have center : (49/50:ℝ)*e-1≤windowCentre N := by
    have c := Nat.lt_floor_add_one (a/k)
    change a/k<(windowCentre N:ℝ)+1 at c
    linarith only [ca,c]
  have radius : (windowRadius N:ℝ)≤e/10000 := by
    have c : (windowRadius N:ℝ)*b^2≤e := by
      dsimp only [b,e]
      exact_mod_cast (show windowRadius N * N.size.size^2≤windowUpperBits N from Nat.div_mul_le_self _ _)
    have h : (10000:ℝ)≤b^2 := by nlinarith only [blarge,sq_nonneg (b-100)]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<10000)).mpr
      ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans c)
  have intervals : (windowCentre N:ℝ)≤(s:ℝ)+windowRadius N := by
    have zz := (mem_Icc.mp hs).1
    exact_mod_cast (show windowCentre N≤s+windowRadius N by omega)
  have remove : (s:ℝ)≤((s-1:ℕ):ℝ)+1 := by exact_mod_cast (show s≤s-1+1 by omega)
  linarith only [center,radius,intervals,remove,el,tlarge]

theorem printedOctaveGuards : ∀ᶠ N : ℕ in atTop, ∀P : ℕ, PrintedOctave N P →
    y N≤P ∧ V N≤P ∧ 2*P≤3*M N/4 ∧ (sourcePrimes P).Nonempty := by
  filter_upwards [printedBitsLower,boxLogGuards,actualWindowCap,actualRanges,mainRanges,geometry,
    scaleTop.eventually_ge_atTop 10000,workTop.eventually_ge_atTop 4096]
    with N bits box cap ranges main geo root work
  intro P hP
  have band := hP
  obtain ⟨s,hs,_,peq⟩ := hP
  have Pp : 0<P := peq.symm ▸ Nat.pow_pos (by decide)
  obtain ⟨p,prime,pl,pu⟩ := Nat.bertrand P Pp.ne'
  have hp : p∈sourcePrimes P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨pl,pu⟩,prime⟩
  have m32 := (ranges p prime (cap p (printedTag band hp))).1
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr prime.pos
  have e : log (P:ℝ)=((s-1:ℕ):ℝ)*log 2 := by rw [peq,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have l2 : 0<log 2 := log_pos (by norm_num)
  have Plo : (13/20:ℝ)*((topBits N:ℝ)*log 2)≤log (P:ℝ) := by
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_right (bits s hs) l2.le]
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have Wbig : 10000*H N≤workScale N := mul_le_mul_of_nonneg_right root (zero_le_one.trans H1)
  have Lr : log (y N:ℝ)≤log (P:ℝ) := by
    have r : log (y N:ℝ)≤1100*H N := main.2.2.2.2.2.2.2
    linarith only [r,Plo,main.1,Wbig,H1]
  have Lv : log (V N:ℝ)≤log (P:ℝ) := by linarith only [box.1,Plo,main.1,Wbig,H1]
  have vp : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yp : 0<(y N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Pp' : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  have lp1 := log_le_log pp (Nat.cast_le.mpr (cap p (printedTag band hp)))
  have lp2 : log (sourceUpper N:ℝ)≤(topBits N:ℝ)*log 2 := by
    have z : (windowUpperBits N:ℝ)≤topBits N := by
      exact_mod_cast (show windowUpperBits N≤topBits N by unfold windowUpperBits;omega)
    rw [sourceUpper,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact mul_le_mul_of_nonneg_right z l2.le
  have up : log (8*(p:ℝ))≤log (M N:ℝ) := by
    rw [log_mul (by norm_num) pp.ne']
    have l8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    linarith only [lp1,lp2,main.2.1,main.2.2.2.2.1,l8,work]
  have upNat : 8*p≤M N := by
    exact_mod_cast (log_le_log_iff (mul_pos (by norm_num) pp) mp).mp up
  refine ⟨Nat.cast_le.mp ((log_le_log_iff yp Pp').mp Lr),Nat.cast_le.mp ((log_le_log_iff vp Pp').mp Lv),?_,⟨p,hp⟩⟩
  omega

/-- Concrete normalization and original-tape weight caps for every source and
first-child octave in the printed fifth schedule. -/
theorem normalizePrinted (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ), PrintedOctave N P → ∀q : FifthChildRationalPopulation.Octave N,
    ∃ h : (sourcePrimes P).Nonempty,
      y N≤P ∧ V N≤P ∧ 2*P≤3*M N/4 ∧ q.val≤V N/2 ∧
      0≤capWeight N P h ∧ 0< incomingDensity N q.val ∧
      (∀p∈sourcePrimes P,0<threshold N p) ∧
      capWeight N P h*(pool N q.val P*incomingDensity N q.val)≤(D N)^(194:ℝ)/(q.val:ℝ) ∧
      ∀ Q r (s : ZMod q.val) (v : ℕ×ℕ) (xs : List (Option ℤ))
        (keep : ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
        v∈sourcePoints q.val (y N) (M N) (V N) P Q r s →
        0≤FifthIncomingPublic.sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) keep v xs ∧
        FifthIncomingPublic.sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) keep v xs≤capWeight N P h := by
  filter_upwards [normalize rh,firstOctaveUnderParent,printedOctaveGuards] with N norm qGuard Pguard
  intro P hp q
  obtain ⟨yp,vp,mp,hn⟩ := Pguard P hp
  obtain ⟨pr,_,qy⟩ := FifthChildRationalPopulation.octData q
  have qv := qy.trans qGuard
  obtain ⟨a0,c0,each,bound⟩ := norm P q.val hp pr.pos qy (qv.trans (Nat.div_le_self _ _)) hn
  have τPos (p : ℕ) (hp : p∈sourcePrimes P) : 0<threshold N p := (each p hp).1
  have τCap (p : ℕ) (hp : p∈sourcePrimes P) :
    (1:ℝ)/((sourcePrimes P).card*threshold N p)≤capWeight N P hn := (each p hp).2
  refine ⟨hn,yp,vp,mp,qv,a0,c0,τPos,bound,?_⟩
  intro Q r s v xs keep hv
  with_reducible
    exact @FifthIncomingPublic.sourceWeightCap q.val (y N) (M N) (V N) P Q r yp (capWeight N P hn)
      a0 (threshold N) τPos τCap keep s v hv xs

end FifthIncomingNormalization

#print axioms FifthIncomingNormalization.normalizePrinted
