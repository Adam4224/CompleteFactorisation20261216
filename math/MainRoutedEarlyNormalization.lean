module

public import MainRoutedMarked
public import MainRoutedPoolPrices

@[expose] public section

/-! Astra 6.2. Normalization by the actual rational source octave and the
ordinary scalar references at the first three printed main routes. -/
noncomputable section
namespace MainRoutedEarlyNormalization

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthHighBoxes (nextBits)
open scoped Classical Topology BigOperators

set_option maxHeartbeats 5200000
set_option maxRecDepth 10000

def ownRational (N : ℕ) (j : Fin 5) (p : ℕ) : ℝ :=
  FifthOwnRationalPopulation.reference (rationalCutoff N) (fieldHeight N)
    (sourceWidth N j) p

def anchor (N : ℕ) (j : Fin 5) (q : ℕ) : ℝ :=
  let V := sourceWidth N j
  ShortScorePhysicalWidth.outer N q (fieldHeight N*V) V 0

def density (N : ℕ) (j : Fin 5) (q : ℕ) : ℝ :=
  FixedContentBand.dens (nextBits N (levelBits N (route j))) ⌊anchor N j q⌋₊ 1

def threshold (N : ℕ) (j : Fin 5) (p : ℕ) : ℝ :=
  ownRational N j p*density N j 1

def capWeight (N : ℕ) (j : Fin 5) (P : ℕ) (h : (sourcePrimes P).Nonempty) : ℝ :=
  (sourcePrimes P).sup' h (fun p => 1/((sourcePrimes P).card*threshold N j p))

private theorem topCompare {M V P p p' : ℕ}
    (hp : p∈sourcePrimes P) (hp' : p'∈sourcePrimes P)
    (xp' : 1≤tops M V p') : (tops M V p:ℝ)≤4*(tops M V p':ℝ) := by
  obtain ⟨pr,pl,_⟩ := sourcePrimeData hp
  obtain ⟨pr',_,pu'⟩ := sourcePrimeData hp'
  let A := (M:ℝ)*V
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
    nlinarith only [mul_le_mul_of_nonneg_left rel (mul_nonneg (by norm_num : (0:ℝ)≤8) A0)]
  have eq : tops M V p=⌊b⌋₊ := topsFloor _ _ _ pr.pos
  have eq' : tops M V p'=⌊b'⌋₊ := topsFloor _ _ _ pr'.pos
  have X1 : (1:ℝ)≤tops M V p' := Nat.one_le_cast.mpr xp'
  have lower := Nat.floor_le b0
  have upper := Nat.lt_floor_add_one b'
  rw [←eq] at lower
  rw [←eq'] at upper
  linarith only [bound,lower,upper,X1]

theorem ownRationalCompare (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀(j : Fin 5) (s p p' : ℕ), Bands N j s →
      p∈sourcePrimes (lowEdge s) → p'∈sourcePrimes (lowEdge s) →
      ownRational N j p≤64*ownRational N j p' := by
  obtain ⟨umin,h⟩ := eventually_atTop.mp
    ((MainRoutedTopNormalization.prefixCompare rh).and (numeratorFromRH rh))
  filter_upwards [MainRoutedOwn.ownInputs,MainRoutedTopNormalization.bandTags,
    scaleTop.eventually_ge_atTop (4096*umin)] with N inp tags big
  intro j s p p' band hp hp'
  have atTag := (tags j s band).2
  have A := inp j p (atTag p hp).1
  have A' := inp j p' (atTag p' hp').1
  obtain ⟨_,_,e64,_,_,_,_,_,ul,_,uy,yu,eq,_,_⟩ := A
  obtain ⟨_,_,_,_,xp',_,_,_,ul',_,uy',yu',eq',_,_⟩ := A'
  have L : umin≤MainRoutedOwn.index N j p := by linarith only [big,ul]
  have L' : umin≤MainRoutedOwn.index N j p' := by linarith only [big,ul']
  let V := sourceWidth N j
  let M := fieldHeight N
  let y := rationalCutoff N
  let X := tops M V p
  let X' := tops M V p'
  have bound : SmoothRatios.Ψ y X≤8*SmoothRatios.Ψ y X' := by
    by_cases order : X'≤X
    · exact (h _ L).1 (rationalBits N) X X' e64 (Nat.succ_le_iff.mp xp')
        order (topCompare hp hp' xp') uy yu eq
    · have lo : SmoothRatios.Ψ y X≤SmoothRatios.Ψ y X' := by
        unfold SmoothRatios.Ψ
        exact Nat.cast_le.mpr (card_le_card (fun n hn =>
          Nat.mem_smoothNumbersUpTo.mpr ⟨(Nat.mem_smoothNumbersUpTo.mp hn).1.trans
            (Nat.floor_mono (Nat.cast_le.mpr (le_of_not_ge order))),
            (Nat.mem_smoothNumbersUpTo.mp hn).2⟩))
      have hi : 0<SmoothRatios.Ψ y X' :=
        SmoothRatios.positive (Nat.one_le_cast.mpr xp')
      linarith only [lo,hi]
  have ref := (h _ L).2 (rationalBits N) M V p e64 uy yu eq
  have ref' := (h _ L').2 (rationalBits N) M V p' e64 uy' yu' eq'
  have cap : ((nums y M V p).card:ℝ)≤64*(nums y M V p').card := by
    have hi : ((nums y M V p).card:ℝ)≤SmoothRatios.Ψ y X := ref.2
    have lo : SmoothRatios.Ψ y X'/8≤(nums y M V p').card := ref'.1
    linarith only [bound,hi,lo]
  unfold ownRational FifthOwnRationalPopulation.reference
  convert div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (dens V).card))
    (Nat.cast_nonneg M) using 1
  ring

private theorem anchorDivide (N : ℕ) (j : Fin 5) (q : ℕ) :
    anchor N j q=anchor N j 1/(q:ℝ) := by
  simp only [anchor,ShortScorePhysicalWidth.outer,Nat.cast_one,div_one]

theorem densityRatio (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s q : ℕ),j.val<3 → Bands N j s →
      0<q → q≤childCeiling N j →
      exp (-(966/1000:ℝ)*H N)≤density N j 1 ∧
      exp (-(966/1000:ℝ)*H N)≤density N j q ∧
      density N j q≤(D N)^(129:ℝ)*density N j 1 := by
  obtain ⟨v,radial⟩ := RadialReferenceCharge.scalar rh
  filter_upwards [MainRoutedMarked.nonzeroRoute,actualGuards,
    OriginalMainCalibration.radialAt rh 1 v (by norm_num),
    OriginalMainCalibration.dividedAnchors rh 0 (by norm_num),
    MainInternalPhysicalEndpoint.outerRange,
    FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,
    Dtop.eventually_ge_atTop (max 4 (exp 4))] with N internal guards rad divides outer bits big
  intro j s q early band qp qy
  let e := levelBits N (route j)
  let V := sourceWidth N j
  let h := fieldHeight N*V
  let Y := childCeiling N j
  let X := anchor N j 1
  let Xq := anchor N j q
  let x := ⌊Xq⌋₊
  obtain ⟨elo,ehi,nextLe,_⟩ := internal j early
  have nextEq : MainInternalPhysicalEndpoint.next N e (61/50) = nextBits N e := rfl
  have across : MainInternalPhysicalEndpoint.next N e (61/50)≤e := nextLe
  have qE : q≤2^e := qy.trans (Nat.pow_le_pow_right (by decide) nextLe)
  have oneE : 1≤(2^e:ℕ) := Nat.one_le_of_lt (Nat.pow_pos (by decide))
  have Vp : 0<V := Nat.pow_pos (by decide)
  have h0 : 0<h := Nat.mul_pos ((by decide : 0<32).trans_le (guards j s band).fieldLarge) Vp
  have bL : (V:ℝ)/2≤V := div_le_self (Nat.cast_nonneg V) (by norm_num)
  have form : Xq=X/(q:ℝ) := anchorDivide N j q
  have X0 : 0<X := (outer e 1 h V (61/50) 0 elo ehi (by norm_num) (by norm_num)
    across (by decide) oneE h0 le_rfl bL le_rfl le_rfl zero_le_one).1
  have values (l : ℕ) (lp : 0<l) (lh : l≤2^e) :
      0<⌊anchor N j l⌋₊ ∧ exp (-(966/1000:ℝ)*H N)≤density N j l := by
    have A := (outer e l h V (61/50) 0 elo ehi (by norm_num) (by norm_num)
      across lp lh h0 le_rfl bL le_rfl le_rfl zero_le_one).1
    have B := divides e l h V 1 (61/50) 0 (anchor N j l) elo ehi (by norm_num) (by norm_num)
      across lp lh h0 le_rfl bL le_rfl le_rfl zero_le_one (by decide) oneE
      (by simpa only [rpow_zero,mul_one,anchor,h,V] using div_le_self A.le (by norm_num : (1:ℝ)≤2)) le_rfl
    exact ⟨B.1,B.2.2.2.2⟩
  have x0 : 0<x := (values q qp qE).1
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have Xq0 : 0<Xq := form ▸ div_pos X0 q0
  have half : Xq/2≤(x:ℝ) := by
    have a := Nat.lt_floor_add_one Xq
    have b : (1:ℝ)≤x := Nat.one_le_cast.mpr x0
    linarith only [a,b]
  have lo : X/(2*(Y:ℝ)^(1:ℝ))≤(x:ℝ) := by
    rw [rpow_one,mul_comm (2:ℝ),←div_div]
    have mid : X/(Y:ℝ)≤Xq := by
      rw [form]
      exact div_le_div_of_nonneg_left X0.le q0 (Nat.cast_le.mpr qy)
    exact (div_le_div_of_nonneg_right mid (by norm_num : (0:ℝ)≤2)).trans half
  have hi : (x:ℝ)≤X := (Nat.floor_le Xq0.le).trans (by
    rw [form]
    exact div_le_self X0.le (Nat.one_le_cast.mpr qp))
  have a := rad e 1 h V 1 x (61/50) 0 elo ehi (by norm_num) (by norm_num) across
    (by decide) oneE h0 le_rfl bL le_rfl le_rfl zero_le_one (by decide) oneE lo hi
  have b := radial (nextBits N e) ⌊X⌋₊ x 1 (64*L N)
    (bits.trans (le_max_left _ _)) a.1 x0 (by simpa only [nextEq,X,anchor,h,V,show (32:ℝ)*(1+1)=64 by norm_num] using a.2)
  have D4 : 4≤D N := (le_max_left _ _).trans big
  have D0 : 0<D N := (by norm_num : (0:ℝ)<4).trans_le D4
  have Dlog := log_le_log (exp_pos 4) ((le_max_right _ _).trans big)
  rw [log_exp] at Dlog
  have LL : L N≤2*log (D N) := by
    change log (2*D N)≤2*log (D N)
    rw [log_mul (by norm_num) D0.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((by norm_num : (2:ℝ)≤4).trans D4)]
  have poly : exp (4+64*L N)≤(D N)^(129:ℝ) := by
    rw [rpow_def_of_pos D0,exp_le_exp]
    linarith only [Dlog,LL]
  have d0 := (values 1 (by decide) oneE).2
  exact ⟨d0,(values q qp qE).2,b.trans (mul_le_mul_of_nonneg_right poly
    ((exp_pos _).le.trans d0))⟩

#print axioms MainRoutedEarlyNormalization.ownRationalCompare
#print axioms MainRoutedEarlyNormalization.densityRatio

private theorem tagAtMost (q y M V p : ℕ) :
    (tagNumerators q y M V p).card≤(nums y M V p).card := by
  apply card_le_card
  intro v hv
  obtain ⟨iv,sv,_⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨iv,sv,Nat.coprime_one_right v⟩

theorem actual (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s q : ℕ),j.val<3 → Bands N j s →
    0<q → q≤childCeiling N j →
    let P := lowEdge s
    let V := sourceWidth N j
    let M := fieldHeight N
    let y := rationalCutoff N
    ∃ hn : (sourcePrimes P).Nonempty,
      0≤capWeight N j P hn ∧ 0<density N j q ∧
      (∀p∈sourcePrimes P,0<threshold N j p ∧
        1/((sourcePrimes P).card*threshold N j p)≤capWeight N j P hn) ∧
      capWeight N j P hn*(sourceReference q y M V P*density N j q)≤(D N)^(130:ℝ)/(q:ℝ) ∧
      ∀ Q r (t : ZMod q) (v : ℕ×ℕ) (xs : List (Option ℤ))
        (keep : ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
        v∈sourcePoints q y M V P Q r t →
        0≤FifthIncomingPublic.sourceWeight q y M V P Q r (threshold N j) keep v xs ∧
        FifthIncomingPublic.sourceWeight q y M V P Q r (threshold N j) keep v xs≤capWeight N j P hn := by
  filter_upwards [ownRationalCompare rh,densityRatio rh,MainRoutedOwn.referenceFloor rh,
    MainRoutedTopNormalization.bandTags,actualGuards,Dtop.eventually_ge_atTop 64] with
    N own ratios floor tags guards big
  intro j s q early band qp qY P V M y
  obtain ⟨hn,tags⟩ := tags j s band
  have g := guards j s band
  obtain ⟨dOne,dQ,dPrice⟩ := ratios j s q early band qp qY
  have d1 : 0<density N j 1 := (exp_pos _).trans_le dOne
  have dq : 0<density N j q := (exp_pos _).trans_le dQ
  have Mp : 0<M := (by decide : 0<32).trans_le g.fieldLarge
  have cnt : 0<((sourcePrimes P).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have ref0 (p : ℕ) (hp : p∈sourcePrimes P) : 0<ownRational N j p :=
    (exp_pos _).trans_le (floor j p (tags p hp).1)
  have τ0 (p : ℕ) (hp : p∈sourcePrimes P) : 0<threshold N j p :=
    mul_pos (ref0 p hp) d1
  have τcap (p : ℕ) (hp : p∈sourcePrimes P) :
      1/((sourcePrimes P).card*threshold N j p)≤capWeight N j P hn :=
    le_sup' (fun p => 1/((sourcePrimes P).card*threshold N j p)) hp
  obtain ⟨p,hp,av⟩ := exists_mem_eq_sup' hn
    (fun p => (1:ℝ)/((sourcePrimes P).card*threshold N j p))
  change capWeight N j P hn=1/((sourcePrimes P).card*threshold N j p) at av
  have a0 : 0≤capWeight N j P hn := by
    rw [av]
    exact div_nonneg zero_le_one (mul_nonneg cnt.le (τ0 p hp).le)
  refine ⟨hn,a0,dq,fun p hp => ⟨τ0 p hp,τcap p hp⟩,?_,?_⟩
  · have tagUpper (z : ℕ) :
        ((tagNumerators q y M V z).card:ℝ)*(dens V).card/(M:ℝ)≤ownRational N j z := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tagAtMost q y M V z)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have total : (q:ℝ)*sourceReference q y M V P≤
        ((sourcePrimes P).card:ℝ)*(64*ownRational N j p) := by
      rw [MainRoutedPoolPrices.poolByTag qp Mp g.tagAboveSmooth,←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun z hz => (tagUpper z).trans (own j s z p band hz hp))
    have a := mul_le_mul_of_nonneg_left (mul_le_mul total dPrice dq.le
      (mul_nonneg cnt.le (mul_nonneg (by norm_num) (ref0 p hp).le))) a0
    have rhs : capWeight N j P hn*(((sourcePrimes P).card:ℝ)*(64*ownRational N j p)*
        ((D N)^(129:ℝ)*density N j 1)) = 64*(D N)^(129:ℝ) := by
      rw [av]
      unfold threshold
      field_simp [cnt.ne',d1.ne',(ref0 p hp).ne']
    rw [rhs] at a
    have D0 : 0<D N := (by norm_num : (0:ℝ)<64).trans_le big
    apply (le_div_iff₀ (Nat.cast_pos.mpr qp)).mpr
    calc
      _ = capWeight N j P hn*((q:ℝ)*sourceReference q y M V P*density N j q) := by ring
      _ ≤ 64*(D N)^(129:ℝ) := a
      _ ≤ (D N)^(130:ℝ) := by
        have b := mul_le_mul_of_nonneg_right big (rpow_nonneg D0.le (129:ℝ))
        rw [show (D N)*(D N)^(129:ℝ)=(D N)^(130:ℝ) by
          nth_rw 1 [←rpow_one (D N)]
          rw [←rpow_add D0]
          norm_num] at b
        exact b
  · intro Q r t v xs keep hv
    with_reducible
      exact @FifthIncomingPublic.sourceWeightCap q y M V P Q r g.tagAboveSmooth
        (capWeight N j P hn) a0 (threshold N j) τ0 τcap keep t v hv xs

#print axioms MainRoutedEarlyNormalization.actual
end MainRoutedEarlyNormalization
