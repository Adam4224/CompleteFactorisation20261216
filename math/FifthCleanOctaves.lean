module

public import FifthSourceIncidence
public import FifthPrintedRawQuota

@[expose] public section

/-! Astra 6.2. Clean fifth-source counts and exceptional octaves on the original shared field. -/
noncomputable section
namespace FifthCleanOctaves
open Filter Finset Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthOwnFieldCount FifthIncoming FifthIncomingPublic FifthIncomingNormalization FifthSourceIncidence
open FifthSourcePairCase FifthOwnRawSearch
open scoped Classical BigOperators Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

abbrev μ (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) :=
  actualMean N n (FifthOwnSource.sourceCount N n Q r p f)

def SourceTest (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) : Prop :=
  (7/16:ℝ)*threshold N p≤μ N n p Q r f ∧
  (7/8:ℝ)*referenceMass N n Q r (actualPoints N p Q r)≤μ N n p Q r f ∧
  FifthOwnSource.tailChance N n Q r p f≤exp (-(64*ShortDescent.rate N))

theorem sourceFamily (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∃base : BaseFamily N n (M N) F,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p : ℕ,
        printedWindow N p → ¬actualBad N p Q r → SourceTest N n p Q r (base.form Q r) := by
  filter_upwards [ownFieldCount rh grh 1 (1/200) (52*(262145:ℝ)^2) (by norm_num) (by norm_num) (by norm_num),
    FifthOwnSource.shape rh,printedWindowOriginalLaw rh,FifthSourcePositiveRows.ownDensityNear rh,densityPrice rh] with N own shape pop near dens
  have mEq : fieldHeight N=ShortScorePhysicalWidth.fieldM N := rfl
  rw [←mEq] at own near
  intro n degree rough F monic irr fd
  let valid (Q r : ℕ) (c e : ℕ→ℤ) :=
    FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
    (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧ (∀j,0≤e j ∧ e j≤1) ∧
    FieldIncidences.evaluation (fixed n Q r c e) (r,Q)=N ∧ baseForm 2 (fixed n Q r c e)=F
  have chooseDigits (Q r : ℕ) : ∃c e : ℕ→ℤ, Q∈fieldPrimes (M N) → r∈offsets (M N) →
      valid Q r c e ∧ ∀p : ℕ,printedWindow N p → ¬actualBad N p Q r → SourceTest N n p Q r (fixed n Q r c e) := by
    by_cases hQ : Q∈fieldPrimes (M N)
    · by_cases hr : r∈offsets (M N)
      · obtain ⟨c,e,an,di,bi,ev,base,test⟩ := own n Q r degree rough hQ hr F monic irr fd
        refine ⟨c,e,fun _ _ => ⟨⟨an,di,bi,ev,base⟩,?_⟩⟩
        intro p hp good
        obtain ⟨_,tag,pr,yr,env⟩ := shape p hp
        obtain ⟨cnt,pairs⟩ := env Q hQ r hr good
        obtain ⟨low,_,tails⟩ := test (p-1) p (y N) tag pr yr cnt pairs
        let S := ownPoints (y N) (M N) (V N) p Q r
        have eq : actualPoints N p Q r=S := FifthOwnSource.samePoints hp.1.pos
        have positive : 0≤d N := dens.1.le
        have atPt (v : ℕ×ℕ) (hv : v∈S) : d N≤density N n Q r v := by
          with_reducible simpa only [d,FifthOwnGlobalMoment.commonDensity,density] using
            (near n (p-1) p Q r (y N) degree hQ hr tag v hv).2.1
        have m := ((pop p hp).1.good Q hQ r hr good).1
        rw [eq] at m
        have first := sum_le_sum (s:=S) atPt
        simp only [sum_const,nsmul_eq_mul] at first
        have md := (mul_le_mul_of_nonneg_right m positive).trans first
        change actualReference N p/2*d N≤referenceMass N n Q r S at md
        let f := fixed n Q r c e
        change (7/8:ℝ)*referenceMass N n Q r S≤actualMean N n (count N n Q r f S) at low
        have eq' : FifthOwnSource.sourceCount N n Q r p f=count N n Q r f S := congrArg (count N n Q r f) eq
        change SourceTest N n p Q r f
        simp only [SourceTest,μ,FifthOwnSource.tailChance,eq',eq]
        refine ⟨?_,low,tails⟩
        change (7/16:ℝ)*(actualReference N p*d N)≤_
        linarith only [md,low]
      · exact ⟨0,0,fun _ h => False.elim (hr h)⟩
    · exact ⟨0,0,fun h _ => False.elim (hQ h)⟩
  choose c e sel using chooseDigits
  let base : BaseFamily N n (M N) F := ⟨c,e,fun Q hQ r hr => (sel Q r hQ hr).1⟩
  exact ⟨base,fun Q hQ r hr => (sel Q r hQ hr).2⟩

def onField (u : Sampler) (N n : ℕ) (w : ℕ→ℕ→List (Option ℤ)→ℝ) :=
  originalMean (M N) (fun Q r => SamplerTransfer.vector u.mean (n+2) (w Q r))

theorem fieldMono (u : Sampler) (N n : ℕ) (f g : ℕ→ℕ→List (Option ℤ)→ℝ)
    (bound : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs,f Q r xs≤g Q r xs) :
    onField u N n f≤onField u N n g := by
  apply originalMono
  intro Q hQ r hr
  have each (k : ℕ) (a b : List (Option ℤ)→ℝ) (h : ∀xs,a xs≤b xs) :
      SamplerTransfer.vector u.mean k a≤SamplerTransfer.vector u.mean k b := by
    induction k generalizing a b with
    | zero => exact h []
    | succ k ih => exact u.mono _ _ (fun z => ih _ _ (fun xs => h (z::xs)))
  exact each _ _ _ (bound Q hQ r hr)

theorem fieldScale (u : Sampler) (N n : ℕ) (c : ℝ) (f : ℕ→ℕ→List (Option ℤ)→ℝ) :
    onField u N n (fun Q r xs => c*f Q r xs)=c*onField u N n f := by
  unfold onField
  simp_rw [vectorScale]
  exact originalScale _ _ _

private theorem fieldAdd (u : Sampler) (N n : ℕ) (f g : ℕ→ℕ→List (Option ℤ)→ℝ) :
    onField u N n (fun Q r xs => f Q r xs+g Q r xs)=onField u N n f+onField u N n g := by
  have add (k : ℕ) (a b : List (Option ℤ)→ℝ) :
      SamplerTransfer.vector u.mean k (fun xs => a xs+b xs)=
        SamplerTransfer.vector u.mean k a+SamplerTransfer.vector u.mean k b := by
    induction k generalizing a b with
    | zero => rfl
    | succ k ih =>
      change u.mean (fun z => SamplerTransfer.vector u.mean k (fun xs => a (z::xs)+b (z::xs)))=_
      simp_rw [ih]
      exact drawAdd _ _ _ _ _ _
  unfold onField
  simp_rw [add]
  simp only [originalMean,sum_add_distrib,add_div]

theorem fieldSum {ι : Type*} (I : Finset ι) (u : Sampler) (N n : ℕ)
    (f : ι→ℕ→ℕ→List (Option ℤ)→ℝ) :
    onField u N n (fun Q r xs => ∑i∈I,f i Q r xs)= ∑i∈I,onField u N n (f i) := by
  unfold onField
  simp_rw [vectorSum]
  exact originalSum _ _ _

private theorem originalConst (m : ℕ) (env : 0<envSize m) (a : ℝ) :
    originalMean m (fun _ _ => a)=a := by
  unfold originalMean envSize at *
  simp only [sum_const,nsmul_eq_mul,Nat.cast_mul]
  have nz : ((fieldPrimes m).card:ℝ)*((offsets m).card:ℝ)≠0 := by exact_mod_cast env.ne'
  rw [←mul_assoc, mul_div_cancel_left₀ _ nz]

def ownBad (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  actualBad N p Q r ∨ μ N n p Q r f/2<
    |DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs-μ N n p Q r f|

def cleanCount (C : ℝ) (N n p Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  ((smoothPoints N n p Q r (f Q r) xs \ lostPoints childPrime (childBad C N n f) N n p Q r (f Q r) xs).card:ℝ)

def fails (C : ℝ) (N n p Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  ownBad N n p Q r (f Q r) xs ∨ cleanCount C N n p Q r f xs<μ N n p Q r (f Q r)/4

def fraction (C : ℝ) (N n P Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  (((sourcePrimes P).filter (fun p => fails C N n p Q r f xs)).card:ℝ)/(sourcePrimes P).card

private theorem perPrime {C : ℝ} {N n p Q r : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (positive : 0<threshold N p)
    (test : ¬actualBad N p Q r → SourceTest N n p Q r (f Q r)) :
    (if fails C N n p Q r f xs then (1:ℝ) else 0)≤
    (if ownBad N n p Q r (f Q r) xs then 1 else 0)+
      (64/7)*((lostPoints childPrime (childBad C N n f) N n p Q r (f Q r) xs).card:ℝ)/threshold N p := by
  let L : ℝ := (lostPoints childPrime (childBad C N n f) N n p Q r (f Q r) xs).card
  have non : 0≤(64/7:ℝ)*L/threshold N p := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) positive.le
  change _≤_+(64/7)*L/threshold N p
  by_cases o : ownBad N n p Q r (f Q r) xs
  · have fail : fails C N n p Q r f xs := Or.inl o
    simp only [if_pos fail,if_pos o];linarith only [non]
  · simp only [if_neg o,zero_add]
    split
    · rename_i bad
      have c := bad.resolve_left o
      have rat := fun a => o (Or.inl a)
      have t := le_of_not_gt (fun a => o (Or.inr a))
      have lo := lossGap (test rat).1 t c
      have e : L=DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p (f Q r)) xs-
          cleanCount C N n p Q r f xs := lostCard _ _ _ _ _ _ _ _ _
      apply (le_div_iff₀ positive).mpr
      linarith only [e,lo]
    · exact non

theorem ownFailure {N n p : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (large : 64≤N.size)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (env : 0<envSize (M N))
    (test : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),¬actualBad N p Q r → SourceTest N n p Q r (f Q r))
    (rat : actualBadChance N p≤exp (-(workScale N/200))) :
    onField (originalSampler N large sp) N n (fun Q r xs => if ownBad N n p Q r (f Q r) xs then 1 else 0)≤
      exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N)) := by
  let u := originalSampler N large sp
  let t := exp (-(64*ShortDescent.rate N))
  have h : onField u N n (fun Q r xs => if ownBad N n p Q r (f Q r) xs then 1 else 0)≤
      originalMean (M N) (fun Q r => (if actualBad N p Q r then (1:ℝ) else 0)+t) := by
    apply originalMono
    intro Q hQ r hr
    by_cases bad : actualBad N p Q r
    · simp only [ownBad,bad,true_or,if_true,FifthWindowCase.vectorConst]
      linarith only [(exp_pos (-(64*ShortDescent.rate N))).le]
    · simp only [ownBad,bad,false_or,if_false,zero_add]
      exact (test Q hQ r hr bad).2.2
  have e : originalMean (M N) (fun Q r => (if actualBad N p Q r then (1:ℝ) else 0)+t)=actualBadChance N p+t := by
    rw [FifthOwnRationalPopulation.meanAdd, originalConst (M N) env t]
    apply congrArg (fun v : ℝ => v+t)
    unfold actualBadChance badChance
    apply congrArg (originalMean (M N))
    funext Q r
    unfold actualBad
    by_cases h : bad (mesh N) (rationalCutoff N) (fieldHeight N) (parentV N) p Q r <;>
      simp only [h,if_true,if_false]
  exact h.trans (e.trans_le (add_le_add_left rat _))

theorem cleanMean {C : ℝ} {N n P : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (u : Sampler) (test : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p∈sourcePrimes P,
      ¬actualBad N p Q r → SourceTest N n p Q r (f Q r))
    (pos : ∀p∈sourcePrimes P,0<threshold N p)
    (own : ∀p∈sourcePrimes P,onField u N n (fun Q r xs => if ownBad N n p Q r (f Q r) xs then 1 else 0)≤
      exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N)))
    (cap : originalLoss u childPrime (childBad C N n f) N n P f≤exp (-(26*ShortDescent.rate N)))
    (hn : (sourcePrimes P).Nonempty) :
    onField u N n (fun Q r xs => fraction C N n P Q r f xs)≤
      exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N))+(64/7)*exp (-(26*ShortDescent.rate N)) := by
  let T := sourcePrimes P
  let a := (1:ℝ)/(T.card:ℝ)
  let w (p Q r : ℕ) (xs : List (Option ℤ)) : ℝ := if ownBad N n p Q r (f Q r) xs then 1 else 0
  let L (Q r : ℕ) := loss childPrime (childBad C N n f) N n P Q r (f Q r)
  let t := exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N))
  have hp : 0<(T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have ap : 0<a := div_pos zero_lt_one hp
  have h : onField u N n (fun Q r xs => fraction C N n P Q r f xs)≤
    onField u N n (fun Q r xs => a*(∑p∈T,w p Q r xs)+(64/7)*L Q r xs) := by
    apply fieldMono
    intro Q hQ r hr xs
    have est := sum_le_sum (s:=T) (fun p h => perPrime (C:=C) f xs (pos p h) (test Q hQ r hr p h))
    let b (p : ℕ) : ℝ := (lostPoints childPrime (childBad C N n f) N n p Q r (f Q r) xs).card/threshold N p
    have id : fraction C N n P Q r f xs=a*(∑p∈T,if fails C N n p Q r f xs then (1:ℝ) else 0) := by
      dsimp only [fraction,a,T]
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      ring
    have cost : L Q r xs=a*(∑p∈T,b p) := lossEq _ _ _ _ _ _ _ _ _
    rw [id,cost]
    apply (mul_le_mul_of_nonneg_left est ap.le).trans_eq
    simp only [sum_add_distrib,w,mul_div_assoc,←mul_sum,b]
    ring
  have scaled : a*(∑p∈T,onField u N n (w p))≤t := by
    have bound := sum_le_sum (s:=T) (fun p hp => own p hp)
    have b := mul_le_mul_of_nonneg_left bound ap.le
    change a*(∑p∈T,onField u N n (w p))≤a*(∑_p∈T,t) at b
    exact b.trans_eq (by simp [a,nsmul_eq_mul,hp.ne'])
  rw [fieldAdd,fieldScale,fieldSum,fieldScale] at h
  exact h.trans (add_le_add scaled (mul_le_mul_of_nonneg_left cap (by norm_num)))

def octavePrice (N : ℕ) : ℝ :=
  exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N))+(64/7)*exp (-(26*ShortDescent.rate N))

/-- All printed fifth source octaves share the actual draw of their centered field.
The expected fraction below counts all three failures, including the actual lost points. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∃base : BaseFamily N n (M N) F,
      (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p,printedWindow N p →
        ¬actualBad N p Q r → SourceTest N n p Q r (base.form Q r)) ∧
      ∀P : ℕ,PrintedOctave N P → ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
        onField (originalSampler N large sp) N n (fun Q r xs => fraction C N n P Q r base.form xs)≤octavePrice N := by
  obtain ⟨C,C0,budget⟩ := FifthSourceIncidence.originalCap rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [budget,sourceFamily rh grh,FifthIncomingPooledBudget.parentDenominatorLower rh,
    printedOctaveGuards,printedWindowOriginalLaw rh,densityPrice rh,FifthOwnSource.shape rh] with N budget family den guards pop density shape
  intro n deg rough F mon ir fd
  obtain ⟨base,full⟩ := family n deg rough F mon ir fd
  refine ⟨base,full,?_⟩
  intro P band large sp
  have θ (p : ℕ) (hp : p∈sourcePrimes P) : 0<threshold N p :=
    mul_pos ((pop p (printedTag band hp)).1.positive) density.1
  apply cleanMean base.form (originalSampler N large sp)
    (fun Q hQ r hr p hp => full Q hQ r hr p (printedTag band hp)) θ
  · intro p hp
    exact ownFailure base.form large sp den.2.2.1
      (fun Q hQ r hr => full Q hQ r hr p (printedTag band hp)) (shape p (printedTag band hp)).1
  · exact budget P n band deg rough F mon ir fd base large sp
  · exact (guards P band).2.2.2

def exponents (N : ℕ) := (Icc (windowCentre N-windowRadius N) (windowCentre N+windowRadius N)).filter (fun s => 0<s)

def scarce (C : ℝ) (N n Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  ∃ P : ℕ,PrintedOctave N P ∧ (1/4:ℝ)<fraction C N n P Q r f xs

theorem markAll {C : ℝ} {N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (each : ∀P,PrintedOctave N P → onField u N n (fun Q r xs => fraction C N n P Q r f xs)≤octavePrice N) :
    onField u N n (fun Q r xs => if scarce C N n Q r f xs then 1 else 0)≤
      4*(2*(windowRadius N:ℝ)+1)*octavePrice N := by
  let J := exponents N
  let F (s Q r : ℕ) (xs : List (Option ℤ)) := fraction C N n (2^(s-1)) Q r f xs
  have non (s Q r : ℕ) (xs : List (Option ℤ)) : 0≤F s Q r xs :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have guard (s : ℕ) (h : s∈J) : PrintedOctave N (2^(s-1)) :=
    ⟨s,(mem_filter.mp h).1,(mem_filter.mp h).2,rfl⟩
  have h : onField u N n (fun Q r xs => if scarce C N n Q r f xs then 1 else 0)≤
      onField u N n (fun Q r xs => 4*∑s∈J,F s Q r xs) := by
    apply fieldMono
    intro Q _ r _ xs
    split
    · rename_i bad
      obtain ⟨P,⟨s,hs,sp,rfl⟩,few⟩ := bad
      have inc := single_le_sum (f:=fun j => F j Q r xs) (fun j _ => non j Q r xs) (mem_filter.mpr ⟨hs,sp⟩ : s∈J)
      change 1/4<F s Q r xs at few
      change F s Q r xs≤∑j∈J,F j Q r xs at inc
      linarith only [inc,few]
    · exact mul_nonneg (by norm_num) (sum_nonneg (fun j _ => non j Q r xs))
  rw [fieldScale,fieldSum] at h
  have b := sum_le_sum (s:=J) (fun j hj => each _ (guard j hj))
  change (∑j∈J,onField u N n (F j))≤∑_j∈J,octavePrice N at b
  simp only [sum_const,nsmul_eq_mul] at b
  have card : J.card≤2*windowRadius N+1 := by
    have x := card_le_card (filter_subset (fun s : ℕ => 0<s) (Icc (windowCentre N-windowRadius N) (windowCentre N+windowRadius N)))
    rw [Nat.card_Icc] at x
    change (exponents N).card≤_ at x
    dsimp only [J]
    omega
  have price : 0≤octavePrice N := by unfold octavePrice;positivity
  have cr : (J.card:ℝ)≤2*(windowRadius N:ℝ)+1 := by exact_mod_cast card
  exact h.trans ((mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right cr price)) (by norm_num)).trans_eq (by ring))

theorem allPrice : ∀ᶠ N : ℕ in atTop,4*(2*(windowRadius N:ℝ)+1)*octavePrice N≤exp (-(25*ShortDescent.rate N)) := by
  filter_upwards [geometry,FifthOwnSource.prices,eventually_gt_atTop (0:ℕ),Dtop.eventually_ge_atTop (exp 1),
    Dtop.eventually (TiltedLimits.logBudget 400 (by norm_num : (0:ℝ)<13/100))] with N g price np big polynomial
  let R := ShortDescent.rate N
  have dp := zero_lt_one.trans_le g.1
  have rp : 0<R := rpow_pos_of_pos dp _
  have bit := logSize np
  have logN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have bits : (N.size:ℝ)≤3*(D N)^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left g.2.2.2.2 dp.le,one_le_pow₀ (n := 2) g.1]
  have radius : windowRadius N≤N.size := by
    have a := Nat.div_le_self (windowUpperBits N) ((N.size.size)^2)
    have b := Nat.div_le_self (N.size-5) (2*kTop N)
    change windowRadius N≤windowUpperBits N at a
    have t : topBits N≤N.size := (Nat.sub_le _ 1).trans (b.trans (Nat.sub_le _ 5))
    dsimp only [windowUpperBits] at a
    omega
  have wr := (Nat.cast_le.mpr radius : (windowRadius N:ℝ)≤N.size).trans bits
  have lp : 1≤log (D N) := (log_exp (1:ℝ)).symm.trans_le (log_le_log (exp_pos _) big)
  have pref : 336*(D N)^2≤exp R := by
    apply (log_le_log_iff (mul_pos (by norm_num) (sq_pos_of_pos dp)) (exp_pos _)).mp
    rw [log_mul (by norm_num) (sq_pos_of_pos dp).ne',log_pow,log_exp]
    norm_num only [Nat.cast_ofNat]
    change 400*log (D N)≤R at polynomial
    linarith only [lp,polynomial,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<336)]
  have weight : 4*(2*(windowRadius N:ℝ)+1)*12≤exp R := (le_trans (by
    nlinarith only [wr,one_le_pow₀ (n := 2) g.1] : 4*(2*(windowRadius N:ℝ)+1)*12≤336*(D N)^2) pref)
  have tiny : exp (-(64*R))≤exp (-(26*R)) := exp_le_exp.mpr (by linarith only [rp])
  have low : octavePrice N≤12*exp (-(26*R)) := by
    unfold octavePrice
    have w := price.2.2.2.2
    change exp (-(workScale N/200))≤exp (-(64*R)) at w
    change exp (-(workScale N/200))+exp (-(64*R))+(64/7)*exp (-(26*R))≤_
    linarith only [w,tiny,(exp_pos (-(26*R))).le]
  apply (mul_le_mul_of_nonneg_left low (by positivity : 0≤4*(2*(windowRadius N:ℝ)+1))).trans
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right weight (exp_pos _).le).trans_eq
  rw [←exp_add]
  congr 1
  ring

/-- Probability on the single original field of any printed fifth octave
failing the three-quarters test for rational, ordinary and clean counts. -/
theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∃base : BaseFamily N n (M N) F,
      (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p,printedWindow N p →
        ¬actualBad N p Q r → SourceTest N n p Q r (base.form Q r)) ∧
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
        onField (originalSampler N large sp) N n (fun Q r xs => if scarce C N n Q r base.form xs then 1 else 0)≤
          exp (-(25*ShortDescent.rate N)) := by
  obtain ⟨C,C0,orig⟩ := original rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [orig,allPrice] with N orig price
  intro n deg rough F mon ir fd
  obtain ⟨base,good,each⟩ := orig n deg rough F mon ir fd
  exact ⟨base,good,fun large sp => (markAll (originalSampler N large sp) base.form (fun P hp => each P hp large sp)).trans price⟩

end FifthCleanOctaves

#print axioms FifthCleanOctaves.sourceFamily
#print axioms FifthCleanOctaves.ownFailure
#print axioms FifthCleanOctaves.original
#print axioms FifthCleanOctaves.simultaneous
