module

public import MainRoutedEarlyTree
public import MainRoutedEarlyOwnReference
public import FifthCleanOctaves
public import MainRoutedGate
public import MainRoutedOwnTail

@[expose] public section

/-! Astra 6.2. Transfer a complete-band debit on the original field to the
fraction of tags that can supply a verified source row and usable children. -/
noncomputable section
namespace MainRoutedEarlyClean

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open MainRoutedEarlyIncidence MainRoutedEarlyNormalization MainRoutedEarlyTree
open MainActualRecursiveMass MainActualRecursiveTree
open FifthCleanOctaves (onField fieldMono fieldScale fieldSum)
open OriginalMainLocalCount (BaseFamily fieldForm)
open scoped Classical Topology BigOperators

set_option maxRecDepth 13000
set_option maxHeartbeats 8500000

def rationalBad (N : ℕ) (j : Fin 5) (p Q r : ℕ) : Prop :=
  bad (mesh N) (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p Q r

def ownBad (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : Prop :=
  rationalBad N j p Q r ∨ MainRoutedRaw.μ N n j p Q r f/2<
    |((MainRoutedRaw.ordinaryPoints N n j p Q r f xs).card:ℝ)-MainRoutedRaw.μ N n j p Q r f|

def cleanPoints (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (bad : Mask) (xs : List (Option ℤ)) : Finset (ℕ×ℕ) :=
  MainRoutedRaw.ordinaryPoints N n j p Q r f xs \
    lostPoints (fun q : Child N j => q.val) (fun q=>bad q.val) N n j p Q r f xs

def fails (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (bad : Mask) (xs : List (Option ℤ)) : Prop :=
  ownBad N n j p Q r f xs ∨ (cleanPoints N n j p Q r f bad xs).card<MainRoutedRaw.μ N n j p Q r f/4

def fraction (N n : ℕ) (j : Fin 5) (P Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (bad : Mask) (xs : List (Option ℤ)) : ℝ :=
  (((sourcePrimes P).filter (fun p => fails N n j p Q r f bad xs)).card:ℝ)/(sourcePrimes P).card

def lossConstant : ℝ := (64/7)*AuxiliaryOuterBand.factor 1

theorem meanAtReference {N n : ℕ} {j : Fin 5} {p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (rat : ownRational N j p/2≤(MainRoutedRaw.rationalPoints N j p Q r).card)
    (d0 : 0≤MainRoutedEarlyNormalization.density N j 1)
    (scalar : ∀v∈MainRoutedRaw.rationalPoints N j p Q r,
      MainRoutedEarlyNormalization.density N j 1≤AuxiliaryOuterBand.factor 1*MainRoutedOwnNative.density N j Q r v)
    (native : (7/8:ℝ)*(∑v∈MainRoutedRaw.rationalPoints N j p Q r,MainRoutedOwnNative.density N j Q r v)≤
      MainRoutedRaw.μ N n j p Q r f) :
    threshold N j p≤(16/7)*AuxiliaryOuterBand.factor 1*MainRoutedRaw.μ N n j p Q r f := by
  have F : 0≤AuxiliaryOuterBand.factor 1 := (exp_pos _).le.trans (le_max_left _ _)
  have a := mul_le_mul_of_nonneg_right rat d0
  have b := sum_le_sum scalar
  rw [sum_const,nsmul_eq_mul,←mul_sum] at b
  have c := mul_le_mul_of_nonneg_left native (mul_nonneg (by norm_num : (0:ℝ)≤16/7) F)
  unfold threshold
  nlinarith only [a,b,c]

theorem perTag {N n : ℕ} {j : Fin 5} {p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (bad : Mask) (xs : List (Option ℤ)) (τ0 : 0<threshold N j p)
    (size : ¬rationalBad N j p Q r →
      threshold N j p≤(16/7)*AuxiliaryOuterBand.factor 1*MainRoutedRaw.μ N n j p Q r f) :
    (if fails N n j p Q r f bad xs then (1:ℝ) else 0)≤
      (if ownBad N n j p Q r f xs then 1 else 0)+lossConstant*
        (lostPoints (fun q : Child N j => q.val) (fun q=>bad q.val) N n j p Q r f xs).card/threshold N j p := by
  let Z := MainRoutedRaw.ordinaryPoints N n j p Q r f xs
  let L := lostPoints (fun q : Child N j => q.val) (fun q=>bad q.val) N n j p Q r f xs
  let C := cleanPoints N n j p Q r f bad xs
  let m := MainRoutedRaw.μ N n j p Q r f
  have c0 : 0≤lossConstant := mul_nonneg (by norm_num) ((exp_pos _).le.trans (le_max_left _ _))
  have payment : 0≤lossConstant*(L.card:ℝ)/threshold N j p :=
    div_nonneg (mul_nonneg c0 (Nat.cast_nonneg _)) τ0.le
  change _≤_+lossConstant*(L.card:ℝ)/threshold N j p
  by_cases o : ownBad N n j p Q r f xs
  · have fail : fails N n j p Q r f bad xs := Or.inl o
    rw [if_pos fail,if_pos o]
    linarith only [payment]
  · rw [if_neg o,zero_add]
    split
    · rename_i badTag
      have bulk : (C.card:ℝ)<m/4 := badTag.resolve_left o
      have rat : ¬rationalBad N j p Q r := fun x => o (Or.inl x)
      have tail : |(Z.card:ℝ)-m|≤m/2 := le_of_not_gt (fun x => o (Or.inr x))
      have their : threshold N j p≤(16/7)*AuxiliaryOuterBand.factor 1*m := size rat
      have subset : L⊆Z := by
        intro v hv
        simp only [L,lostPoints,mem_filter] at hv
        exact hv.1
      have sizes : C.card+L.card=Z.card := card_sdiff_add_card_eq_card subset
      have e : (C.card:ℝ)+L.card=Z.card := by exact_mod_cast sizes
      have l : m/4≤(L.card:ℝ) := by linarith only [bulk,(abs_le.mp tail).1,e]
      apply (le_div_iff₀ τ0).mpr
      rw [one_mul]
      exact their.trans (by
        have a := mul_le_mul_of_nonneg_left l c0
        simpa only [lossConstant] using (show (16/7:ℝ)*AuxiliaryOuterBand.factor 1*m≤lossConstant*L.card by
          unfold lossConstant at a ⊢
          linarith only [a]))
    · exact payment

private theorem fieldAdd (u : Sampler) (N n : ℕ) (f g : ℕ→ℕ→List (Option ℤ)→ℝ) :
    onField u N n (fun Q r xs => f Q r xs+g Q r xs)=onField u N n f+onField u N n g := by
  let F (i : Bool) (Q r : ℕ) (xs : List (Option ℤ)) := if i=true then f Q r xs else g Q r xs
  simpa [F,Fintype.univ_bool] using fieldSum (univ : Finset Bool) u N n F

theorem fractionBound {N n P : ℕ} {j : Fin 5} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Mask) (hP : (sourcePrimes P).Nonempty) (ownErr treeErr : ℝ)
    (pos : ∀p∈sourcePrimes P,0<threshold N j p)
    (size : ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),∀p∈sourcePrimes P,
      ¬rationalBad N j p Q r →
      threshold N j p≤(16/7)*AuxiliaryOuterBand.factor 1*MainRoutedRaw.μ N n j p Q r (f Q r))
    (own : ∀p∈sourcePrimes P,onField u N n (fun Q r xs => if ownBad N n j p Q r (f Q r) xs then 1 else 0)≤ownErr)
    (tree : originalLoss u (fun q : Child N j => q.val) (fun q=>bad q.val) N n j P f≤treeErr) :
    onField u N n (fun Q r xs => fraction N n j P Q r (f Q r) bad xs)≤ownErr+lossConstant*treeErr := by
  let U := sourcePrimes P
  let a : ℝ := 1/U.card
  let w (p Q r : ℕ) (xs : List (Option ℤ)) : ℝ := if ownBad N n j p Q r (f Q r) xs then 1 else 0
  let L (Q r : ℕ) := rawLoss (fun q : Child N j => q.val) (fun q=>bad q.val) N n j P Q r (f Q r)
  have hp : 0<(U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hP)
  have ap : 0<a := div_pos zero_lt_one hp
  have c0 : 0≤lossConstant := mul_nonneg (by norm_num) ((exp_pos _).le.trans (le_max_left _ _))
  have h : onField u N n (fun Q r xs => fraction N n j P Q r (f Q r) bad xs)≤
    onField u N n (fun Q r xs => a*(∑p∈U,w p Q r xs)+lossConstant*L Q r xs) := by
    apply fieldMono
    intro Q hQ r hr xs
    have est := sum_le_sum (s:=U) (fun p hp => perTag (f Q r) bad xs (pos p hp) (size Q hQ r hr p hp))
    let b (p : ℕ) : ℝ := (lostPoints (fun q : Child N j => q.val) (fun q=>bad q.val) N n j p Q r (f Q r) xs).card/
      threshold N j p
    have id : fraction N n j P Q r (f Q r) bad xs=a*(∑p∈U,if fails N n j p Q r (f Q r) bad xs then (1:ℝ) else 0) := by
      dsimp only [fraction,a,U]
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      ring
    have cost : L Q r xs=a*(∑p∈U,b p) := by
      dsimp only [L,rawLoss]
      rw [mul_sum]
      exact sum_congr rfl (fun p _ => by dsimp only [a,b,U]; ring)
    rw [id,cost]
    apply (mul_le_mul_of_nonneg_left est ap.le).trans_eq
    simp only [sum_add_distrib,w,mul_div_assoc,←mul_sum,b]
    ring
  have scaled : a*(∑p∈U,onField u N n (w p))≤ownErr := by
    have bound := sum_le_sum (s:=U) (fun p hp => own p hp)
    have b := mul_le_mul_of_nonneg_left bound ap.le
    change a*(∑p∈U,onField u N n (w p))≤a*(∑_p∈U,ownErr) at b
    exact b.trans_eq (by simp [a,nsmul_eq_mul,hp.ne'])
  rw [fieldAdd,fieldScale,fieldSum,fieldScale] at h
  exact h.trans (add_le_add scaled (mul_le_mul_of_nonneg_left tree c0))

def bandPrice (N : ℕ) : ℝ := (D N)^(-3*B N)+lossConstant*(D N)^(-(11/4:ℝ)*B N)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=mainDegree N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀ (A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      ∀(j : Fin 5) (s : ℕ),j.val<3 → Bands N j s →
      let bad := failedTree A N.size.size (childStep N j)
      onField (originalSampler N large sp) N n
        (fun Q r xs => fraction N n j (lowEdge s) Q r (fieldForm A Q r) bad xs)≤bandPrice N := by
  filter_upwards [MainRoutedEarlyTree.boundedRecursive rh grh,MainRoutedOwnTail.originalOnField rh grh,
    MainRoutedOwnTail.onGood rh grh,MainRoutedEarlyOwnReference.commonLower rh grh,
    MainRoutedTopNormalization.bandTags,MainRoutedEarlyNormalization.actual rh,
    MainRoutedOwn.originalPopulation rh] with N tree own meansAt lower tags normalize rational
  intro n deg rough A large sp j s early band bad
  let u := originalSampler N large sp
  let f := fieldForm A
  obtain ⟨someTag,tag⟩ := tags j s band
  obtain ⟨_,_,density0,pos,_,_⟩ := normalize j s 1 early band (by decide)
    (Nat.one_le_of_lt (Nat.pow_pos (by decide)))
  apply fractionBound u f bad someTag _ _ (fun p hp => (pos p hp).1) _ _
    (tree j s n early band deg rough A large sp)
  · intro Q hQ r hr p hp good
    have rat := ((rational j p (tag p hp).1).2.1 Q hQ r hr good).1
    have means := meansAt n j p Q r deg early (tag p hp).1 rough hQ hr good (A Q hQ r hr)
    dsimp only [f]
    rw [OriginalMainLocalCount.fieldForm_at A hQ hr]
    exact meanAtReference _ rat density0.le (lower j s p early band hp Q hQ r hr) means.1
  · intro p hp
    exact own n j p deg early (tag p hp).1 rough A large sp

def bands (N : ℕ) : Finset (Σ _ : Fin 5,ℕ) :=
  ((univ : Finset (Fin 5)).filter (fun j => j.val<3)).sigma
    (fun j => Icc (centre N j-radius N j) (centre N j+radius N j))

theorem bandsMem {N : ℕ} {j : Fin 5} {s : ℕ} :
    Sigma.mk j s∈bands N ↔ j.val<3 ∧ Bands N j s := by simp [bands,Bands]

theorem bandsCard (N : ℕ) : (bands N).card≤3*(2*N.size+1) := by
  have e : topBits N≤N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have r (j : Fin 5) : radius N j≤N.size := by
    have p : (j.val+1)^2≤36 := (show ∀a : Fin 5, (a.val+1)^2≤36 by decide) j
    have c : (j.val+1)^2 * topBits N≤36*topBits N := Nat.mul_le_mul_right _ p
    have a : tagBits N j≤topBits N := by dsimp only [tagBits]; omega
    exact (Nat.div_le_self _ _).trans (a.trans e)
  have count (j : Fin 5) : (Icc (centre N j-radius N j) (centre N j+radius N j)).card≤2*N.size+1 := by
    rw [Nat.card_Icc]
    have := r j
    omega
  let J := (univ : Finset (Fin 5)).filter (fun j => j.val<3)
  have jc : J.card=3 := by decide
  change (J.sigma _).card≤_
  rw [card_sigma]
  exact (sum_le_sum (fun j _ => count j)).trans_eq (by simp [jc])

def scarce {N n : ℕ} (A : BaseFamily N n) (Q r : ℕ) (xs : List (Option ℤ)) : Prop :=
  ∃ i∈bands N, (1/4:ℝ)<fraction N n i.1 (lowEdge i.2) Q r (fieldForm A Q r)
    (failedTree A N.size.size (childStep N i.1)) xs

theorem cleanTagShare {N n Q r : ℕ} (A : BaseFamily N n) (xs : List (Option ℤ))
    (valid : ¬scarce A Q r xs) {j : Fin 5} {s : ℕ} (early : j.val<3) (band : Bands N j s)
    (nonempty : (sourcePrimes (lowEdge s)).Nonempty) :
    let U := sourcePrimes (lowEdge s)
    let K := U.filter (fun p => ¬fails N n j p Q r (fieldForm A Q r)
      (failedTree A N.size.size (childStep N j)) xs)
    (3/4:ℝ)≤(K.card:ℝ)/U.card := by
  intro U K
  let bad := failedTree A N.size.size (childStep N j)
  let Z := U.filter (fun p => fails N n j p Q r (fieldForm A Q r) bad xs)
  have cap : (Z.card:ℝ)/U.card≤1/4 := le_of_not_gt (fun h =>
    valid ⟨⟨j,s⟩,bandsMem.mpr ⟨early,band⟩,h⟩)
  have pos : 0<(U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have comp : U\Z=K := by
    ext p
    refine Finset.mem_sdiff.trans ?_
    simp only [K,Z,bad,mem_filter]
    tauto
  have counts : K.card+Z.card=U.card := by
    rw [←comp]
    have hz : Z⊆U := by
      intro p hp
      simp only [Z,mem_filter] at hp
      exact hp.1
    exact card_sdiff_add_card_eq_card hz
  have counts' : (K.card:ℝ)+Z.card=U.card := by exact_mod_cast counts
  exact (le_div_iff₀ pos).mpr (by linarith only [counts',(div_le_iff₀ pos).mp cap])

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀ (A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      onField (originalSampler N large sp) N n
        (fun Q r xs => if scarce A Q r xs then 1 else 0)≤(D N)^(-2*B N) := by
  filter_upwards [original rh grh,geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 4,
    Dtop.eventually_ge_atTop (84*(1+lossConstant)),eventually_gt_atTop (0:ℕ)] with N base geo hB large np
  intro n deg rough A bits sp
  let u := originalSampler N bits sp
  let J := bands N
  let F (i : Σ _ : Fin 5,ℕ) (Q r : ℕ) (xs : List (Option ℤ)) := fraction N n i.1 (lowEdge i.2) Q r
    (fieldForm A Q r) (failedTree A N.size.size (childStep N i.1)) xs
  have non (i : Σ _ : Fin 5,ℕ) (Q r : ℕ) (xs : List (Option ℤ)) : 0≤F i Q r xs :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bound : onField u N n (fun Q r xs => if scarce A Q r xs then 1 else 0)≤
      4*∑i∈J,onField u N n (F i) := by
    rw [←fieldSum,←fieldScale]
    apply fieldMono
    intro Q _ r _ xs
    split
    · rename_i yes
      obtain ⟨i,hi,h⟩ := yes
      have inc := single_le_sum (f:=fun i => F i Q r xs) (fun i _ => non i Q r xs) hi
      change (1/4:ℝ)<F i Q r xs at h
      linarith only [inc,h]
    · exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ => non i Q r xs))
  have joint := sum_le_sum (s:=J) (fun i hi => base n deg rough A bits sp i.1 i.2 (bandsMem.mp hi).1 (bandsMem.mp hi).2)
  have d0 := zero_lt_one.trans_le geo.1
  have C0 : 0≤lossConstant := mul_nonneg (by norm_num) ((exp_pos _).le.trans (le_max_left _ _))
  have price0 : 0≤bandPrice N := add_nonneg (rpow_nonneg d0.le _) (mul_nonneg C0 (rpow_nonneg d0.le _))
  have c : (J.card:ℝ)≤3*(2*(N.size:ℝ)+1) := by exact_mod_cast bandsCard N
  have bit := logSize np
  have logN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have size : (N.size:ℝ)≤3*(D N)^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left geo.2.2.2.2 d0.le,one_le_pow₀ (n := 2) geo.1]
  have cardPaid : 4*(J.card:ℝ)≤84*(D N)^2 := by
    nlinarith only [c,size,one_le_pow₀ (n := 2) geo.1]
  have e := rpow_le_rpow_of_exponent_le geo.1 (show -3*B N≤-(11/4:ℝ)*B N by linarith only [hB])
  have pp : bandPrice N≤(1+lossConstant)*(D N)^(-(11/4:ℝ)*B N) := by
    unfold bandPrice
    linarith only [e]
  have flat : 4*(J.card:ℝ)*bandPrice N≤(D N)^(-2*B N) := calc
    _ ≤ (84*(D N)^2)*((1+lossConstant)*(D N)^(-(11/4:ℝ)*B N)) :=
      mul_le_mul cardPaid pp price0 (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = (84*(1+lossConstant))*((D N)^2*(D N)^(-(11/4:ℝ)*B N)) := by ring
    _ ≤ (D N)*((D N)^2*(D N)^(-(11/4:ℝ)*B N)) :=
      mul_le_mul_of_nonneg_right large (mul_nonneg (sq_nonneg _) (rpow_nonneg d0.le _))
    _ ≤ _ := by
      rw [←rpow_natCast,←rpow_add d0]
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add d0]
      apply rpow_le_rpow_of_exponent_le geo.1
      norm_num
      linarith only [hB]
  simp only [sum_const,nsmul_eq_mul] at joint
  exact bound.trans ((mul_le_mul_of_nonneg_left joint (by norm_num)).trans
    ((show 4*((J.card:ℝ)*bandPrice N)=4*(J.card:ℝ)*bandPrice N by ring).le.trans flat))

open FifthPrintedStoppedSource (Point Block abortProbability blocks observe)

theorem fixedCleanStop (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=mainDegree N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) → ∀A : BaseFamily N n,
      ∀ (j : Fin 5) (p Q r : ℕ),j.val<3 → Tagged N j p →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀ (xs : List (Option ℤ)),
      let f := fieldForm A Q r
      let bad := failedTree A N.size.size (childStep N j)
      ¬fails N n j p Q r f bad xs →
      let U := MainRoutedRaw.domain N j p Q r
      let K := cleanPoints N n j p Q r f bad xs
      ∀ {GR GA : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA] {History : Type*}
        (rational : History→Point→GR→FifthPrintedGateWiring.Report)
        (algebraic : History→Point→GR→GA→FifthPrintedGateWiring.Report),
      MainRoutedGate.Tails j N n p Q r f xs K rational algebraic →
      ∀(step : History→Block U (GR×GA)→History) (h : History),
        abortProbability (blocks U (GR×GA))
          (observe N U K (MainRoutedGate.sourceCall j N n p Q r f xs rational algebraic (fun _ _ _ _ => false)))
          step N reserve h≤1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  let δ := MainRoutedRaw.lossReserve reserve
  have δp : 0<δ := lt_min (by norm_num) (div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr positive)) (by norm_num))
  filter_upwards [MainRoutedOwnTail.onGood rh grh,
    MainRoutedEarlyOwnReference.sharpOwnPoint rh (δ/2) (half_pos δp),
    MainRoutedRaw.stoppedFirstHit reserve positive,MainRoutedOwn.ownInputs,
    MainRoutedOwn.referencePrice rh,MainRoutedOwn.originalPopulation rh,
    timeTop.eventually_ge_atTop ((-log (7/8:ℝ))/(δ/2))] with N own sharp stop inputs refs pop large
  intro n deg rough A j p Q r early tag hQ hr xs f bad good U K
    GR _ _ GA _ _ History rational algebraic tails step h
  let R := MainRoutedRaw.rationalPoints N j p Q r
  let Z := MainRoutedRaw.ordinaryPoints N n j p Q r f xs
  let m := MainRoutedRaw.μ N n j p Q r f
  have rat : ¬rationalBad N j p Q r := fun x => good (Or.inl (Or.inl x))
  have short : |(Z.card:ℝ)-m|≤m/2 := le_of_not_gt (fun x => good (Or.inl (Or.inr x)))
  have clean : m/4≤(K.card:ℝ) := le_of_not_gt (fun x => good (Or.inr x))
  have up : (Z.card:ℝ)≤3*m/2 := by linarith only [(abs_le.mp short).2]
  obtain ⟨ratp,each,_,_,_,_⟩ := pop j p tag
  have many : reference (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p/2≤
      (MainRoutedRaw.rationalPoints N j p Q r).card := (each Q hQ r hr rat).1
  have mp : 0<(R.card:ℝ) := (half_pos ratp).trans_le many
  have μ : (7/8:ℝ)*(∑v∈R,MainRoutedOwnNative.density N j Q r v)≤m := by
    dsimp only [m,f]
    rw [OriginalMainLocalCount.fieldForm_at A hQ hr]
    exact (own n j p Q r deg early tag rough hQ hr rat (A Q hQ r hr)).1
  have a := sum_le_sum (s:=R) (fun v hv => sharp j p Q r early tag.1 hQ hr v hv)
  simp only [sum_const,nsmul_eq_mul] at a
  have paid : exp (-(MainRoutedRaw.algebraicLoss reserve*H N))≤
      (7/8:ℝ)*exp (-((5063/15000+δ/2)*H N)) := by
    rw [←exp_log (by norm_num : (0:ℝ)<7/8),←exp_add,exp_le_exp]
    have comp := (div_le_iff₀ (half_pos δp)).mp large
    change -( (5063/15000+δ)*H N)≤_
    linarith only [comp]
  have algebraicPrice : (R.card:ℝ)*exp (-(MainRoutedRaw.algebraicLoss reserve*H N))≤m := by
    have pay := mul_le_mul_of_nonneg_left paid mp.le
    have b := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤7/8)
    exact pay.trans ((by ring : (R.card:ℝ)*((7/8:ℝ)*exp (-((5063/15000+δ/2)*H N)))=
      (7/8:ℝ)*((R.card:ℝ)*exp (-((5063/15000+δ/2)*H N)))).le.trans (b.trans μ))
  have mpos : 0<m := (mul_pos mp (exp_pos _)).trans_le algebraicPrice
  have sub : K⊆Z := Finset.sdiff_subset
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra no
    have e : Z=∅ := by simp only [Z,MainRoutedRaw.ordinaryPoints,if_neg no]
    have z0 : (Z.card:ℝ)=0 := by rw [e,card_empty,Nat.cast_zero]
    linarith only [(abs_le.mp short).1,z0,mpos]
  obtain ⟨_,_,_,qguard,_,_,_,_,_,_,_,_,_,_,_⟩ := inputs j p tag
  have pQ : p<Q := ((le_max_left _ _).trans ((le_max_left _ _).trans qguard)).trans_lt
    (fieldPrimeData hQ).2.1
  have gates := MainRoutedGate.gates tag.1 hQ hr pQ f xs done K sub rational algebraic
    (fun _ _ _ _ => false) tails
  with_reducible
    exact stop j p Q r n tag hQ hr f xs K sub (refs j p tag) many algebraicPrice up clean _ step h gates

#print axioms MainRoutedEarlyClean.meanAtReference
#print axioms MainRoutedEarlyClean.fractionBound
#print axioms MainRoutedEarlyClean.original
#print axioms MainRoutedEarlyClean.cleanTagShare
#print axioms MainRoutedEarlyClean.simultaneous
#print axioms MainRoutedEarlyClean.fixedCleanStop
end MainRoutedEarlyClean
