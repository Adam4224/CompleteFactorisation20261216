module

public import MainTopRecursivePrice

@[expose] public section

/-! Astra 6.2. All smooth points reaching a recursively bad prime are
debited before counting usable source tags of either top window. -/
noncomputable section
namespace MainTopRecursiveClean
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule
open FifthOwnFieldCount FifthSourcePairCase FifthSourceIncidence FifthIncomingAllPrimes
open MainRoutedRational (lowEdge)
open FifthOwnRawSearch
open FifthCleanOctaves (SourceTest onField fieldMono fieldScale fieldSum ownBad ownFailure μ)
open MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3600000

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

def cleanCount (bad : Mask) (N n p Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  ((smoothPoints N n p Q r (f Q r) xs \ lostPoints (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n p Q r (f Q r) xs).card:ℝ)

def fails (bad : Mask) (N n p Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  ownBad N n p Q r (f Q r) xs ∨ cleanCount bad N n p Q r f xs<μ N n p Q r (f Q r)/4

def fraction (bad : Mask) (N n P Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  (((sourcePrimes P).filter (fun p => fails bad N n p Q r f xs)).card:ℝ)/(sourcePrimes P).card

private theorem perPrime {bad : Mask} {N n p Q r : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (positive : 0<threshold N p)
    (test : ¬actualBad N p Q r → SourceTest N n p Q r (f Q r)) :
    (if fails bad N n p Q r f xs then (1:ℝ) else 0)≤
    (if ownBad N n p Q r (f Q r) xs then 1 else 0)+
      (64/7)*((lostPoints (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n p Q r (f Q r) xs).card:ℝ)/threshold N p := by
  let L : ℝ := (lostPoints (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n p Q r (f Q r) xs).card
  have non : 0≤(64/7:ℝ)*L/threshold N p := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) positive.le
  change _≤_+(64/7)*L/threshold N p
  by_cases o : ownBad N n p Q r (f Q r) xs
  · have fail : fails bad N n p Q r f xs := Or.inl o
    simp only [if_pos fail,if_pos o];linarith only [non]
  · simp only [if_neg o,zero_add]
    split
    · rename_i fail
      have c := fail.resolve_left o
      have rat := fun a => o (Or.inl a)
      have t := le_of_not_gt (fun a => o (Or.inr a))
      have lo := lossGap (test rat).1 t c
      have e : L=DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p (f Q r)) xs-
          cleanCount bad N n p Q r f xs := lostCard _ _ _ _ _ _ _ _ _
      apply (le_div_iff₀ positive).mpr
      linarith only [e,lo]
    · exact non

theorem cleanMean {bad : Mask} {N n P : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (u : Sampler) (test : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p∈sourcePrimes P,
      ¬actualBad N p Q r → SourceTest N n p Q r (f Q r))
    (pos : ∀p∈sourcePrimes P,0<threshold N p)
    (own : ∀p∈sourcePrimes P,onField u N n (fun Q r xs => if ownBad N n p Q r (f Q r) xs then 1 else 0)≤
      exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N)))
    (cap : originalLoss u (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n P f≤(D N)^(-(IntegerInputScales.B N)))
    (hn : (sourcePrimes P).Nonempty) :
    onField u N n (fun Q r xs => fraction bad N n P Q r f xs)≤
      exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N))+(64/7)*(D N)^(-(IntegerInputScales.B N)) := by
  let T := sourcePrimes P
  let a := (1:ℝ)/(T.card:ℝ)
  let w (p Q r : ℕ) (xs : List (Option ℤ)) : ℝ := if ownBad N n p Q r (f Q r) xs then 1 else 0
  let L (Q r : ℕ) := loss (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n P Q r (f Q r)
  let t := exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N))
  have hp : 0<(T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have ap : 0<a := div_pos zero_lt_one hp
  have h : onField u N n (fun Q r xs => fraction bad N n P Q r f xs)≤
    onField u N n (fun Q r xs => a*(∑p∈T,w p Q r xs)+(64/7)*L Q r xs) := by
    apply fieldMono
    intro Q hQ r hr xs
    have est := sum_le_sum (s:=T) (fun p h => perPrime (bad:=bad) f xs (pos p h) (test Q hQ r hr p h))
    let b (p : ℕ) : ℝ := (lostPoints (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n p Q r (f Q r) xs).card/threshold N p
    have id : fraction bad N n P Q r f xs=a*(∑p∈T,if fails bad N n p Q r f xs then (1:ℝ) else 0) := by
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

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (b n : ℕ),route j=0 → Bands N j b → (deg : n+2=mainDegree N) →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A := asInternal deg monic irr fd base
      let u := originalSampler N large sp
      let bad := failedTree A N.size.size (firstBits N)
      onField u N n (fun Q r xs=>fraction bad N n (lowEdge b) Q r base.form xs)≤
        exp (-(workScale N/200))+exp (-(64*ShortDescent.rate N))+(64/7)*(D N)^(-B N) := by
  filter_upwards [MainTopRecursivePrice.original rh grh,MainRoutedTopClean.sourceTest rh grh,
    FifthIncomingPooledBudget.parentDenominatorLower rh,MainRoutedTopNormalization.bandTags,
    fifthSourceOriginalLaw rh,densityPrice rh,MainRoutedTopOwn.shape rh]
    with N budget tests den tags pop dens shape
  intro j b n top band degree rough F monic irr fd base large sp A u bad
  have test := tests n degree rough F monic irr fd base
  let P := lowEdge b
  obtain ⟨hn,tag⟩ := tags j b band
  have pos (p : ℕ) (hp : p∈sourcePrimes P) : 0<threshold N p :=
    mul_pos ((pop p (tag p hp).1.1 (tag p hp).2).1.positive) dens.1
  apply cleanMean base.form u
    (fun Q hQ r hr p hp => test Q hQ r hr p (tag p hp).1.1 (tag p hp).2) pos
  · intro p hp
    exact ownFailure base.form large sp den.2.2.1
      (fun Q hQ r hr => test Q hQ r hr p (tag p hp).1.1 (tag p hp).2) (shape p (tag p hp).1.1 (tag p hp).2).1
  · exact budget j b n top band degree rough F monic irr fd base large sp
  · exact hn

end MainTopRecursiveClean
#print axioms MainTopRecursiveClean.original
