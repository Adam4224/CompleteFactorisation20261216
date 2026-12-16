module

public import MainTopRecursiveClean

@[expose] public section

/-! Astra 6.2. The actual three counter streams at a usable source
when all recursively bad child labels have been removed on its field. -/
noncomputable section
namespace MainTopRecursiveSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule
open FifthOwnFieldCount FifthSourcePairCase FifthSourceIncidence FifthIncomingAllPrimes
open FifthPrintedStoppedSource (Point Block abortProbability blocks observe)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3300000
set_option maxRecDepth 13000

def cleaned (bad : MainActualRecursiveMass.Mask) (N n p Q r : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  FifthOwnRawSearch.smoothPoints N n p Q r (f Q r) xs \
    lostPoints (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n p Q r (f Q r) xs

theorem fixedCleanStop (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ), n+2=mainDegree N →
    (∀l,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀(b : Polynomial (ZMod 2)), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀base : BaseFamily N n (fieldHeight N) b,
    ∀ (j : Fin 5) (p Q r : ℕ), route j=0 → Tagged N j p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (mask : MainActualRecursiveMass.Mask) (xs : List (Option ℤ)), ¬MainTopRecursiveClean.fails mask N n p Q r base.form xs →
    let D := MainRoutedRaw.domain N j p Q r
    let K := cleaned mask N n p Q r base.form xs
    ∀ {GR GA : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA] {History : Type*}
      (rational : History→Point→GR→FifthPrintedGateWiring.Report)
      (algebraic : History→Point→GR→GA→FifthPrintedGateWiring.Report)
      (completeRow : History→Point→GR→GA→Bool),
    MainRoutedGate.Tails j N n p Q r (base.form Q r) xs K rational algebraic →
    ∀(step : History→Block D (GR×GA)→History) (h : History),
      abortProbability (blocks D (GR×GA))
        (observe N D K
          (MainRoutedGate.sourceCall j N n p Q r (base.form Q r) xs rational algebraic completeRow))
        step N reserve h ≤1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  filter_upwards [MainRoutedTopOwn.fixedSetup rh grh reserve positive,MainRoutedTopOwn.topGeometry,
    MainRoutedRaw.stoppedFirstHit reserve positive,MainRoutedOwn.ownInputs,
    MainRoutedOwn.referencePrice rh,MainRoutedOwn.originalPopulation rh]
    with N count geometry stop inputs refs pop
  intro n deg rough b monic irr bd base j p Q r top tag hQ hr mask xs good D K
    GR fGR nGR GA fGA nGA History rational algebraic completeRow tails step h
  obtain ⟨wid,cut⟩ := geometry j top
  let f := base.form Q r
  let m := MainRoutedRaw.μ N n j p Q r f
  let Z := MainRoutedRaw.ordinaryPoints N n j p Q r f xs
  have own : ¬FifthCleanOctaves.ownBad N n p Q r f xs := fun e => good (Or.inl e)
  have ownImp : actualBad N p Q r ∨
      FifthCleanOctaves.μ N n p Q r f/2 <
        |DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs-FifthCleanOctaves.μ N n p Q r f| →
      False := own
  have rat : ¬actualBad N p Q r := fun e => ownImp (Or.inl e)
  have rat' : ¬bad (mesh N) (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p Q r := by
    rw [wid]
    exact rat
  have c := count n deg rough b monic irr bd base j p Q r top tag hQ hr rat'
  have mp : 0<m := (mul_pos (by norm_num) (exp_pos _)).trans_le c.1
  have mEq : m=FifthCleanOctaves.μ N n p Q r f := MainRoutedTopOwn.meanIdentity wid cut n p Q r f
  have zEq : Z=FifthOwnRawSearch.smoothPoints N n p Q r f xs := by
    simp only [Z,MainRoutedRaw.ordinaryPoints,MainRoutedRaw.rationalPoints,
      FifthOwnRawSearch.smoothPoints,actualPoints,wid,cut]
  have short : |(Z.card:ℝ)-m|≤m/2 := by
    rw [MainRoutedTopOwn.tapeIdentity wid cut n p Q r f xs,mEq]
    exact le_of_not_gt (fun e => ownImp (Or.inr e))
  have up : (Z.card:ℝ)≤3*m/2 := by linarith only [(abs_le.mp short).2]
  have lower : m/4≤(K.card:ℝ) := by
    rw [mEq]
    exact le_of_not_gt (fun e => good (Or.inr e))
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra no
    have e : Z=∅ := by simp only [Z,MainRoutedRaw.ordinaryPoints,if_neg no]
    have z0 : (Z.card:ℝ)=0 := by rw [e,card_empty,Nat.cast_zero]
    linarith only [(abs_le.mp short).1,z0,mp]
  have sub : K⊆Z := by
    rw [zEq]
    exact Finset.sdiff_subset
  obtain ⟨_,_,_,qguard,_,_,_,_,_,_,_,_,_,_,_⟩ := inputs j p tag
  have pQ : p<Q := ((le_max_left _ _).trans ((le_max_left _ _).trans qguard)).trans_lt
    (fieldPrimeData hQ).2.1
  have mR : reference (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p/2≤
      (MainRoutedRaw.rationalPoints N j p Q r).card := by
    simpa only [MainRoutedRaw.rationalPoints] using ((pop j p tag).2.1 Q hQ r hr rat').1
  have gates := MainRoutedGate.gates tag.1 hQ hr pQ f xs done K sub rational algebraic
    completeRow tails
  with_reducible
    exact stop j p Q r n tag hQ hr f xs K sub (refs j p tag) mR c.2.1 up lower _ step h gates


end MainTopRecursiveSearch
#print axioms MainTopRecursiveSearch.fixedCleanStop
