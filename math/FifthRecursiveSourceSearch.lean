module

public import FifthRecursiveSourceExecution
public import MainTopRecursiveClean

@[expose] public section

/-! Astra 6.2. Complete actual recursive fifth-source candidates before
pricing the three stopped streams. -/
noncomputable section
namespace FifthRecursiveSourceSearch
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization MainRoutedSchedule MainTopRecursiveSearch
open MainActualRecursiveTree MainActualRecursiveMass MainInternalDepthFirst MainInternalChildLoop
open FifthPrintedStoppedSource FifthRecursiveSourceChildren FifthRecursiveSourceExecution
open FifthPrintedGateWiring (Report TreeResult accepts globalFactor incompleteTrees rationalArgument algebraicArgument)
open MainParentChildIncidences (tapeForm)
open FifthOwnRawSearch (rankSpace)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 7800000
universe u

theorem fifthPrices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ), n+2=mainDegree N →
    (∀l,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀(b : Polynomial (ZMod 2)), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) b,
    ∀ (p Q r : ℕ), printedWindow N p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (mask : Mask) (xs : List (Option ℤ)), ¬MainTopRecursiveClean.fails mask N n p Q r base.form xs →
    let K := cleaned mask N n p Q r base.form xs
    let D := MainRoutedRaw.domain N 4 p Q r
    let S := MainRoutedRaw.rationalPoints N 4 p Q r
    let Z := MainRoutedRaw.ordinaryPoints N n 4 p Q r (base.form Q r) xs
    xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) ∧
      p<Q ∧ K⊆Z ∧ S⊆D ∧ Z⊆S ∧
      S.card≤4*algebraicInverse reserve N*K.card ∧
      Z.card≤16*K.card ∧
      rankSpace D.card≤256*rawInverse reserve N*K.card := by
  filter_upwards [MainRoutedTopOwn.fixedSetup rh grh reserve positive,MainRoutedTopOwn.topGeometry,
    MainRoutedRaw.quotaPrices reserve positive,MainRoutedOwn.referencePrice rh,MainRoutedOwn.originalPopulation rh]
    with N count geometry price refs pop
  intro n deg rough b monic irr bd base p Q r win hQ hr mask xs good K D S Z
  have tag := (fifthTag N p).mpr win
  have top : route (4:Fin 5)=0 := by decide
  obtain ⟨wid,cut⟩ := geometry 4 top
  let f := base.form Q r
  let m := MainRoutedRaw.μ N n 4 p Q r f
  have own : ¬FifthCleanOctaves.ownBad N n p Q r f xs := fun e=>good (Or.inl e)
  have ownImp : actualBad N p Q r ∨
      FifthCleanOctaves.μ N n p Q r f/2 <
        |DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs-FifthCleanOctaves.μ N n p Q r f| →
      False := own
  have rat : ¬actualBad N p Q r := fun e=>ownImp (Or.inl e)
  have rat' : ¬bad (mesh N) (rationalCutoff N) (fieldHeight N) (sourceWidth N 4) p Q r := by
    rw [wid]
    exact rat
  have c := count n deg rough b monic irr bd base 4 p Q r top tag hQ hr rat'
  have mp : 0<m := (mul_pos (by norm_num) (exp_pos _)).trans_le c.1
  have mEq : m=FifthCleanOctaves.μ N n p Q r f := MainRoutedTopOwn.meanIdentity wid cut n p Q r f
  have zEq : Z=FifthOwnRawSearch.smoothPoints N n p Q r f xs := by
    simp only [Z,MainRoutedRaw.ordinaryPoints,MainRoutedRaw.rationalPoints,
      FifthOwnRawSearch.smoothPoints,actualPoints,wid,cut,f]
  have short : |(Z.card:ℝ)-m|≤m/2 := by
    rw [MainRoutedTopOwn.tapeIdentity wid cut n p Q r f xs,mEq]
    exact le_of_not_gt (fun e=>ownImp (Or.inr e))
  have up : (Z.card:ℝ)≤3*m/2 := by linarith only [(abs_le.mp short).2]
  have lower : m/4≤(K.card:ℝ) := by
    rw [mEq]
    exact le_of_not_gt (fun e=>good (Or.inr e))
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra no
    have e : Z=∅ := by simp only [Z,MainRoutedRaw.ordinaryPoints,if_neg no]
    have z0 : (Z.card:ℝ)=0 := by rw [e,card_empty,Nat.cast_zero]
    linarith only [(abs_le.mp short).1,z0,mp]
  have kz : K⊆Z := by
    rw [zEq]
    exact Finset.sdiff_subset
  have mR : reference (rationalCutoff N) (fieldHeight N) (sourceWidth N 4) p/2≤(S.card:ℝ) := by
    simpa only [S,MainRoutedRaw.rationalPoints] using ((pop 4 p tag).2.1 Q hQ r hr rat').1
  obtain ⟨a,cnt,raw,pQ⟩ := price 4 p Q r n tag hQ hr f xs K (refs 4 p tag) mR c.2.1 up lower
  have pd : S⊆D := by
    simpa only [S,D,MainRoutedRaw.rationalPoints,MainRoutedRaw.domain,FifthOwnRawSearch.domain,actualPoints,wid]
      using (FifthOwnRawSearch.actualSubset (N:=N) (p:=p) (Q:=Q) (r:=r) win.1 hQ hr pQ)
  exact ⟨done,pQ,kz,pd,MainRoutedRaw.ordinarySubset N n 4 p Q r f xs,a,cnt,raw⟩

structure SourceBounds {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} [Fintype GR] [Fintype GA] (S : SourceRecognizers N n p Q r f xs H GR GA) : Prop where
  rational : ∀k v, v∈MainRoutedRaw.domain N 4 p Q r →
    SmoothIntervals.smooth (rationalCutoff N) (rationalArgument p Q r v) →
    16*(incompleteTrees N (rationalCutoff N) (S.rational k v)).card≤Fintype.card GR
  algebraic : ∀k v g, v∈MainRoutedRaw.domain N 4 p Q r →
    SmoothIntervals.smooth (childCeiling N 4) (algebraicArgument n Q r f xs v) →
    (∀q : ℕ,q.Prime → 2^baseBits N<q → q ∣ algebraicArgument n Q r f xs v → ¬NumericalPrimeBands.bad q) →
    globalFactor N (rationalReport S k v g)=none →
    accepts (rationalCutoff N) (rationalArgument p Q r v) (rationalReport S k v g).factors →
    16*(incompleteTrees N (childCeiling N 4) (S.algebraic k v g)).card≤Fintype.card GA

private theorem padded {GA C : Type*} [Fintype GA] [Fintype C] {a : ℕ}
    (N y : ℕ) (rec : GA→TreeResult a) :
    (incompleteTrees N y (fun u : GA×C=>rec u.1)).card =
      (incompleteTrees N y rec).card*Fintype.card C := by
  have eq : incompleteTrees N y (fun u : GA×C=>rec u.1)=incompleteTrees N y rec ×ˢ univ := by
    ext u
    simp only [incompleteTrees,mem_filter,mem_product,mem_univ,true_and,and_true]
  rw [eq,card_product,card_univ]

theorem atFifth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (deg : n+2=mainDegree N),
    0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    (∀q : ℕ,q.Prime → q≤FifthOwnSeparated.roughCutoff N → ¬q∣N) →
    ∀ (b : Polynomial (ZMod 2)) (monic : b.Monic) (irr : Irreducible b) (bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) b),
    ∀ (p Q r : ℕ), printedWindow N p → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀ (xs : List (Option ℤ)),xs.length=n+2 →
    let A := MainTopRecursiveInterface.asInternal deg monic irr bd base
    let f := OriginalMainLocalCount.fieldForm A Q r
    let mask := failedTree A N.size.size (firstBits N)
    ¬ MainTopRecursiveClean.fails mask N n p Q r base.form xs →
    ∀ {H GR GA : Type u} [Fintype GR] [Fintype GA] [Nonempty GR] [Nonempty GA]
      (S : SourceRecognizers N n p Q r f xs H GR GA)
      (R : MainInternalRecursiveExecution.Recognizers N n Q r (tapeForm Q r f xs) H GR GA)
      (fieldBad : ℤ) (initial : H), SourceBounds S → MainInternalRecursiveExecution.GateBounds R →
    let ts := tapes (blocks (MainRoutedRaw.domain N 4 p Q r) (GR×(GA×SourceTape N Q r GR GA)))
      (FifthPrintedRawQuota.rawCap reserve N)
    budgetScale N * CommonField.mass ts (fun bits=>CommonField.flag
      ((FifthRecursiveSourceExecution.run S R fieldBad reserve bits initial).2.failedFlag))≤ts.length := by
  filter_upwards [fifthPrices rh grh reserve positive,MainRoutedTopOwn.topGeometry,
    childAt rh,descendantBudget rh grh] with N prices geometry mark descendantsPrice
  intro n deg pos comp rough roughCut b monic irr bd base p Q r win hQ hr xs len A f mask good
    H GR GA fGR fGA nonGR nonGA S R fieldBad initial sg gates ts
  let D := MainRoutedRaw.domain N 4 p Q r
  let P := MainRoutedRaw.rationalPoints N 4 p Q r
  let Z := MainRoutedRaw.ordinaryPoints N n 4 p Q r f xs
  let K := cleaned mask N n p Q r (OriginalMainLocalCount.fieldForm A) xs
  have same : f=base.form Q r := OriginalMainLocalCount.fieldForm_at A hQ hr
  have formEq : OriginalMainLocalCount.fieldForm A Q r=base.form Q r := same
  have Csame : K=cleaned mask N n p Q r base.form xs := by
    simp only [K,cleaned,formEq]
  obtain ⟨done,pQ,kz0,pd,zp0,algP,canP,rawP⟩ := prices n deg roughCut b monic irr bd base p Q r win hQ hr mask xs good
  rw [←Csame,←same] at kz0 canP
  rw [←Csame] at algP rawP
  have kz : K⊆Z := kz0
  have zp : Z⊆P := by simpa only [Z,P,same] using zp0
  have kd : K⊆D := kz.trans (zp.trans pd)
  have top : route (4:Fin 5)=0 := by decide
  have cy := (geometry 4 top).2
  have anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ) := by
    rw [same]
    exact (base.valid Q hQ r hr).2.2.2.1
  let C := SourceTape N Q r GR GA
  let rat := rationalReport S
  let alg := algebraicReport S
  let finish := fun k v g a (bits : C)=>!(complete S R fieldBad k v (g,(a,bits))).2.failedFlag
  let trial := observe N D ∅ (call S R fieldBad)
  let update := fun k bits=>(runTrial S R fieldBad k bits).1
  have rpay (k : H) (v : Point) (hv : v∈K) :
      16*(incompleteTrees N (rationalCutoff N) (S.rational k v)).card≤Fintype.card GR := by
    have hvp : v∈P := zp (kz hv)
    have hvd : v∈D := kd hv
    have shape := (@MainRoutedGate.rationalCleanPoint 4 N p Q r win.1 hQ hr v hvp).2
    with_reducible exact sg.rational k v hvd shape
  have apay (k : H) (v : Point) (g : GR) (hv : v∈K)
      (none : globalFactor N (rat k v g)=Option.none)
      (paid : accepts (rationalCutoff N) (rationalArgument p Q r v) (rat k v g).factors) :
      16*(incompleteTrees N (childCeiling N 4) (S.algebraic k v g)).card≤Fintype.card GA := by
    have sm := @MainRoutedGate.algebraicCleanPoint 4 N n p Q r f xs v (kz hv)
    apply sg.algebraic k v g (kd hv) sm _ none paid
    intro q prime above divides
    have cap := Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm q prime divides)
    have root := mark n p Q r A (OriginalMainLocalCount.fieldForm A) xs win hQ hr len roughCut rfl
      anchor v hv q prime above (cap.trans_eq cy) divides
    exact MainInternalRecognizable.passing A N.size.size (firstBits N) q Q r prime _ xs root.2
  have children (k : H) (v : Point) (g : GR) (a : GA) (hv : v∈K)
      (verified : accepts (childCeiling N 4) (algebraicArgument n Q r f xs v) (alg k v g a).factors) :
      16*((univ : Finset C).filter (fun bits=>finish k v g a bits=false)).card≤Fintype.card C := by
    have valid : accepts (childY N) (algebraicArgument n Q r f xs v) (alg k v g a).factors := cy ▸ verified
    have b := descendantsPrice n p Q r A (OriginalMainLocalCount.fieldForm A) xs deg pos comp
      rough roughCut win hQ hr len rfl anchor R fieldBad gates v hv (alg k v g a).factors (S.enter k v g a) valid
    let failed := fun bits : C =>
      (descendants R fieldBad v (alg k v g a).factors (S.enter k v g a) bits).2.failedFlag
    have eq : ((univ : Finset C).filter (fun bits=>finish k v g a bits=false)) =
        univ.filter (fun bits=>failed bits=true) := by
      ext bits
      simp only [finish,complete,sourceCommitFlag,mem_filter,mem_univ,true_and]
      change (!failed bits)=false ↔ failed bits=true
      cases failed bits <;> decide
    rw [eq]
    exact b
  have tails : MainRoutedGate.Tails 4 N n p Q r f xs K rat (fun k v g (a : GA×C)=>alg k v g a.1) := by
    refine MainRoutedGate.tailsFromTrees (win:=4) win.1 hQ hr f xs K kz S.rational
      (fun k v g (a : GA×C)=>S.algebraic k v g a.1) rpay ?_
    intro k v g hv none checked
    rw [padded,←Nat.mul_assoc,Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (apay k v g hv none checked)
  have verifiedGates := MainRoutedGate.gates (win:=4) win.1 hQ hr pQ f xs done K kz rat
    (fun k v g (a : GA×C)=>alg k v g a.1) (fun k v g (a : GA×C)=>finish k v g a.1 a.2) tails
  have rankW : RankWins D P Z K trial := by
    exact MainInternalCompletedGates.completeRanks D P Z K N (rationalCutoff N) (childCeiling N 4)
      (rationalArgument p Q r) (algebraicArgument n Q r f xs) rat alg finish children verifiedGates
  have cost := pricedCompletedRanks rankW pd zp kz update N (algebraicInverse reserve N) (rawInverse reserve N)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) initial algP canP rawP
  change budgetScale N * CommonField.mass (tapes (blocks D (GR×(GA×C))) (FifthPrintedRawQuota.rawCap reserve N))
    (fun bits=>CommonField.flag ((FifthRecursiveSourceExecution.run S R fieldBad reserve bits initial).2.failedFlag)) ≤
    (tapes (blocks D (GR×(GA×C))) (FifthPrintedRawQuota.rawCap reserve N)).length
  simp only [runFlag]
  rw [stoppedOnTapes,tapesLength]
  exact cost

end FifthRecursiveSourceSearch
#print axioms FifthRecursiveSourceSearch.fifthPrices
#print axioms FifthRecursiveSourceSearch.atFifth
