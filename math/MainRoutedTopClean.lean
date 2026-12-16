module

public import MainRoutedTopDebit
public import FifthCleanOctaves
public import CenteredFieldUniqueness

@[expose] public section

/-! Astra 6.2. The common original-field event on which every complete
band of both top source windows has at least three-quarters clean tags. -/
noncomputable section
namespace MainRoutedTopClean
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule FifthCleanOctaves
open FifthOwnFieldCount FifthSourcePairCase FifthSourceIncidence
open MainRoutedRational (lowEdge)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000

theorem sourceTest (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀base : BaseFamily N n (M N) F,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p : ℕ,
      p.Prime → p≤sourceUpper N → ¬actualBad N p Q r → SourceTest N n p Q r (base.form Q r) := by
  filter_upwards [MainRoutedTopOwn.accepted rh grh,MainRoutedTopOwn.shape rh,
    fifthSourceOriginalLaw rh,FifthSourcePositiveRows.ownDensityNear rh,densityPrice rh,
    fieldAndWidthTop.1.eventually_ge_atTop 32]
    with N accept shape pop near dens m32
  have mEq : fieldHeight N=ShortScorePhysicalWidth.fieldM N := rfl
  rw [←mEq] at near
  intro n deg rough F monic irr fd base Q hQ r hr p pp pCap good
  obtain ⟨c,e,anc,cd,ce,cf,cb,expect⟩ := accept n deg rough Q hQ r hr F monic irr fd
  obtain ⟨an,bn,en,fn,bin⟩ := base.valid Q hQ r hr
  have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
  have data := fieldPrimeData hQ
  letI : Fact Q.Prime := ⟨data.1⟩
  have big : 2<Q := by have b := data.2.1; change 3*fieldHeight N/4<Q at b;omega
  have fEq : base.form Q r=fixed n Q r c e := by
    exact CenteredFieldUniqueness.form (data.1.odd_of_ne_two big.ne') rp (offsetLt hQ hr) _ _ _ _
      an anc bn cd en ce fn cf (bin.trans cb.symm)
  rw [fEq]
  obtain ⟨low,_,tails,_⟩ := expect p pp pCap good
  obtain ⟨_,tag,_,_,_⟩ := shape p pp pCap
  let S := ownPoints (y N) (M N) (V N) p Q r
  have eq : actualPoints N p Q r=S := FifthOwnSource.samePoints pp.pos
  have atPt (v : ℕ×ℕ) (hv : v∈S) : d N≤density N n Q r v := by
    with_reducible simpa only [d,FifthOwnGlobalMoment.commonDensity,density] using
      (near n (p-1) p Q r (y N) deg hQ hr tag v hv).2.1
  have many := ((pop p pp pCap).1.good Q hQ r hr good).1
  rw [eq] at many
  have price := sum_le_sum (s:=S) atPt
  simp only [sum_const,nsmul_eq_mul] at price
  have total : actualReference N p/2*d N≤referenceMass N n Q r S :=
    (mul_le_mul_of_nonneg_right many dens.1.le).trans price
  rw [←eq] at total
  refine ⟨?_,low,tails⟩
  change (7/16:ℝ)*(actualReference N p*d N)≤_
  linarith only [total,low]

/-- Pointwise hypotheses and average clean fraction on the same deterministic
anchored setup used by either top-window search. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀base : BaseFamily N n (M N) F,
      (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p,p.Prime → p≤sourceUpper N →
        ¬actualBad N p Q r → SourceTest N n p Q r (base.form Q r)) ∧
      ∀(j : Fin 5) (b : ℕ),route j=0 → Bands N j b →
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
        onField (originalSampler N large sp) N n
          (fun Q r xs => fraction C N n (lowEdge b) Q r base.form xs)≤octavePrice N := by
  obtain ⟨C,C0,budget⟩ := MainRoutedTopDebit.originalCap rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [budget,sourceTest rh grh,FifthIncomingPooledBudget.parentDenominatorLower rh,
    MainRoutedTopNormalization.bandTags,fifthSourceOriginalLaw rh,densityPrice rh,MainRoutedTopOwn.shape rh]
    with N budget good den tags pop dens shape
  intro n degree rough F monic irr fd base
  let test := good n degree rough F monic irr fd base
  refine ⟨test,?_⟩
  intro j b top band large sp
  let P := lowEdge b
  obtain ⟨hn,tag⟩ := tags j b band
  have pos (p : ℕ) (hp : p∈sourcePrimes P) : 0<threshold N p :=
    mul_pos ((pop p (tag p hp).1.1 (tag p hp).2).1.positive) dens.1
  apply cleanMean base.form (originalSampler N large sp)
    (fun Q hQ r hr p hp => test Q hQ r hr p (tag p hp).1.1 (tag p hp).2) pos
  · intro p hp
    exact ownFailure base.form large sp den.2.2.1
      (fun Q hQ r hr => test Q hQ r hr p (tag p hp).1.1 (tag p hp).2) (shape p (tag p hp).1.1 (tag p hp).2).1
  · exact budget j b n top band degree rough F monic irr fd base large sp
  · exact hn

def exponents (N : ℕ) : Finset (Σ _ : Fin 5,ℕ) :=
  ((univ : Finset (Fin 5)).filter (fun j => route j=0)).sigma
    (fun j => Icc (centre N j-radius N j) (centre N j+radius N j))

theorem member {N : ℕ} {j : Fin 5} {b : ℕ} :
    Sigma.mk j b∈exponents N ↔ route j=0 ∧ Bands N j b := by
  simp [exponents,Bands]

theorem cardExponents (N : ℕ) : (exponents N).card≤2*(2*N.size+1) := by
  have e : topBits N≤N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have r (j : Fin 5) : radius N j≤N.size := by
    have p : (j.val+1)^2≤36 := (show ∀a : Fin 5, (a.val+1)^2≤36 by decide) j
    have c : (j.val+1)^2 * topBits N≤36*topBits N := Nat.mul_le_mul_right _ p
    have a : tagBits N j≤topBits N := by
      dsimp only [tagBits]
      omega
    exact (Nat.div_le_self _ _).trans (a.trans e)
  have count (j : Fin 5) : (Icc (centre N j-radius N j) (centre N j+radius N j)).card≤2*N.size+1 := by
    rw [Nat.card_Icc]
    have := r j
    omega
  let J := (univ : Finset (Fin 5)).filter (fun j => route j=0)
  have jc : J.card=2 := by decide
  change (J.sigma _).card≤_
  rw [card_sigma]
  exact (sum_le_sum (fun j _ => count j)).trans_eq (by simp [jc])

def scarce (C : ℝ) (N n Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  ∃(j : Fin 5) (b : ℕ),route j=0 ∧ Bands N j b ∧ (1/4:ℝ)<fraction C N n (lowEdge b) Q r f xs

theorem markAll {C : ℝ} {N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (each : ∀ (j : Fin 5) (b : ℕ),route j=0 → Bands N j b →
      onField u N n (fun Q r xs => fraction C N n (lowEdge b) Q r f xs)≤octavePrice N) :
    onField u N n (fun Q r xs => if scarce C N n Q r f xs then 1 else 0)≤
      4*(2*(2*(N.size:ℝ)+1))*octavePrice N := by
  let J := exponents N
  let F (i : Σ _ : Fin 5,ℕ) (Q r : ℕ) (xs : List (Option ℤ)) :=
    fraction C N n (lowEdge i.2) Q r f xs
  have non (i : Σ _ : Fin 5,ℕ) (Q r : ℕ) (xs : List (Option ℤ)) : 0≤F i Q r xs :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h : onField u N n (fun Q r xs => if scarce C N n Q r f xs then 1 else 0)≤
      onField u N n (fun Q r xs => 4*∑i∈J,F i Q r xs) := by
    apply fieldMono
    intro Q _ r _ xs
    split
    · rename_i bad
      obtain ⟨j,b,top,band,few⟩ := bad
      have inc := single_le_sum (f:=fun i => F i Q r xs)
        (fun i _ => non i Q r xs) (member.mpr ⟨top,band⟩)
      change 1/4<F ⟨j,b⟩ Q r xs at few
      change F ⟨j,b⟩ Q r xs≤∑i∈J,F i Q r xs at inc
      linarith only [inc,few]
    · exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ => non i Q r xs))
  rw [fieldScale,fieldSum] at h
  have b := sum_le_sum (s:=J) (fun i hi =>
    each i.1 i.2 (member.mp hi).1 (member.mp hi).2)
  change (∑i∈J,onField u N n (F i))≤∑_i∈J,octavePrice N at b
  simp only [sum_const,nsmul_eq_mul] at b
  have price : 0≤octavePrice N := by unfold octavePrice;positivity
  have cr : (J.card:ℝ)≤2*(2*(N.size:ℝ)+1) := by exact_mod_cast cardExponents N
  exact h.trans ((mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right cr price)) (by norm_num)).trans_eq (by ring))

theorem allPrice : ∀ᶠ N : ℕ in atTop,4*(2*(2*(N.size:ℝ)+1))*octavePrice N≤exp (-(25*ShortDescent.rate N)) := by
  filter_upwards [geometry,FifthOwnSource.prices,eventually_gt_atTop (0:ℕ),Dtop.eventually_ge_atTop (exp 1),
    Dtop.eventually (TiltedLimits.logBudget 800 (by norm_num : (0:ℝ)<13/100))] with N g price np big polynomial
  let R := ShortDescent.rate N
  have dp := zero_lt_one.trans_le g.1
  have rp : 0<R := rpow_pos_of_pos dp _
  have bit := logSize np
  have logN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have bits : (N.size:ℝ)≤3*(D N)^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left g.2.2.2.2 dp.le,one_le_pow₀ (n := 2) g.1]
  have lp : 1≤log (D N) := (log_exp (1:ℝ)).symm.trans_le (log_le_log (exp_pos _) big)
  have pref : 672*(D N)^2≤exp R := by
    apply (log_le_log_iff (mul_pos (by norm_num) (sq_pos_of_pos dp)) (exp_pos _)).mp
    rw [log_mul (by norm_num) (sq_pos_of_pos dp).ne',log_pow,log_exp]
    norm_num only [Nat.cast_ofNat]
    change 800*log (D N)≤R at polynomial
    linarith only [lp,polynomial,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<672)]
  have weight : 4*(2*(2*(N.size:ℝ)+1))*12≤exp R := (le_trans (by
    nlinarith only [bits,one_le_pow₀ (n := 2) g.1] : 4*(2*(2*(N.size:ℝ)+1))*12≤672*(D N)^2) pref)
  have tiny : exp (-(64*R))≤exp (-(26*R)) := exp_le_exp.mpr (by linarith only [rp])
  have low : octavePrice N≤12*exp (-(26*R)) := by
    unfold octavePrice
    have w := price.2.2.2.2
    change exp (-(workScale N/200))≤exp (-(64*R)) at w
    change exp (-(workScale N/200))+exp (-(64*R))+(64/7)*exp (-(26*R))≤_
    linarith only [w,tiny,(exp_pos (-(26*R))).le]
  apply (mul_le_mul_of_nonneg_left low (by positivity : 0≤4*(2*(2*(N.size:ℝ)+1)))).trans
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right weight (exp_pos _).le).trans_eq
  rw [←exp_add]
  congr 1
  ring

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀base : BaseFamily N n (M N) F,
      (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀p,p.Prime → p≤sourceUpper N →
        ¬actualBad N p Q r → SourceTest N n p Q r (base.form Q r)) ∧
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
        onField (originalSampler N large sp) N n (fun Q r xs => if scarce C N n Q r base.form xs then 1 else 0)≤
          exp (-(25*ShortDescent.rate N)) := by
  obtain ⟨C,C0,orig⟩ := original rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [orig,allPrice] with N orig price
  intro n degree rough F monic irr fd base
  obtain ⟨test,each⟩ := orig n degree rough F monic irr fd base
  exact ⟨test,fun large sp => (markAll (originalSampler N large sp) base.form
    (fun j b top band => each j b top band large sp)).trans price⟩


open FifthPrintedStoppedSource (Point Block abortProbability blocks observe cleanPoints)

/-- On a passing original field and clean tag, the three bounded rank counters
operate on actual smooth points after deleting the marked bad children. -/
theorem fixedCleanStop (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ), n+2=mainDegree N →
    (∀l,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀(b : Polynomial (ZMod 2)), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀base : BaseFamily N n (fieldHeight N) b,
    ∀ (j : Fin 5) (p Q r : ℕ), route j=0 → Tagged N j p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (C : ℝ) (xs : List (Option ℤ)), ¬FifthCleanOctaves.fails C N n p Q r base.form xs →
    let D := MainRoutedRaw.domain N j p Q r
    let K := cleanPoints C N n p Q r base.form xs
    ∀ {GR GA : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA] {History : Type*}
      (rational : History→Point→GR→FifthPrintedGateWiring.Report)
      (algebraic : History→Point→GR→GA→FifthPrintedGateWiring.Report),
    MainRoutedGate.Tails j N n p Q r (base.form Q r) xs K rational algebraic →
    ∀(step : History→Block D (GR×GA)→History) (h : History),
      abortProbability (blocks D (GR×GA))
        (observe N D K
          (MainRoutedGate.sourceCall j N n p Q r (base.form Q r) xs rational algebraic (fun _ _ _ _ => false)))
        step N reserve h ≤1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  filter_upwards [MainRoutedTopOwn.fixedSetup rh grh reserve positive,MainRoutedTopOwn.topGeometry,
    MainRoutedRaw.stoppedFirstHit reserve positive,MainRoutedOwn.ownInputs,
    MainRoutedOwn.referencePrice rh,MainRoutedOwn.originalPopulation rh]
    with N count geometry stop inputs refs pop
  intro n deg rough b monic irr bd base j p Q r top tag hQ hr C xs good D K
    GR fGR nGR GA fGA nGA History rational algebraic tails step h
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
    (fun _ _ _ _ => false) tails
  with_reducible
    exact stop j p Q r n tag hQ hr f xs K sub (refs j p tag) mR c.2.1 up lower _ step h gates

#print axioms MainRoutedTopClean.fixedCleanStop
#print axioms MainRoutedTopClean.simultaneous
end MainRoutedTopClean
