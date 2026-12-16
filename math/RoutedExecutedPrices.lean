module

public import RoutedExecutedChildren

@[expose] public section

/-! Astra 6.2. The three integer counter prices, evaluated on the
clean-point set of each routed source and the original five domains. -/
noncomputable section
namespace RoutedExecutedPrices
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingPublic FifthIncomingNormalization MainRoutedSchedule MainTopRecursiveSearch
open MainActualRecursiveTree MainActualRecursiveMass MainInternalDepthFirst MainInternalChildLoop
open FifthPrintedStoppedSource FifthRecursiveSourceChildren FifthRecursiveSourceExecution
open MainRoutedEarlyTree (childStep)
open MainRoutedEarlyClean (rationalBad)
open FifthOwnRawSearch (rankSpace)
open OriginalMainLocalCount (fieldForm)
open scoped Classical Topology BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem pointsSubset {y M V p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (pQ : p<Q) :
    points y M V p Q r⊆FifthChildRationalPopulation.rawBox p M V Q r ((r:ZMod p)*(Q:ZMod p)⁻¹) := by
  letI : Fact p.Prime := ⟨pp⟩
  intro v hv
  obtain ⟨_,ab,cop,_,bv,k,hk,eq⟩ := physical pp.pos hQ hr hv
  obtain ⟨kp,lo,hi,_,_⟩ := tagData pp.pos hk
  have dif : r*v.2-Q*v.1=p*k := by rw [←eq,Nat.add_sub_cancel_left]
  have h : (Q:ZMod p)*(v.1:ZMod p)=(r:ZMod p)*(v.2:ZMod p) := by
    have he := congrArg (fun a : ℕ => (a:ZMod p)) eq
    push_cast at he
    simpa only [ZMod.natCast_self,zero_mul,add_zero] using he
  have nz : (Q:ZMod p)≠0 := by
    intro hz
    have d := (ZMod.natCast_eq_zero_iff Q p).mp hz
    rcases (Nat.dvd_prime (fieldPrimeData hQ).1).mp d with h|h
    · exact pp.ne_one h
    · exact pQ.ne h
  have slope : (v.1:ZMod p)=((r:ZMod p)*(Q:ZMod p)⁻¹)*(v.2:ZMod p) := by
    calc
      _ = (Q:ZMod p)⁻¹*((Q:ZMod p)*(v.1:ZMod p)) := by
        rw [←mul_assoc,ZMod.inv_mul_of_unit _ (isUnit_iff_ne_zero.mpr nz),one_mul]
      _ = _ := by rw [h];ring
  have unit : ¬p∣v.2 := by
    intro d
    have vb : (v.2:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr d
    have a : (v.1:ZMod p)=0 := by rw [slope,vb,mul_zero]
    have ad := (ZMod.natCast_eq_zero_iff _ _).mp a
    exact pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd ad d)
  have hb := (mem_filter.mp bv).1
  have ca : v.1<V := ab.trans_le (denominatorLe bv)
  unfold FifthChildRationalPopulation.rawBox
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ca,hb⟩,
    by rw [←eq];exact Nat.lt_add_of_pos_right (Nat.mul_pos pp.pos kp),
    dif.symm ▸ lo,dif.symm ▸ hi,slope,unit⟩

theorem topPrices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ), n+2=mainDegree N →
    (∀l,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀(b : Polynomial (ZMod 2)), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∀base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) b,
    ∀ (j : Fin 5)(p Q r : ℕ), route j=0 → Tagged N j p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (mask : Mask) (xs : List (Option ℤ)), ¬MainTopRecursiveClean.fails mask N n p Q r base.form xs →
    let K := cleaned mask N n p Q r base.form xs
    let D := MainRoutedRaw.domain N j p Q r
    let S := MainRoutedRaw.rationalPoints N j p Q r
    let Z := MainRoutedRaw.ordinaryPoints N n j p Q r (base.form Q r) xs
    xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) ∧
      p<Q ∧ K⊆Z ∧ S⊆D ∧ Z⊆S ∧
      S.card≤4*algebraicInverse reserve N*K.card ∧
      Z.card≤16*K.card ∧
      rankSpace D.card≤256*rawInverse reserve N*K.card := by
  filter_upwards [MainRoutedTopOwn.fixedSetup rh grh reserve positive,MainRoutedTopOwn.topGeometry,
    MainRoutedRaw.quotaPrices reserve positive,MainRoutedOwn.referencePrice rh,MainRoutedOwn.originalPopulation rh]
    with N count geometry price refs pop
  intro n deg rough b monic irr bd base j p Q r top tag hQ hr mask xs good K D S Z
  obtain ⟨wid,cut⟩ := geometry j top
  let f := base.form Q r
  let m := MainRoutedRaw.μ N n j p Q r f
  have own : ¬FifthCleanOctaves.ownBad N n p Q r f xs := fun e=>good (Or.inl e)
  have ownImp : actualBad N p Q r ∨
      FifthCleanOctaves.μ N n p Q r f/2 <
        |DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs-FifthCleanOctaves.μ N n p Q r f| →
      False := own
  have rat : ¬actualBad N p Q r := fun e=>ownImp (Or.inl e)
  have rat' : ¬bad (mesh N) (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p Q r := by
    rw [wid]
    exact rat
  have c := count n deg rough b monic irr bd base j p Q r top tag hQ hr rat'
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
    exact sdiff_subset
  have mR : reference (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p/2≤(S.card:ℝ) := by
    simpa only [S,MainRoutedRaw.rationalPoints] using ((pop j p tag).2.1 Q hQ r hr rat').1
  obtain ⟨a,cnt,raw,pQ⟩ := price j p Q r n tag hQ hr f xs K (refs j p tag) mR c.2.1 up lower
  have pd : S⊆D := by
    simpa only [S,D,MainRoutedRaw.rationalPoints,MainRoutedRaw.domain,FifthOwnRawSearch.domain,actualPoints,wid]
      using (FifthOwnRawSearch.actualSubset (N:=N) (p:=p) (Q:=Q) (r:=r) tag.1 hQ hr pQ)
  exact ⟨done,pQ,kz,pd,MainRoutedRaw.ordinarySubset N n j p Q r f xs,a,cnt,raw⟩


theorem earlyPrices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=mainDegree N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) → ∀A : OriginalMainLocalCount.BaseFamily N n,
      ∀ (j : Fin 5) (p Q r : ℕ),j.val<3 → Tagged N j p →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀ (xs : List (Option ℤ)),
      let f := fieldForm A Q r
      let bad := failedTree A N.size.size (childStep N j)
      ¬MainRoutedEarlyClean.fails N n j p Q r f bad xs →
      let U := MainRoutedRaw.domain N j p Q r
      let K := MainRoutedEarlyClean.cleanPoints N n j p Q r f bad xs
      let S := MainRoutedRaw.rationalPoints N j p Q r
      let Z := MainRoutedRaw.ordinaryPoints N n j p Q r f xs
      xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) ∧
      p<Q ∧ K⊆Z ∧ S⊆U ∧ Z⊆S ∧
      S.card≤4*algebraicInverse reserve N*K.card ∧ Z.card≤16*K.card ∧
      rankSpace U.card≤256*rawInverse reserve N*K.card := by
  let δ := MainRoutedRaw.lossReserve reserve
  have δp : 0<δ := lt_min (by norm_num) (div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr positive)) (by norm_num))
  filter_upwards [MainRoutedOwnTail.onGood rh grh,
    MainRoutedEarlyOwnReference.sharpOwnPoint rh (δ/2) (half_pos δp),
    MainRoutedRaw.quotaPrices reserve positive,MainRoutedOwn.ownInputs,
    MainRoutedOwn.referencePrice rh,MainRoutedOwn.originalPopulation rh,
    timeTop.eventually_ge_atTop ((-log (7/8:ℝ))/(δ/2))] with N own sharp stop inputs refs pop large
  intro n deg rough A j p Q r early tag hQ hr xs f bad good U K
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
  have sub : K⊆Z := sdiff_subset
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra no
    have e : Z=∅ := by simp only [Z,MainRoutedRaw.ordinaryPoints,if_neg no]
    have z0 : (Z.card:ℝ)=0 := by rw [e,card_empty,Nat.cast_zero]
    linarith only [(abs_le.mp short).1,z0,mpos]
  obtain ⟨_,_,_,qguard,_,_,_,_,_,_,_,_,_,_,_⟩ := inputs j p tag
  have pQ : p<Q := ((le_max_left _ _).trans ((le_max_left _ _).trans qguard)).trans_lt
    (fieldPrimeData hQ).2.1
  obtain ⟨a,cnt,raw,_⟩ := stop j p Q r n tag hQ hr f xs K (refs j p tag) many algebraicPrice up clean
  exact ⟨done,pQ,sub,pointsSubset tag.1 hQ hr pQ,MainRoutedRaw.ordinarySubset N n j p Q r f xs,a,cnt,raw⟩

end RoutedExecutedPrices
#print axioms RoutedExecutedPrices.topPrices
#print axioms RoutedExecutedPrices.earlyPrices
