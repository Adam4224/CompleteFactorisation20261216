module

public import MainRoutedOwn
public import FifthPrintedStoppedSource

@[expose] public section

/-! Astra 6.2. The actual raw congruence ranks and printed stopped counters
for an ordinary first hit in every routed main-source window. -/
noncomputable section
namespace MainRoutedRaw
open Finset Filter Real IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedOwn FifthOwnRationalPopulation FifthPrintedStoppedSource
open FifthOwnRawSearch (rankSpace)
open FifthOwnFieldCount (fieldValue)
open scoped Classical Topology
set_option maxRecDepth 8500
set_option maxHeartbeats 2100000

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

private theorem rawBoxBound {y M V p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (pQ : p<Q) (h : (points y M V p Q r).Nonempty) :
    (FifthChildRationalPopulation.rawBox p M V Q r ((r:ZMod p)*(Q:ZMod p)⁻¹)).card≤2*(V^2/p)+1 := by
  obtain ⟨v,hv⟩ := h
  have primitive := (physical pp.pos hQ hr hv).2.2.1
  refine FifthChildRationalPopulation.determinantCard pp.pos ((r:ZMod p)*(Q:ZMod p)⁻¹) _ ?_
    (pointsSubset pp hQ hr pQ hv) primitive
  intro w hw
  unfold FifthChildRationalPopulation.rawBox at hw
  obtain ⟨h,_,_,_,slope,_⟩ := mem_filter.mp hw
  obtain ⟨a,b⟩ := mem_product.mp h
  exact ⟨(mem_range.mp a).le,(mem_Ioc.mp b).1,(mem_Ioc.mp b).2.trans (by omega),slope⟩

/-- The padded rank domain has the rational congruence at the fixed tag. -/
def domain (N : ℕ) (j : Fin 5) (p Q r : ℕ) :=
  FifthChildRationalPopulation.rawBox p (fieldHeight N) (sourceWidth N j) Q r
    ((r:ZMod p)*(Q:ZMod p)⁻¹)

def rationalPoints (N : ℕ) (j : Fin 5) (p Q r : ℕ) :=
  points (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p Q r

def ordinaryPoints (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : Finset (ℕ×ℕ) :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) then
    (rationalPoints N j p Q r).filter (fun v =>
      SmoothIntervals.smooth (childCeiling N j) (fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)))
  else ∅

def μ (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2)) : ℝ :=
  DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (fun xs => ((ordinaryPoints N n j p Q r f xs).card:ℝ))

theorem ordinarySubset (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) :
    ordinaryPoints N n j p Q r f xs⊆rationalPoints N j p Q r := by
  unfold ordinaryPoints
  split
  · exact filter_subset _ _
  · exact empty_subset _

theorem rankBound {N p Q r : ℕ} {j : Fin 5} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) (h : (rationalPoints N j p Q r).Nonempty)
    (vol : (1:ℝ)≤((sourceWidth N j:ℝ)^2)/p) :
    (rankSpace (domain N j p Q r).card:ℝ)≤6*((sourceWidth N j:ℝ)^2/p) := by
  let S := (domain N j p Q r).card
  let V := sourceWidth N j
  have sub : rationalPoints N j p Q r⊆domain N j p Q r := pointsSubset pp hQ hr pQ
  have pos : 0<S := (card_pos.mpr h).trans_le (card_le_card sub)
  have v := rawBoxBound pp hQ hr pQ h
  have card : (S:ℝ)≤2*((((V^2/p):ℕ):ℝ))+1 := by exact_mod_cast v
  have fl : (((V^2/p):ℕ):ℝ)≤(V:ℝ)^2/p := by rw [←Nat.cast_pow];exact Nat.cast_div_le
  have z : (rankSpace S:ℝ)≤2*S := by exact_mod_cast (FifthChildRationalPopulation.rankSpaceBounds pos).2
  change (rankSpace S:ℝ)≤6*((V:ℝ)^2/p)
  change (1:ℝ)≤(V:ℝ)^2/p at vol
  linarith only [card,fl,z,vol]

private theorem inverseFromTime (b : ℚ) (b0 : 0<b) (c : ℝ) (room : c<(83/100:ℝ)*(b:ℝ)) :
    ∀ᶠ N : ℕ in atTop, exp (c*H N)≤((2^⌈b*(timeBits N:ℚ)⌉₊:ℕ):ℝ) := by
  have bp : 0<(b:ℝ) := by exact_mod_cast b0
  have cb : c/(b:ℝ)<83/100 := (div_lt_iff₀ bp).mpr room
  have scale := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually (lt_mem_nhds cb)
  filter_upwards [scale,timeTop.eventually_ge_atTop 1] with N scale time
  have H0 : 0<H N := by linarith only [time]
  have one : c/(b:ℝ)<((timeBits N:ℝ)*log 2)/H N := by simpa only [timeBits, FifthWindowCase.mainDegree, Nat.cast_mul] using scale
  have time' := mul_le_mul_of_nonneg_right ((lt_div_iff₀ H0).mp one).le bp.le
  rw [mul_right_comm (c/(b:ℝ)) _ (b:ℝ),div_mul_cancel₀ _ bp.ne'] at time'
  have ceilQ := Nat.le_ceil (b*(timeBits N:ℚ))
  have ceilR : (b:ℝ)*(timeBits N:ℝ)≤(⌈b*(timeBits N:ℚ)⌉₊:ℝ) := by exact_mod_cast ceilQ
  rw [Nat.cast_pow,Nat.cast_ofNat,←exp_log (by norm_num : (0:ℝ)<2),←exp_nat_mul]
  apply exp_le_exp.mpr
  have u := mul_le_mul_of_nonneg_right ceilR (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [time',u]

def lossReserve (reserve : ℚ) : ℝ := min (1/1000000:ℝ) ((83/100:ℝ)*(reserve:ℝ)/4)
def algebraicLoss (reserve : ℚ) : ℝ := (5063/15000:ℝ)+lossReserve reserve

/-- On a passing actual field and source, the three printed caps use the
actual padded congruence ranks. The mean lower bound and the retained
ordinary (or immediate-child usable) count are premises about that field. -/
theorem quotaPrices (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (p Q r n : ℕ),Tagged N j p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (C : Finset (ℕ×ℕ)),
    let V := sourceWidth N j
    let m := reference (rationalCutoff N) (fieldHeight N) V p
    let R := rationalPoints N j p Q r
    let Z := ordinaryPoints N n j p Q r f xs
    let mean := μ N n j p Q r f
    ((V:ℝ)^2/p)*exp (-((419/1000000:ℝ)*H N))≤m →
    m/2≤R.card →
    (R.card:ℝ)*exp (-(algebraicLoss reserve*H N))≤mean →
    (Z.card:ℝ)≤3*mean/2 → mean/4≤C.card →
    R.card≤4*algebraicInverse reserve N*C.card ∧
    Z.card≤16*C.card ∧
    rankSpace (domain N j p Q r).card≤256*rawInverse reserve N*C.card ∧ p<Q := by
  have rr : 0<(reserve:ℝ) := by exact_mod_cast positive
  have eps : lossReserve reserve≤(83/100:ℝ)*(reserve:ℝ)/4 := min_le_right _ _
  have eps' : lossReserve reserve≤1/1000000 := min_le_left _ _
  have algPos : 0<FifthPrintedRawQuota.theta/3+reserve := by
    norm_num [FifthPrintedRawQuota.theta];linarith only [positive]
  have algRoom : algebraicLoss reserve <(83/100:ℝ)*((FifthPrintedRawQuota.theta/3+reserve:ℚ):ℝ) := by
    push_cast
    norm_num [algebraicLoss,FifthPrintedRawQuota.theta]
    linarith only [rr,eps]
  have rawLo : (33796/83000:ℚ)≤FifthPrintedRawQuota.high reserve := by
    unfold FifthPrintedRawQuota.high
    have t := le_max_left FifthPrintedRawQuota.internalLoss FifthPrintedRawQuota.sourceLoss
    norm_num [FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.sourceLoss,
      FifthPrintedRawQuota.alpha,FifthPrintedRawQuota.kappa,FifthPrintedRawQuota.shrink,
      FifthPrintedRawQuota.delta,FifthPrintedRawQuota.theta] at t ⊢
    linarith only [positive,t]
  have rawLoR : (33796/83000:ℝ)≤(FifthPrintedRawQuota.high reserve:ℝ) := by
    have z : ((33796/83000:ℚ):ℝ)≤(FifthPrintedRawQuota.high reserve:ℝ) := Rat.cast_le.mpr rawLo
    norm_num at z ⊢
    exact z
  have rawPos : 0<FifthPrintedRawQuota.high reserve := lt_of_lt_of_le (by norm_num) rawLo
  let rawLoss : ℝ := algebraicLoss reserve+419/1000000
  have rawRoom : rawLoss<(83/100:ℝ)*(FifthPrintedRawQuota.high reserve:ℝ) := by
    dsimp only [rawLoss,algebraicLoss]
    linarith only [rawLoR,eps']
  filter_upwards [ownInputs,inverseFromTime _ algPos _ algRoom,
    inverseFromTime _ rawPos _ rawRoom,workTop.eventually_ge_atTop 1]
    with N input aInv rInv Wbig
  intro j p Q r n tag hQ hr f xs C V m R Z mean rat rm algebraic mz clean
  obtain ⟨_,_,_,short,_,_,_,_,_,_,_,_,_,_,volume⟩ := input j p tag
  have pQ : p<Q := ((le_max_left _ _).trans ((le_max_left _ _).trans short)).trans_lt (fieldPrimeData hQ).2.1
  have pp := tag.1
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  let A : ℝ := algebraicInverse reserve N
  let B : ℝ := rawInverse reserve N
  let W : ℝ := (V:ℝ)^2/p
  have wpos : 0<W := div_pos (sq_pos_of_pos vp) hp
  have w1 : 1≤W := by
    apply (log_le_log_iff zero_lt_one wpos).mp
    rw [log_one]
    dsimp only [W]
    rw [log_div (sq_pos_of_pos vp).ne' hp.ne',log_pow]
    norm_num
    linarith only [volume,Wbig]
  have mpos : 0<m := (mul_pos wpos (exp_pos _)).trans_le rat
  have rn : R.Nonempty := card_pos.mp (Nat.cast_pos.mp ((half_pos mpos).trans_le rm))
  have rb := rankBound pp hQ hr pQ rn w1
  have amul : (R.card:ℝ)≤mean*exp (algebraicLoss reserve*H N) := by
    calc
      _ = ((R.card:ℝ)*exp (-(algebraicLoss reserve*H N)))*exp (algebraicLoss reserve*H N) := by
        rw [mul_assoc,←exp_add,show -(algebraicLoss reserve*H N)+(algebraicLoss reserve*H N)=0 by ring,
          exp_zero,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right algebraic (exp_pos _).le
  have mr : mean≤4*(C.card:ℝ) := by linarith only [clean]
  have aInv' : exp (algebraicLoss reserve*H N)≤A := aInv
  have rInv' : exp (rawLoss*H N)≤B := rInv
  have C0 : 0≤(C.card:ℝ) := Nat.cast_nonneg _
  have C4 : 0≤4*(C.card:ℝ) := mul_nonneg (by norm_num) C0
  have C8 : 0≤8*(C.card:ℝ) := mul_nonneg (by norm_num) C0
  have alN : (R.card:ℝ)≤4*A*(C.card:ℝ) := by
    have c := mul_le_mul mr aInv' (exp_pos _).le C4
    exact amul.trans (c.trans_eq (by ring))
  have lo0 : W*exp (-(rawLoss*H N))≤8*(C.card:ℝ) := by
    have a := mul_le_mul_of_nonneg_right rat (exp_pos (-(algebraicLoss reserve*H N))).le
    have b : m≤2*(R.card:ℝ) := by linarith only [rm]
    have e := mul_le_mul_of_nonneg_right b (exp_pos (-(algebraicLoss reserve*H N))).le
    have L : W*exp (-(rawLoss*H N))=(W*exp (-((419/1000000:ℝ)*H N)))*exp (-(algebraicLoss reserve*H N)) := by
      rw [mul_assoc,←exp_add]
      congr 2
      dsimp only [rawLoss]
      ring
    rw [L]
    have m' := mul_le_mul_of_nonneg_left algebraic (by norm_num : (0:ℝ)≤2)
    linarith only [a,e,m',mr,show 2*(R.card:ℝ)*exp (-(algebraicLoss reserve*H N))=
      2*((R.card:ℝ)*exp (-(algebraicLoss reserve*H N))) by ring]
  have wo : W≤8*(C.card:ℝ)*exp (rawLoss*H N) := by
    calc
      _ = (W*exp (-(rawLoss*H N)))*exp (rawLoss*H N) := by
        rw [mul_assoc,←exp_add,show -(rawLoss*H N)+(rawLoss*H N)=0 by ring,exp_zero,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right lo0 (exp_pos _).le
  have wc : W≤8*(C.card:ℝ)*B := wo.trans (mul_le_mul_of_nonneg_left rInv' C8)
  have raw : (rankSpace (domain N j p Q r).card:ℝ)≤256*B*(C.card:ℝ) := by
    have raw' := rb.trans (mul_le_mul_of_nonneg_left wc (by norm_num : (0:ℝ)≤6))
    have B0 : 0≤B := Nat.cast_nonneg _
    nlinarith only [raw',mul_nonneg B0 C0]
  have cand : (Z.card:ℝ)≤16*(C.card:ℝ) := by linarith only [mz,mr,C0]
  refine ⟨?_,?_,?_,pQ⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using alN
  · apply Nat.cast_le (α:=ℝ) |>.mp
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using cand
  · apply Nat.cast_le (α:=ℝ) |>.mp
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using raw


theorem stoppedFirstHit (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (p Q r n : ℕ),Tagged N j p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (C : Finset (ℕ×ℕ)),
    let V := sourceWidth N j
    let m := reference (rationalCutoff N) (fieldHeight N) V p
    let R := rationalPoints N j p Q r
    let Z := ordinaryPoints N n j p Q r f xs
    let mean := μ N n j p Q r f
    let D := domain N j p Q r
    C⊆Z →
    ((V:ℝ)^2/p)*exp (-((419/1000000:ℝ)*H N))≤m →
    m/2≤R.card →
    (R.card:ℝ)*exp (-(algebraicLoss reserve*H N))≤mean →
    (Z.card:ℝ)≤3*mean/2 → mean/4≤C.card →
    ∀ {G : Type*} [Fintype G] [Nonempty G] {History : Type*}
      (call : History→Block D G→Attempt) (step : History→Block D G→History) (history : History),
      Gates D R Z C (observe N D C call) →
      abortProbability (blocks D G) (observe N D C call) step N reserve history≤
        1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  filter_upwards [quotaPrices reserve positive] with N price
  intro j p Q r n hp hQ hr f xs C V m R Z mean D cz rat rm algebraic mz clean G _ _ History call step h gate
  obtain ⟨ap,cp,rp,pQ⟩ := price j p Q r n hp hQ hr f xs C rat rm algebraic mz clean
  have sub : R⊆D := pointsSubset hp.1 hQ hr pQ
  have zsub : Z⊆R := ordinarySubset N n j p Q r f xs
  have counts := withRanks gate sub zsub cz step N reserve h ap cp rp
  unfold abortProbability
  have cards : 0<(blocks D G).length := by
    simp only [blocks,Finset.length_toList,card_univ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) Fintype.card_pos
  have lhs : 0<((blocks D G).length:ℝ)^(FifthPrintedRawQuota.rawCap reserve N) :=
    pow_pos (Nat.cast_pos.mpr cards) _
  have rhs : 0<(16:ℝ)*2^N.size*(N.size+1) :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) _))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  apply (div_le_div_iff₀ lhs rhs).mpr
  rw [one_mul,mul_comm]
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    (Nat.cast_le (α:=ℝ)).mpr counts

#print axioms MainRoutedRaw.quotaPrices
#print axioms MainRoutedRaw.stoppedFirstHit
end MainRoutedRaw
