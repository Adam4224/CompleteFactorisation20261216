module

public import FifthOwnFibreMoment
public import FifthChildRationalPopulation

@[expose] public section

/-! Astra 6.2. The ordinary, unmarked fifth-source first hit on the
raw program's rational congruence domain and its original field law. -/
noncomputable section
namespace FifthOwnRawSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthSourcePairCase FifthOwnFieldCount FifthOwnSeparated
open scoped Classical Topology BigOperators
set_option maxRecDepth 6000

abbrev rankSpace := FifthChildRationalPopulation.rankSpace

/-- The actual raw rank domain. Here \(p\) is a rational tag, and the
coefficient observation is undivided. -/
def domain (N p Q r : ℕ) :=
  FifthChildRationalPopulation.rawBox p (fieldHeight N) (parentV N) Q r ((r:ZMod p)*(Q:ZMod p)⁻¹)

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

theorem actualSubset {N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) :
    actualPoints N p Q r⊆domain N p Q r := by
  unfold actualPoints domain
  exact pointsSubset pp hQ hr pQ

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

theorem domainBound {N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) (h : (actualPoints N p Q r).Nonempty) :
    (domain N p Q r).card≤2*((parentV N)^2/p)+1 := by
  unfold actualPoints at h
  unfold domain
  exact rawBoxBound pp hQ hr pQ h

theorem rankBound {N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) (h : (actualPoints N p Q r).Nonempty)
    (vol : (1:ℝ)≤((parentV N:ℝ)^2)/p) :
    (rankSpace (domain N p Q r).card:ℝ)≤6*((parentV N:ℝ)^2/p) := by
  let t := (domain N p Q r).card
  with_reducible
    have sub := @actualSubset N p Q r pp hQ hr pQ
  have tpos : 0<t := (card_pos.mpr h).trans_le (card_le_card sub)
  with_reducible
    have bound := @domainBound N p Q r pp hQ hr pQ h
  have card : (t:ℝ)≤2*((((parentV N)^2/p):ℕ):ℝ)+1 := by
    exact_mod_cast bound
  have floor : ((((parentV N)^2/p):ℕ):ℝ)≤(parentV N:ℝ)^2/p := by
    rw [←Nat.cast_pow]
    exact Nat.cast_div_le
  have two : (rankSpace t:ℝ)≤2*t := by exact_mod_cast (FifthChildRationalPopulation.rankSpaceBounds tpos).2
  linarith only [card,floor,vol,two]

def ranks {α : Type*} (S : Finset α) (k : Fin (rankSpace S.card)) : Option α :=
  if h : k.val<S.card then some (S.equivFin.symm ⟨k,h⟩).val else none

def rankHit {α : Type*} [DecidableEq α] (S A : Finset α) :=
  (Finset.univ : Finset (Fin (rankSpace S.card))).filter (fun k=>∃a∈A,ranks S k=some a)

/-- Any numbering of the actual domain gives the same cardinality
and the same exact probability under a fresh block of fair bits. -/
theorem rankHitCard {α : Type*} [DecidableEq α] {S A : Finset α} (asub : A⊆S) :
    (rankHit S A).card=A.card := by
  by_cases ae : A.Nonempty
  · have sp : 0<S.card := (card_pos.mpr ae).trans_le (card_le_card asub)
    have ld := (FifthChildRationalPopulation.rankSpaceBounds sp).1
    let toRank (x : α) (hx : x∈A) : Fin (rankSpace S.card) :=
      ⟨(S.equivFin ⟨x,asub hx⟩).val,(S.equivFin ⟨x,asub hx⟩).isLt.trans_le ld⟩
    symm
    apply card_bij toRank
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _,x,hx,?_⟩
      unfold ranks
      rw [dif_pos (S.equivFin ⟨x,asub hx⟩).isLt]
      simp [toRank]
    · intro x hx y hy e
      have v := congrArg Fin.val e
      have p : S.equivFin ⟨x,asub hx⟩=S.equivFin ⟨y,asub hy⟩ := Fin.ext v
      exact congrArg Subtype.val (S.equivFin.injective p)
    · intro k hk
      obtain ⟨_,x,hx,pr⟩ := mem_filter.mp hk
      refine ⟨x,hx,?_⟩
      unfold ranks at pr
      split at pr
      · rename_i h
        have t : S.equivFin.symm ⟨k,h⟩=⟨x,asub hx⟩ := Subtype.ext (Option.some.inj pr)
        apply Fin.ext
        change (S.equivFin ⟨x,asub hx⟩).val=k.val
        rw [←t,Equiv.apply_symm_apply]
      · cases pr
  · rw [not_nonempty_iff_eq_empty.mp ae]
    simp [rankHit]

/-- Conditional numerical success on the selected acceptable ranks.
The test can include an earlier verified factor as a success. -/
theorem gatedRankLower {α : Type*} [DecidableEq α] {S A : Finset α} (sub : A⊆S)
    {a : ℝ} (gate : Fin (rankSpace S.card)→ℝ) (good : ∀k∈rankHit S A,a≤gate k) :
    a*((A.card:ℝ)/(rankSpace S.card:ℝ))≤
      (∑k∈rankHit S A,gate k)/(rankSpace S.card:ℝ) := by
  have t := sum_le_sum good
  rw [sum_const,nsmul_eq_mul,rankHitCard sub] at t
  calc
    _ = (a*(A.card:ℝ))/(rankSpace S.card:ℝ) := (mul_div_assoc _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [mul_comm] using t) (Nat.cast_nonneg _)

def smoothPoints (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) then
    (actualPoints N p Q r).filter (fun v =>
      SmoothIntervals.smooth (childY N) (fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)))
  else ∅

theorem smoothSubset (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    smoothPoints N n p Q r f xs⊆actualPoints N p Q r := by
  unfold smoothPoints
  split
  · exact filter_subset _ _
  · exact empty_subset _

theorem smoothCard (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    ((smoothPoints N n p Q r f xs).card:ℝ)=DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs := by
  unfold smoothPoints DyadicSearchLaw.completed
  by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · simp only [if_pos h,FifthOwnSource.sourceCount,count,pointCount,FifthRetainedPair.ordinary,ScalarPopulations.ordinary]
    rw [←Finset.sum_filter]
    simp
  · simp only [if_neg h,card_empty,Nat.cast_zero]

def hitRate (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  ((rankHit (domain N p Q r) (smoothPoints N n p Q r f xs)).card:ℝ)/
    (rankSpace (domain N p Q r).card:ℝ)

theorem hitRateEq {N n p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    hitRate N n p Q r f xs =
      DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p f) xs/(rankSpace (domain N p Q r).card:ℝ) := by
  unfold hitRate
  with_reducible
    have sub := (smoothSubset N n p Q r f xs).trans (@actualSubset N p Q r pp hQ hr pQ)
  rw [rankHitCard sub,smoothCard]

set_option maxHeartbeats 1000000 in
theorem referenceRelative (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,printedWindow N p →
      (parentV N:ℝ)^2/p*exp (-(4*H N))≤actualReference N p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [actualRanges,primeMargins,meshRanges,mainRanges,rationalLogDensity rh,geometry,
    scaleTop.eventually_ge_atTop (max 2 (4096*u0)),timeTop.eventually_ge_atTop 128,actualWindowCap]
    with N shapes pm meshInfo ranges densLog g xBig Hbig cap
  intro p hp
  have pp := hp.1
  have bound := cap p hp
  obtain ⟨M32,V32,e64,_,X1,_,_,_,low,_,uy,yu,eq,shift,_⟩ := shapes p pp bound
  let M := fieldHeight N
  let V := parentV N
  let y := rationalCutoff N
  let X := cofactorTop N p
  let u := cofactorIndex N p
  let A : ℝ := (nums y M V p).card
  let B : ℝ := (dens V).card
  let P := SmoothRatios.Ψ y X
  let m := actualReference N p
  have Mp : 0<(M:ℝ) := by dsimp only [M];exact_mod_cast (show 0<fieldHeight N by omega)
  have Vp : 0<(V:ℝ) := by dsimp only [V];exact_mod_cast (show 0<parentV N by omega)
  have Vl : 0<log (V:ℝ) := log_pos (by dsimp only [V];exact_mod_cast (show 1<parentV N by omega))
  have Xp : 0<(X:ℝ) := by dsimp only [X];exact_mod_cast (show 0<cofactorTop N p by omega)
  have Pp : 0<P := SmoothRatios.positive (by exact_mod_cast X1)
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have large : u0≤u := by
    have b := (le_max_right _ _).trans xBig
    change 4096*u0≤rootScale N at b
    change rootScale N≤4096*u at low
    linarith only [b,low]
  have ALo : P/8≤A := (valid _ large (rationalBits N) M V p e64 uy yu eq).1
  have J1 : (1:ℝ)≤mesh N := by exact_mod_cast (show 1≤mesh N from (by decide : 1≤2).trans meshInfo.1)
  have priceV : primePrice V≤(V:ℝ)/32 := pm.2.2.trans (div_le_div_of_nonneg_left Vp.le
    (by norm_num : (0:ℝ)<32) (by linarith only [J1] : (32:ℝ)≤32*mesh N))
  have BLo : (V:ℝ)/(8*log (V:ℝ))≤B := denominatorCount rh V32 priceV
  have Ap := (div_pos Pp (by norm_num : (0:ℝ)<8)).trans_le ALo
  have Bp := (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)).trans_le BLo
  have mp : 0<m := div_pos (mul_pos Ap Bp) Mp
  have a := log_le_log (div_pos Pp (by norm_num : (0:ℝ)<8)) ALo
  rw [log_div Pp.ne' (by norm_num)] at a
  have b := log_le_log (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)) BLo
  rw [log_div Vp.ne' (mul_pos (by norm_num : (0:ℝ)<8) Vl).ne',log_mul (by norm_num) Vl.ne'] at b
  have den := densLog p pp bound
  change -3*H N≤log (P/(X:ℝ)) at den
  rw [log_div Pp.ne' Xp.ne'] at den
  change log ((M:ℝ)*(V:ℝ)/(8*p))-log 2≤log (X:ℝ) at shift
  rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num : (0:ℝ)<8) ppos).ne',
    log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'] at shift
  have logForm : log m=log A+log B-log (M:ℝ) := by
    change log (A*B/(M:ℝ))=_
    rw [log_div (mul_pos Ap Bp).ne' Mp.ne',log_mul Ap.ne' Bp.ne']
  have lv : log (log (V:ℝ))≤lam N := by
    have h : log (V:ℝ)≤(9/20:ℝ)*workScale N := ranges.2.2.2.1
    have d1 : 1≤rootScale N := Real.one_le_rpow g.1 (by norm_num)
    have Wp : 0<workScale N := mul_pos (zero_lt_one.trans_le d1) (by linarith only [Hbig])
    have l := rootIdentity g.1 g.2.1
    have mm := mul_le_mul_of_nonneg_right d1 Wp.le
    rw [l,one_mul] at mm
    exact log_le_log Vl (by linarith only [mm,h,Wp])
  have lH : 2*lam N≤H N :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans xBig) (zero_le_one.trans g.2.1)
  have c8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have c2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have targetpos : 0<(V:ℝ)^2/p*exp (-(4*H N)) := mul_pos (div_pos (sq_pos_of_pos Vp) ppos) (exp_pos _)
  apply (log_le_log_iff targetpos mp).mp
  rw [log_mul (div_pos (sq_pos_of_pos Vp) ppos).ne' (exp_pos _).ne',log_exp,
    log_div (sq_pos_of_pos Vp).ne' ppos.ne',log_pow,Nat.cast_ofNat]
  linarith only [a,b,den,shift,logForm,lv,lH,c8,c2,Hbig]

/-- A deterministic trial cap using the verified coarse exponent.
The sharper schedule exponent is obtained by inserting the sharper
two density prices into the same raw-rank inequality. -/
def trialCap (N : ℕ) := (N.size+1)*2^(2474*timeBits N)

theorem trialCapLower : ∀ᶠ N : ℕ in atTop, (N.size+1:ℝ)*exp (2053*H N)≤(trialCap N:ℝ) := by
  have scale := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).2.eventually
    (lt_mem_nhds (by norm_num : (8299/10000:ℝ)<83/100))
  filter_upwards [scale,timeTop.eventually_ge_atTop 1] with N t H1
  have hp : 0<H N := by linarith only [H1]
  have tl : (8299/10000:ℝ)*H N≤(timeBits N:ℝ)*log 2 := by
    have h : (8299/10000:ℝ)<((timeBits N:ℝ)*log 2)/H N := by
      simpa only [timeBits,mainDegree,Nat.cast_mul] using t
    exact ((lt_div_iff₀ hp).mp h).le
  have pay : 2053*H N≤((2474*timeBits N:ℕ):ℝ)*log 2 := by
    push_cast
    linarith only [tl,H1]
  unfold trialCap
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    exp (2053*H N) ≤ exp (((2474*timeBits N:ℕ):ℝ)*log 2) := exp_le_exp.mpr pay
    _ = _ := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]

theorem missAt {N K : ℕ} {γ : ℝ} {u : ℝ} (cap : (N.size+1:ℝ)*exp (γ*H N)≤(K:ℝ))
    (h : exp (-(γ*H N))≤u) (u1 : u≤1) :
    (1-u)^K≤exp (-((N.size:ℝ)+1)) := by
  have cap' := mul_le_mul_of_nonneg_right cap (exp_pos (-(γ*H N))).le
  have amount : (N.size:ℝ)+1≤(K:ℝ)*u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    simpa only [mul_assoc,←exp_add,show γ*H N+ -(γ*H N)=0 by ring,exp_zero,mul_one] using cap'
  calc
    _ ≤ (exp (-u))^K :=
      pow_le_pow_left₀ (sub_nonneg.mpr u1) (by simpa only [sub_eq_neg_add] using add_one_le_exp (-u)) _
    _ = exp (-((K:ℝ)*u)) := by rw [←exp_nat_mul,mul_neg]
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg amount)

theorem missBound {N : ℕ} {u : ℝ} (cap : (N.size+1:ℝ)*exp (2053*H N)≤(trialCap N:ℝ))
    (h : exp (-(2053*H N))≤u) (u1 : u≤1) :
    (1-u)^trialCap N≤exp (-((N.size:ℝ)+1)) := missAt cap h u1

theorem hitRateUnit (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    0≤hitRate N n p Q r f xs ∧ hitRate N n p Q r f xs≤1 := by
  have sp : 0<(rankSpace (domain N p Q r).card:ℝ) := by unfold rankSpace FifthChildRationalPopulation.rankSpace;positivity
  unfold hitRate
  refine ⟨div_nonneg (Nat.cast_nonneg _) sp.le,(div_le_one sp).mpr ?_⟩
  exact_mod_cast (show (rankHit (domain N p Q r) (smoothPoints N n p Q r f xs)).card≤rankSpace (domain N p Q r).card by
    simpa only [Fintype.card_fin] using card_le_univ (rankHit (domain N p Q r) (smoothPoints N n p Q r f xs)))

def misses {α : Type*} [DecidableEq α] (S A : Finset α) (trials : ℕ) : ℝ :=
  let R := Fin (rankSpace S.card)
  let X := (Finset.univ : Finset R).filter (fun k => k∉rankHit S A)
  (Fintype.card (Fin trials → {k // k∈X}):ℝ)/(rankSpace S.card:ℝ)^trials

/-- Exact count of rank tapes missing the target at every attempt. -/
theorem missesEq {α : Type*} [DecidableEq α] (S A : Finset α) (trials : ℕ) :
    misses S A trials=(1-(rankHit S A).card/(rankSpace S.card:ℝ))^trials := by
  let R := Fin (rankSpace S.card)
  let X := (Finset.univ : Finset R).filter (fun k => k∉rankHit S A)
  have rankp : 0<(rankSpace S.card:ℝ) := by unfold rankSpace FifthChildRationalPopulation.rankSpace;positivity
  have partition := card_filter_add_card_filter_not (s:=(Finset.univ : Finset R))
    (fun k => k∈rankHit S A)
  have Id : (Finset.univ : Finset R).filter (fun k => k∈rankHit S A)=rankHit S A := by ext; simp
  rw [Id,card_univ,Fintype.card_fin] at partition
  have balance : ((rankHit S A).card:ℝ)+(X.card:ℝ)=(rankSpace S.card:ℝ) := by exact_mod_cast partition
  change (Fintype.card (Fin trials → {k // k∈X}):ℝ)/(rankSpace S.card:ℝ)^trials=_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,←div_pow]
  congr 1
  apply (div_eq_iff rankp.ne').mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ rankp.ne']
  linarith only [balance]

def lowAt (γ : ℝ) (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) :=
  DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (fun xs => if hitRate N n p Q r f xs < exp (-(γ*H N)) then 1 else 0)

def lowRateChance (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) :=
  DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (fun xs => if hitRate N n p Q r f xs < exp (-(2053*H N)) then 1 else 0)

set_option maxHeartbeats 1900000 in
theorem pricedHitRate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (α β γ : ℝ)
    (rat : ∀ᶠ N : ℕ in atTop,∀p : ℕ,printedWindow N p →
      (parentV N:ℝ)^2/p*exp (-(α*H N))≤actualReference N p)
    (alg : ∀ᶠ N : ℕ in atTop,∀(n P p Q r y : ℕ),n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      ∀v,v∈ownPoints y M V p Q r → exp (-(β*H N))≤FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊)
    (absorb : ∀ᶠ N : ℕ in atTop,192*exp (-(γ*H N))≤exp (-((α+β)*H N))) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        originalMean (fieldHeight N) (fun Q r => lowAt γ N n p Q r (f Q r))≤
          exp (-(workScale N/200))+(D N)^(-3*B N) := by
  filter_upwards [FifthOwnGlobalMoment.originalLaw rh grh,FifthOwnFibreMoment.pointLower rh grh,
    alg,printedWindowOriginalLaw rh,FifthOwnSource.shape rh,actualWindowCap,actualRanges,
    rat,FifthOwnSeparated.coefficientPrices,absorb,
    workTop.eventually_ge_atTop 1] with N orig point floors population shape cap ranges reference coeff gain W1
  intro n deg rough b mon ir bd
  obtain ⟨f,anchors,joint⟩ := orig n deg rough b mon ir bd
  refine ⟨f,anchors,?_⟩
  intro p hp
  have pp := hp.1
  let M := fieldHeight N
  let V := parentV N
  let y := rationalCutoff N
  let m := actualReference N p
  let d := exp (-(β*H N))
  obtain ⟨P,_,bad,_,_,_⟩ := population p hp
  obtain ⟨_,tag,pr,yr,_⟩ := shape p hp
  obtain ⟨_,tail,_⟩ := joint p hp
  obtain ⟨_,V32,_,pq,_,_,_,_,_,_,_,_,_,_,volume⟩ := ranges p pp (cap p hp)
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have vp : 0<(V:ℝ) := by dsimp only [V];exact_mod_cast (show 0<parentV N by omega)
  have vol : (1:ℝ)≤(V:ℝ)^2/p := by
    apply (one_le_div ppos).mpr
    apply (log_le_log_iff ppos (sq_pos_of_pos vp)).mp
    rw [log_pow,Nat.cast_ofNat]
    change (2/45:ℝ)*workScale N≤2*log (V:ℝ)-log (p:ℝ) at volume
    linarith only [volume,W1]
  have sp := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have ratio := reference p hp
  have means : ∀Q∈fieldPrimes M,∀r∈offsets M,¬actualBad N p Q r →
      (V:ℝ)^2/p*exp (-((α+β)*H N))/16≤actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r)) := by
    intro Q hQ r hr good
    have mEq : fieldHeight N=ShortScorePhysicalWidth.fieldM N := rfl
    obtain ⟨c,e,collapse,home,digits,bits,ev,form⟩ := anchors Q hQ r hr
    let S := ownPoints y M V p Q r
    have eq : actualPoints N p Q r=S := FifthOwnSource.samePoints pp.pos
    have atPoint (v : ℕ×ℕ) (hv : v∈S) : d/8≤actualMean N n (pointCount N n Q r (f Q r) v) := by
      rw [collapse] at ev form ⊢
      with_reducible
        have low := point n Q r (p-1) p y c e deg rough (mEq ▸ hQ) (mEq ▸ hr) tag pr yr home digits bits ev
          (form.symm ▸ ir) (form.symm ▸ mon) (form.symm ▸ bd) v (mEq ▸ hv)
        have fl := floors n (p-1) p Q r y deg (mEq ▸ hQ) (mEq ▸ hr) tag v (mEq ▸ hv)
      change d≤density N n Q r v at fl
      exact (div_le_div_of_nonneg_right fl (by norm_num : (0:ℝ)≤8)).trans low
    with_reducible
      have lower := FifthOwnFibreMoment.countLower N n Q r (f Q r) S (d/8) atPoint
    have card := (P.good Q hQ r hr good).1
    rw [eq] at card
    have mlo := mul_le_mul_of_nonneg_right card (show 0≤d/8 by positivity)
    have rlo := mul_le_mul_of_nonneg_right ratio (show 0≤d/8 by positivity)
    have ident : ((V:ℝ)^2/p*exp (-(α*H N)))*(d/8)=((V:ℝ)^2/p*exp (-((α+β)*H N)))/8 := by
      dsimp only [d]
      rw [←mul_div_assoc, mul_assoc, ←exp_add, show -(α*H N)+ -(β*H N)= -((α+β)*H N) by ring]
    change ((V:ℝ)^2/p*exp (-(α*H N)))*(d/8)≤m*(d/8) at rlo
    rw [ident] at rlo
    unfold FifthOwnSource.sourceCount
    rw [eq]
    exact (by linarith only [rlo,mlo] : (V:ℝ)^2/p*exp (-((α+β)*H N))/16≤(S.card:ℝ)*(d/8)).trans lower
  have link : ∀Q∈fieldPrimes M,∀r∈offsets M,¬actualBad N p Q r →
      lowAt γ N n p Q r (f Q r)≤FifthOwnSource.tailChance N n Q r p (f Q r) := by
    intro Q hQ r hr good
    have pc : p<Q := (le_max_left p y).trans ((le_max_left (max p y) V).trans pq) |>.trans_lt (fieldPrimeData hQ).2.1
    have card := (P.good Q hQ r hr good).1
    have nonempty : (actualPoints N p Q r).Nonempty :=
      card_pos.mp (Nat.cast_pos.mp ((half_pos P.positive).trans_le card))
    with_reducible
      have rk := @rankBound N p Q r pp hQ hr pc nonempty vol
    unfold lowAt FifthOwnSource.tailChance twoSidedProbability
    apply tapeOrdered sp jp
    intro xs
    by_cases failed : actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r))/2 <
        |DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p (f Q r)) xs-
          actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r))|
    · rw [if_pos failed]
      split <;> norm_num
    · have h := neg_le_abs (DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p (f Q r)) xs-
          actualMean N n (FifthOwnSource.sourceCount N n Q r p (f Q r)))
      have enough := means Q hQ r hr good
      have cnt : (V:ℝ)^2/p*exp (-((α+β)*H N))/32≤
          DyadicSearchLaw.completed (FifthOwnSource.sourceCount N n Q r p (f Q r)) xs := by
        linarith only [h,le_of_not_gt failed,enough]
      have safe : exp (-(γ*H N))≤hitRate N n p Q r (f Q r) xs := by
        rw [hitRateEq pp hQ hr pc]
        have rp : 0<(rankSpace (domain N p Q r).card:ℝ) := by
          unfold rankSpace FifthChildRationalPopulation.rankSpace;positivity
        apply (le_div_iff₀ rp).mpr
        have h := mul_le_mul_of_nonneg_left rk (exp_pos (-(γ*H N))).le
        have vol0 := (zero_le_one.trans vol)
        have travel := mul_le_mul_of_nonneg_left gain vol0
        exact h.trans (by nlinarith only [travel,cnt])
      rw [if_neg failed,if_neg (not_lt_of_ge safe)]
  let I := fun Q r => if actualBad N p Q r then (1:ℝ) else 0
  let T := fun Q r => FifthOwnSource.tailChance N n Q r p (f Q r)
  have below := originalMono M (fun Q r => lowAt γ N n p Q r (f Q r)) (fun Q r => I Q r+T Q r) (by
    intro Q hQ r hr
    have unit : lowAt γ N n p Q r (f Q r)≤1 := by
      unfold lowAt
      exact (tapeOrdered sp jp _ (fun _ => 1) (fun xs => by split <;> norm_num)).trans_eq (tapeOne _ _ _)
    have zero : 0≤T Q r := by
      dsimp only [T,FifthOwnSource.tailChance,twoSidedProbability]
      exact (vectorConst _ _ _ 0).ge.trans (tapeOrdered sp jp (fun _ => 0) _ (fun xs => by split <;> norm_num))
    by_cases fail : actualBad N p Q r
    · simpa only [I,if_pos fail] using unit.trans (le_add_of_nonneg_right zero)
    · simpa only [I,if_neg fail,zero_add] using link Q hQ r hr fail)
  rw [FifthOwnRationalPopulation.meanAdd] at below
  have ba : originalMean M I≤exp (-(workScale N/200)) := by
    simpa only [I,M,actualBad,actualBadChance,badChance,neg_div] using! bad
  exact below.trans (add_le_add ba tail)


theorem originalHitRate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        originalMean (fieldHeight N) (fun Q r => lowRateChance N n p Q r (f Q r))≤
          exp (-(workScale N/200))+(D N)^(-3*B N) := by
  apply pricedHitRate rh grh 4 2048 2053 (referenceRelative rh) (ownDensityFloor rh)
  filter_upwards [timeTop.eventually_ge_atTop 192] with N H192
  have h192 : (192:ℝ)≤exp (H N) := by linarith only [H192,add_one_le_exp (H N)]
  exact (mul_le_mul_of_nonneg_right h192 (exp_pos _).le).trans_eq (by
    rw [←exp_add];congr 1;ring)

private theorem tapeAdd (σ j d : ℕ) (f g : List (Option ℤ)→ℝ) :
    DyadicCoefficientDraw.tape σ j d (fun a => f a+g a)=
      DyadicCoefficientDraw.tape σ j d f+DyadicCoefficientDraw.tape σ j d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    change coordinate σ j (fun z => DyadicCoefficientDraw.tape σ j d (fun a => f (z::a)+g (z::a))) = _
    simp_rw [ih (fun a => f (_::a)) (fun a => g (_::a))]
    exact drawAdd _ _ _ _ _ _

def cappedAt (K : ℕ) (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) :=
  DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (fun xs => misses (domain N p Q r) (smoothPoints N n p Q r f xs) K)

def cappedFailure (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) :=
  DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (fun xs => misses (domain N p Q r) (smoothPoints N n p Q r f xs) (trialCap N))

set_option maxHeartbeats 1200000 in
theorem cappedFromRate (rh : RiemannHypothesis) (γ : ℝ) (K : ℕ→ℕ)
    (priced : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        originalMean (fieldHeight N) (fun Q r => lowAt γ N n p Q r (f Q r))≤
          exp (-(workScale N/200))+(D N)^(-3*B N))
    (caps : ∀ᶠ N : ℕ in atTop,(N.size+1:ℝ)*exp (γ*H N)≤(K N:ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        originalMean (fieldHeight N) (fun Q r => cappedAt (K N) N n p Q r (f Q r))≤
          exp (-(workScale N/200))+(D N)^(-3*B N)+exp (-((N.size:ℝ)+1)) := by
  filter_upwards [priced,coefficientPrices,fieldAndWidthTop.1.eventually_ge_atTop 32,primeMargins,caps]
    with N rates coeff M32 price cap
  intro n deg rough b mon ir bd
  obtain ⟨f,anchors,R⟩ := rates n deg rough b mon ir bd
  refine ⟨f,anchors,?_⟩
  intro p hp
  let M := fieldHeight N
  let e := exp (-((N.size:ℝ)+1))
  have env : 0<envSize M := by
    have m2 : (1:ℝ)<M := by exact_mod_cast (show 1<M by change 1<fieldHeight N;omega)
    exact (div_pos (sq_pos_of_pos (zero_lt_one.trans m2)) (mul_pos (by norm_num) (log_pos m2))).trans_le
      (envLower rh M32 price.2.1)
  have sp := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have h := originalMono M (fun Q r => cappedAt (K N) N n p Q r (f Q r))
      (fun Q r => lowAt γ N n p Q r (f Q r)+e) (by
    intro Q _ r _
    unfold cappedAt lowAt
    rw [←vectorConst (ShortScorePhysicalWidth.sigma N) N.size (n+2) e,←tapeAdd]
    apply tapeOrdered sp jp
    intro xs
    rw [missesEq]
    change (1-hitRate N n p Q r (f Q r) xs)^(K N)≤
      (if hitRate N n p Q r (f Q r) xs<exp (-(γ*H N)) then 1 else 0)+e
    obtain ⟨h0,h1⟩ := hitRateUnit N n p Q r (f Q r) xs
    split
    · have above : 1-hitRate N n p Q r (f Q r) xs≤1 := by linarith only [h0]
      have pow := pow_le_pow_left₀ (sub_nonneg.mpr h1) above (K N)
      rw [one_pow] at pow
      exact pow.trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [zero_add]
      exact missAt cap (le_of_not_gt ‹_›) h1)
  rw [FifthOwnRationalPopulation.meanAdd,meanConst M env e] at h
  exact h.trans (add_le_add_left (R p hp) e)


theorem originalFirstHit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        originalMean (fieldHeight N) (fun Q r => cappedFailure N n p Q r (f Q r))≤
          exp (-(workScale N/200))+(D N)^(-3*B N)+exp (-((N.size:ℝ)+1)) := cappedFromRate rh 2053 trialCap (originalHitRate rh grh) trialCapLower

end FifthOwnRawSearch
#print axioms FifthOwnRawSearch.originalHitRate
#print axioms FifthOwnRawSearch.missBound
#print axioms FifthOwnRawSearch.originalFirstHit
