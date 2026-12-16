module

public import FifthPrintedStoppedSource

@[expose] public section

/-! Astra 6.2. Verified factor-list gates on actual fifth-source ranks. -/
noncomputable section
namespace FifthPrintedGateWiring
open Filter Finset FifthPrintedStoppedSource FifthOwnRawSearch FifthOwnRationalPopulation
open FifthIncoming FifthWindowCase
open scoped Classical BigOperators Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

/-- A complete result lists only verified prime powers at the requested
cutoff, and its product must be the entire positive cofactor. -/
def accepts (y n : ℕ) (L : SmallPart.Factors) : Prop :=
  0<n ∧ (∀ pe∈L,pe.1.Prime ∧ pe.1≤y ∧ 0<pe.2) ∧ SmallPart.value L=n

theorem acceptsSmooth {y n : ℕ} {L : SmallPart.Factors} (h : accepts y n L) :
    SmoothIntervals.smooth y n := by
  have each (L : SmallPart.Factors) (ok : ∀ pe∈L,pe.1.Prime ∧ pe.1≤y ∧ 0<pe.2) :
      ∀q : ℕ,q.Prime → q∣SmallPart.value L → q<y+1 := by
    induction L with
    | nil => intro q qp dvd; exact (qp.not_dvd_one dvd).elim
    | cons pe L ih =>
      intro q qp dvd
      obtain ⟨pp,py,_⟩ := ok pe (by simp)
      rcases qp.dvd_mul.mp (show q∣pe.1^pe.2*SmallPart.value L from dvd) with dx|dx
      · have eq := (Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow dx)
        exact Nat.lt_succ_of_le (eq.symm ▸ py)
      · exact ih (fun a ha => ok a (List.mem_cons.mpr (Or.inr ha))) q qp dx
  unfold SmoothIntervals.smooth
  apply Nat.mem_smoothNumbers'.mpr
  intro q qp dvd
  exact each L h.2.1 q qp (h.2.2.symm ▸ dvd)

private theorem smallPrime {p : ℕ} : SmallPart.Prime p ↔ p.Prime := by
  constructor
  · intro h
    refine Nat.prime_def.mpr ⟨h.1,?_⟩
    intro d hd
    obtain ⟨k,eq⟩ := hd
    have pn : 0<p := (by decide : 0<2).trans_le h.1
    have kd : k∣p := ⟨d,by simpa only [Nat.mul_comm] using eq⟩
    rcases h.2 d k (eq ▸ dvd_rfl) with pd|pk
    · exact Or.inr (le_antisymm (Nat.le_of_dvd pn ⟨k,eq⟩)
        (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ⟨k,eq⟩ pn) pd))
    · have kp : k=p := le_antisymm (Nat.le_of_dvd pn kd)
        (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos kd pn) pk)
      left
      rw [kp,Nat.mul_comm] at eq
      apply Nat.eq_of_mul_eq_mul_left pn
      simpa only [Nat.mul_one] using eq.symm
  · intro hp
    exact ⟨hp.two_le,fun _ _ => hp.dvd_mul.mp⟩

/-- A tree which retained all requested powers supplies a complete
certificate on smooth input. An unprocessed branch cannot be certified
from the fact that some of its sibling branches did succeed. -/
theorem safeTreeAccepts {y n : ℕ} (sm : SmoothIntervals.smooth y n) (t : SmallPart.Tree n)
    (safe : SmallPart.safe y t) : accepts y n (SmallPart.extract y t).1 := by
  obtain ⟨checked,prod⟩ := SmallPart.extractSound y t
  have rough := (SmallPart.completeIff y t).mpr safe
  have n0 := Nat.ne_zero_of_mem_smoothNumbers sm
  let r := (SmallPart.extract y t).2
  change SmallPart.value (SmallPart.extract y t).1*r=n at prod
  have rd : r∣n := ⟨SmallPart.value (SmallPart.extract y t).1,by simpa only [r,Nat.mul_comm] using prod.symm⟩
  have r1 : r=1 := by
    by_contra ne
    have pr : (Nat.minFac r).Prime := Nat.minFac_prime ne
    have pd := (Nat.minFac_dvd r).trans rd
    have cut : Nat.minFac r≤y := Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm _ pr pd)
    exact rough _ (smallPrime.mpr pr) cut (Nat.minFac_dvd r)
  have eq : SmallPart.value (SmallPart.extract y t).1=n := by
    simpa only [r1,mul_one] using prod
  exact ⟨Nat.pos_of_ne_zero n0,fun pe hp => ⟨smallPrime.mp (checked pe hp).1,(checked pe hp).2⟩,eq⟩

def rationalArgument (p Q r : ℕ) (v : Point) : ℕ :=
  (r*v.2-Q*v.1)/p

def algebraicArgument (n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (v : Point) : ℕ :=
  FieldIncidences.norm (sampledForm Q r f xs) v

def rawChecks (v : Point) : Prop := v.2.Prime ∧ v.1.Coprime v.2

theorem rationalVerifiedPoint {N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) {v : Point} (hv : v∈domain N p Q r)
    (basic : rawChecks v) {L : SmallPart.Factors}
    (checked : accepts (rationalCutoff N) (rationalArgument p Q r v) L) :
    v∈actualPoints N p Q r := by
  letI : Fact p.Prime := ⟨pp⟩
  let h := r*v.2-Q*v.1
  let k := rationalArgument p Q r v
  simp only [domain,FifthChildRationalPopulation.rawBox,mem_filter,mem_product] at hv
  with_reducible rcases hv with ⟨⟨av,bv⟩,lt,lo,hi,phase,_⟩
  have q0 : (Q:ZMod p)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr
    (primeCoprime pp (fieldPrimeData hQ).1 pQ).symm).ne_zero
  have congruence : (Q:ZMod p)*(v.1:ZMod p)=(r:ZMod p)*(v.2:ZMod p) := by
    rw [phase]
    field_simp [q0]
  have d : p∣h := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp only [h]
    rw [Nat.cast_sub lt.le]
    push_cast
    rw [congruence,sub_self]
  have mul : p*k=h := Nat.mul_div_cancel' d
  have phaseEq : Q*v.1+p*k=r*v.2 := by rw [mul,Nat.add_sub_of_le lt.le]
  have num : k∈nums (rationalCutoff N) (fieldHeight N) (parentV N) p := by
    unfold nums tagNumerators SmoothDenominatorMarginal.numerators
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,acceptsSmooth checked,Nat.coprime_one_right _⟩
    · apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<16) pp.pos)).mpr
      have e : k*(16*p)=16*h := by rw [←mul]; ring
      rw [e]
      omega
    · apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) pp.pos)).mpr
      have e : k*(8*p)=8*h := by rw [←mul]; ring
      rw [e]
      exact hi
  have r1 : 1≤r := by have m := (mem_Ioc.mp hr).1; omega
  have aa : v.1<r*parentV N+1 := by
    have b := (Nat.mul_le_mul_right (parentV N) r1)
    rw [one_mul] at b
    exact ((mem_range.mp av).trans_le b).trans (Nat.lt_succ_self _)
  unfold actualPoints points FifthOwnRationalPopulation.dens RationalPointInverse.raw
  apply Finset.mem_filter.mpr
  simp only [childDenominators,PhysicalRationalHistogram.numerator]
  have bp : v.2.Prime := basic.1
  dsimp only [k,rationalArgument] at num phaseEq
  with_reducible
    exact ⟨mem_product.mpr ⟨mem_range.mpr aa,mem_filter.mpr ⟨bv,bp⟩⟩,num,phaseEq,Subsingleton.elim _ _⟩

theorem algebraicVerifiedPoint {N n p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    {xs : List (Option ℤ)} (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    {v : Point} (hv : v∈actualPoints N p Q r) {L : SmallPart.Factors}
    (checked : accepts (childY N) (algebraicArgument n Q r f xs v) L) :
    v∈smoothPoints N n p Q r f xs := by
  simp only [smoothPoints,if_pos done,mem_filter]
  with_reducible refine ⟨hv,?_⟩
  have sm := acceptsSmooth checked
  simpa only [FifthOwnFieldCount.fieldValue,←done,algebraicArgument,FieldIncidences.norm] using sm

theorem rationalCleanPoint {N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) {v : Point} (hv : v∈actualPoints N p Q r) :
    rawChecks v ∧ SmoothIntervals.smooth (rationalCutoff N) (rationalArgument p Q r v) := by
  unfold actualPoints at hv
  have point := by
    with_reducible exact @physical (rationalCutoff N) (fieldHeight N) (parentV N) p Q r pp.pos hQ hr v hv
  obtain ⟨_,_,primitive,_,hb,k,hk,eq⟩ := point
  have he : rationalArgument p Q r v=k := by
    unfold rationalArgument
    rw [←eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pp.pos]
  exact ⟨⟨(denominatorData hb).1,primitive⟩,he ▸ (tagData pp.pos hk).2.2.2.1⟩

theorem algebraicCleanPoint {N n p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    {xs : List (Option ℤ)} {v : Point} (hv : v∈smoothPoints N n p Q r f xs) :
    SmoothIntervals.smooth (childY N) (algebraicArgument n Q r f xs v) := by
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    simp only [smoothPoints,if_neg h,Finset.notMem_empty] at hv
  simp only [smoothPoints,if_pos done,mem_filter] at hv
  simpa only [FifthOwnFieldCount.fieldValue,←done,algebraicArgument,FieldIncidences.norm] using hv.2

structure Report where
  factors : SmallPart.Factors
  gcdInput : Option ℕ

/-- A cofactor divisor can be tested against the global input. A divisor
coprime to the input, or a gcd equal to the input, cannot become a win. -/
def globalFactor (N : ℕ) (a : Report) : Option ℕ :=
  a.gcdInput.bind (fun x => let d := Nat.gcd N x; if 1<d ∧ d<N then some d else none)

theorem globalFactorSound {N d : ℕ} {a : Report} (h : globalFactor N a=some d) :
    1<d ∧ d<N ∧ d∣N := by
  cases hx : a.gcdInput with
  | none => simp [globalFactor,hx] at h
  | some x =>
    simp only [globalFactor,hx,Option.bind] at h
    split at h
    · rename_i good
      have eq := Option.some.inj h
      exact eq ▸ ⟨good.1,good.2,Nat.gcd_dvd_left N x⟩
    · contradiction

def reject : Attempt := ⟨none,false,false,false⟩

def atPoint (N y z a b : ℕ) (rawOK : Prop)
    (rat : Report) (alg : Unit→Report) (finished : Unit→Bool) : Attempt :=
  if rawOK then
    if globalFactor N rat≠none then ⟨globalFactor N rat,false,false,false⟩
    else if accepts y a rat.factors then
      let B := alg ()
      if globalFactor N B≠none then ⟨globalFactor N B,true,false,false⟩
      else if accepts z b B.factors then ⟨none,true,true,finished ()⟩
      else ⟨none,true,false,false⟩
    else reject
  else reject

/-- Only the actual invocation consumes the second recognizer output. -/
private theorem atPointInvoked {N y z a b : ℕ} {rawOK : Prop}
    {rat : Report} {alg : Unit→Report} {finished : Unit→Bool}
    (h : (atPoint N y z a b rawOK rat alg finished).invoked=true) :
    rawOK ∧ accepts y a rat.factors := by
  unfold atPoint at h
  split at h
  · rename_i raw
    split at h
    · contradiction
    · split at h
      · rename_i paid
        exact ⟨raw,paid⟩
      · contradiction
  · contradiction

private theorem atPointVerified {N y z a b : ℕ} {rawOK : Prop}
    {rat : Report} {alg : Unit→Report} {finished : Unit→Bool}
    (h : (atPoint N y z a b rawOK rat alg finished).verified=true) :
    (atPoint N y z a b rawOK rat alg finished).invoked=true ∧
      rawOK ∧ accepts y a rat.factors ∧ accepts z b (alg ()).factors := by
  unfold atPoint at h ⊢
  split at h
  · rename_i raw
    rw [if_pos raw]
    split at h
    · contradiction
    · rename_i noR
      rw [if_neg noR]
      split at h
      · rename_i paid
        rw [if_pos paid]
        dsimp only at h ⊢
        split at h
        · contradiction
        · rename_i noA
          rw [if_neg noA]
          split at h
          · rename_i verified
            rw [if_pos verified]
            exact ⟨rfl,raw,paid,verified⟩
          · contradiction
      · contradiction
  · contradiction

/-- The source executes the algebraic gate only upon verifying the
complete rational list. A global factor terminates the trial before a
later gate. Partial lists are retained inside the recognizer. -/
def sourceCall (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (completeRow : History→Point→GR→GA→Bool)
    (h : History) (u : Block (domain N p Q r) (GR×GA)) : Attempt :=
  (ranks (domain N p Q r) u.1).elim reject (fun v =>
    atPoint N (rationalCutoff N) (childY N) (rationalArgument p Q r v)
      (algebraicArgument n Q r f xs v) (rawChecks v)
      (rational h v u.2.1) (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2))

theorem decodedInDomain {D : Finset Point} {k : Fin (rankSpace D.card)} {v : Point}
    (h : ranks D k=some v) : v∈D := by
  unfold ranks at h
  split at h
  · rename_i within
    have hv := (D.equivFin.symm ⟨k,within⟩).property
    exact Option.some.inj h ▸ hv
  · contradiction

private theorem decodeFlag {d : Option Point} {run : Point→Attempt} (flag : Attempt→Bool)
    (skip : flag reject=false)
    (h : flag (d.elim reject run)=true) :
    ∃ v,d=some v ∧ flag (run v)=true := by
  cases d with
  | none => simp only [Option.elim,skip,Bool.false_eq_true] at h
  | some v => exact ⟨v,rfl,h⟩

private theorem invokeData {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {rational : History→Point→GR→Report} {algebraic : History→Point→GR→GA→Report}
    {completeRow : History→Point→GR→GA→Bool} {h : History}
    {u : Block (domain N p Q r) (GR×GA)}
    (inv : (sourceCall N n p Q r f xs rational algebraic completeRow h u).invoked=true) :
    ∃ v, ranks (domain N p Q r) u.1=some v ∧ rawChecks v ∧
      accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v u.2.1).factors := by
  unfold sourceCall at inv
  have t := by
    with_reducible
      exact @decodeFlag (ranks (domain N p Q r) u.1)
        (fun v => atPoint N (rationalCutoff N) (childY N) (rationalArgument p Q r v)
          (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
          (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2))
        Attempt.invoked (by unfold reject; rfl) inv
  obtain ⟨v,hv,hit⟩ := t
  have b := by
    with_reducible
      exact @atPointInvoked N (rationalCutoff N) (childY N) (rationalArgument p Q r v)
        (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
        (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2) hit
  obtain ⟨a,b⟩ := b
  exact ⟨v,hv,a,b⟩

private theorem verifyData {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {rational : History→Point→GR→Report} {algebraic : History→Point→GR→GA→Report}
    {completeRow : History→Point→GR→GA→Bool} {h : History}
    {u : Block (domain N p Q r) (GR×GA)}
    (hit : (sourceCall N n p Q r f xs rational algebraic completeRow h u).verified=true) :
    (sourceCall N n p Q r f xs rational algebraic completeRow h u).invoked=true ∧
    ∃ v, ranks (domain N p Q r) u.1=some v ∧ rawChecks v ∧
      accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v u.2.1).factors ∧
      accepts (childY N) (algebraicArgument n Q r f xs v) (algebraic h v u.2.1 u.2.2).factors := by
  unfold sourceCall at hit ⊢
  have t := by
    with_reducible
      exact @decodeFlag (ranks (domain N p Q r) u.1)
        (fun v => atPoint N (rationalCutoff N) (childY N) (rationalArgument p Q r v)
          (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
          (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2))
        Attempt.verified (by unfold reject; rfl) hit
  obtain ⟨v,hv,got⟩ := t
  have data := by
    with_reducible
      exact @atPointVerified N (rationalCutoff N) (childY N) (rationalArgument p Q r v)
        (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
        (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2) got
  obtain ⟨inv,a,b,c⟩ := data
  rw [hv]
  exact ⟨inv,v,rfl,a,b,c⟩

theorem cleanNumericallyGood {C : ℝ} {N n p Q r : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    {v : Point} (hv : v∈cleanPoints C N n p Q r f xs) {q : ℕ}
    (pp : q.Prime) (lo : 2^baseBits N<q) (hi : q≤childY N)
    (dv : q∣algebraicArgument n Q r (f Q r) xs v) : ¬NumericalPrimeBands.bad q := by
  intro bad
  change v ∈ smoothPoints N n p Q r (f Q r) xs \
    FifthSourceIncidence.lostPoints FifthSourceIncidence.childPrime
      (FifthSourceIncidence.childBad C N n f) N n p Q r (f Q r) xs at hv
  obtain ⟨good,clean⟩ := Finset.mem_sdiff.mp hv
  apply clean
  simp only [FifthSourceIncidence.lostPoints,mem_filter]
  have q0 : q∈FifthIncomingAllPrimes.incomingPrimes N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,pp⟩
  let i : FifthSourceIncidence.Children N := Sum.inr ⟨q,q0⟩
  with_reducible refine ⟨good,i,?_,?_⟩
  · exact dv
  · exact bad

def paid (N y n : ℕ) (a : Report) : Prop := globalFactor N a≠none ∨ accepts y n a.factors

def misses {G : Type*} [Fintype G] (N y n : ℕ) (out : G→Report) : Finset G :=
  univ.filter (fun g => ¬paid N y n (out g))

/-- The remaining arithmetic inputs phrased as exact finite tape
counts. The algebraic tail is required only on a reached invocation and
for each fixed rational tape, so no independence from the rational
outcome is assumed. -/
structure Tails {GR GA : Type*} [Fintype GR] [Fintype GA] (N n p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (K : Finset Point)
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report) : Prop where
  rationalBound : ∀h v,v∈K →
    16*(misses N (rationalCutoff N) (rationalArgument p Q r v) (rational h v)).card≤Fintype.card GR
  algebraicBound : ∀h v g,v∈K → globalFactor N (rational h v g)=none →
    accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v g).factors →
      16*(misses N (childY N) (algebraicArgument n Q r f xs v) (algebraic h v g)).card≤Fintype.card GA

structure TreeResult (n : ℕ) where
  tree : Option (SmallPart.Tree n)
  gcdInput : Option ℕ

def TreeResult.report {n : ℕ} (y : ℕ) (r : TreeResult n) : Report :=
  ⟨(r.tree.map (fun t => (SmallPart.extract y t).1)).getD [],r.gcdInput⟩

def incompleteTrees {G : Type*} [Fintype G] {n : ℕ} (N y : ℕ) (run : G→TreeResult n) : Finset G :=
  univ.filter (fun g => globalFactor N ((run g).report y)=none ∧
    ¬∃t, (run g).tree=some t ∧ SmallPart.safe y t)

/-- The extraction confidence bound can be stated for unsafe or absent
trees. On smooth input every other tape either gives a verified global
factor or verifies the actual complete factor list. -/
theorem missesFromTrees {G : Type*} [Fintype G] {n : ℕ} (N y : ℕ) (run : G→TreeResult n)
    (sm : SmoothIntervals.smooth y n) :
    (misses N y n (fun g => (run g).report y)).card≤(incompleteTrees N y run).card := by
  apply card_le_card
  intro g hg
  have notPaid : ¬paid N y n ((run g).report y) := (mem_filter.mp hg).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · by_contra no
    exact notPaid (Or.inl no)
  · rintro ⟨t,eq,safe⟩
    apply notPaid
    right
    simpa only [TreeResult.report,eq,Option.map_some,Option.getD_some] using safeTreeAccepts sm t safe

theorem tailsFromTrees {N n p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (K : Finset Point) (K_Z : K⊆smoothPoints N n p Q r f xs)
    {GR GA : Type*} [Fintype GR] [Fintype GA]
    (rational : History→(v : Point)→GR→TreeResult (rationalArgument p Q r v))
    (algebraic : History→(v : Point)→GR→GA→TreeResult (algebraicArgument n Q r f xs v))
    (rationalBudget : ∀h v,v∈K →
      16*(incompleteTrees N (rationalCutoff N) (rational h v)).card≤Fintype.card GR)
    (algebraicBudget : ∀h v g,v∈K →
      globalFactor N ((rational h v g).report (rationalCutoff N))=none →
      accepts (rationalCutoff N) (rationalArgument p Q r v) ((rational h v g).report (rationalCutoff N)).factors →
      16*(incompleteTrees N (childY N) (algebraic h v g)).card≤Fintype.card GA) :
    Tails N n p Q r f xs K (fun h v g => (rational h v g).report (rationalCutoff N))
      (fun h v g j => (algebraic h v g j).report (childY N)) := by
  constructor
  · intro h v hv
    have point : v∈actualPoints N p Q r := by
      have sm : v∈smoothPoints N n p Q r f xs := K_Z hv
      have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
        by_contra h
        simp only [smoothPoints,if_neg h,Finset.notMem_empty] at sm
      simp only [smoothPoints,if_pos done,mem_filter] at sm
      with_reducible exact sm.1
    have smooth := by
      with_reducible exact (@rationalCleanPoint N p Q r pp hQ hr v point).2
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N (rationalCutoff N) (rational h v) smooth)).trans
      (rationalBudget h v hv)
  · intro h v g hv noR okR
    have point : v∈smoothPoints N n p Q r f xs := K_Z hv
    have smooth := by
      with_reducible exact @algebraicCleanPoint N n p Q r f xs v point
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N (childY N) (algebraic h v g) smooth)).trans
      (algebraicBudget h v g hv noR okR)

private theorem globalPresent {N : ℕ} {a : Report} (present : globalFactor N a≠none) :
    ∃ d,globalFactor N a=some d ∧ 1<d ∧ d<N ∧ d∣N := by
  cases h : globalFactor N a with
  | none => exact (present h).elim
  | some d => exact ⟨d,rfl,globalFactorSound h⟩

private theorem reachedPointWin {N y z a b : ℕ} {rawOK : Prop}
    {rat : Report} {alg : Unit→Report} {finished : Unit→Bool}
    (raw : rawOK) (ratOK : paid N y a rat)
    (algOK : globalFactor N rat=none → accepts y a rat.factors → paid N z b (alg ())) :
    let o := atPoint N y z a b rawOK rat alg finished
    (∃ d,o.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N) ∨ o.verified=true := by
  intro o
  by_cases noR : globalFactor N rat=none
  · have rpaid : accepts y a rat.factors := ratOK.resolve_left (not_not_intro noR)
    by_cases noA : globalFactor N (alg ())=none
    · have aPaid : accepts z b (alg ()).factors := (algOK noR rpaid).resolve_left (not_not_intro noA)
      exact Or.inr (by simp only [o,atPoint,if_pos raw,if_neg (not_not_intro noR),if_pos rpaid,
        if_neg (not_not_intro noA),if_pos aPaid])
    · exact Or.inl (by simpa only [o,atPoint,if_pos raw,if_neg (not_not_intro noR),if_pos rpaid,if_pos noA]
        using globalPresent noA)
  · exact Or.inl (by simpa only [o,atPoint,if_pos raw,if_pos noR] using globalPresent noR)

private theorem cardByFibre {G H : Type*} [Fintype G] [Fintype H] (A : G→Finset H) :
    ((univ : Finset (G×H)).filter (fun u => u.2∈A u.1)).card=∑g : G,(A g).card := by
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro g _
  rw [←card_filter]
  have eq : (univ : Finset H).filter (fun u => u∈A g)=A g := by
    ext u
    simp only [mem_filter,mem_univ,true_and]
  rw [eq]

theorem gates {N n p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (K : Finset Point) (K_Z : K⊆smoothPoints N n p Q r f xs)
    {GR GA : Type*} [Fintype GR] [Fintype GA]
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (completeRow : History→Point→GR→GA→Bool)
    (tails : Tails N n p Q r f xs K rational algebraic) :
    let D := domain N p Q r
    Gates D (actualPoints N p Q r) (smoothPoints N n p Q r f xs) K
      (observe N D K (sourceCall N n p Q r f xs rational algebraic completeRow)) := by
  intro D
  constructor
  · intro h k g hv
    simp only [observe] at hv
    have row := by
      with_reducible
        exact @invokeData _ _ _ N n p Q r f xs rational algebraic completeRow h (k,g) hv
    obtain ⟨v,decode,basic,paid⟩ := row
    have raw : v∈domain N p Q r := by
      with_reducible exact @decodedInDomain (domain N p Q r) k v decode
    have point : v∈actualPoints N p Q r := by
      with_reducible exact @rationalVerifiedPoint N p Q r pp hQ hr pQ v raw basic _ paid
    simp only [rankHit,mem_filter,mem_univ,true_and]
    with_reducible exact ⟨v,point,decode⟩
  · intro h k g hv
    simp only [observe] at hv
    have row := by
      with_reducible
        exact @verifyData _ _ _ N n p Q r f xs rational algebraic completeRow h (k,g) hv
    obtain ⟨_,v,decode,basic,paid,alg⟩ := row
    have raw : v∈domain N p Q r := by
      with_reducible exact @decodedInDomain (domain N p Q r) k v decode
    have point : v∈actualPoints N p Q r := by
      with_reducible exact @rationalVerifiedPoint N p Q r pp hQ hr pQ v raw basic _ paid
    have smooth : v∈smoothPoints N n p Q r f xs := by
      with_reducible exact @algebraicVerifiedPoint N n p Q r f xs done v point _ alg
    simp only [rankHit,mem_filter,mem_univ,true_and]
    with_reducible exact ⟨v,smooth,decode⟩
  · intro h k g hv
    simp only [observe] at hv ⊢
    with_reducible
      exact (@verifyData _ _ _ N n p Q r f xs rational algebraic completeRow h (k,g) hv).1
  · intro h k hk
    simp only [rankHit,mem_filter,mem_univ,true_and] at hk
    obtain ⟨v,clean,decode⟩ := hk
    have smp : v∈smoothPoints N n p Q r f xs := @K_Z v clean
    have rp : v∈actualPoints N p Q r := by
      simp only [smoothPoints,if_pos done,mem_filter] at smp
      with_reducible exact smp.1
    have basic := by
      with_reducible exact (@rationalCleanPoint N p Q r pp hQ hr v rp).1
    let R := misses N (rationalCutoff N) (rationalArgument p Q r v) (rational h v)
    let A := fun g : GR => if globalFactor N (rational h v g)=none ∧
        accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v g).factors then
      misses N (childY N) (algebraicArgument n Q r f xs v) (algebraic h v g) else ∅
    let B := (univ : Finset (GR×GA)).filter (fun u => u.2∈A u.1)
    have boundA (g : GR) : 16*(A g).card≤Fintype.card GA := by
      dsimp only [A]
      split
      · rename_i reached
        exact tails.algebraicBound h v g clean reached.1 reached.2
      · simp
    have bc : B.card=∑g : GR,(A g).card := cardByFibre A
    have prodA : 16*B.card≤Fintype.card (GR×GA) := by
      rw [bc,mul_sum,Fintype.card_prod]
      exact (sum_le_sum (s:=univ) (fun g _ => boundA g)).trans_eq (by simp)
    have prodR : 16*(R ×ˢ (univ : Finset GA)).card≤Fintype.card (GR×GA) := by
      rw [card_product,card_univ,Fintype.card_prod,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (tails.rationalBound h v clean)
    refine ⟨R ×ˢ univ,B,prodR,prodA,?_⟩
    intro g gr ga
    have nr : g.1∉R := fun yes => gr (mem_product.mpr ⟨yes,mem_univ _⟩)
    have ar : g.2∉A g.1 := fun yes => ga (mem_filter.mpr ⟨mem_univ _,yes⟩)
    have ratOK : paid N (rationalCutoff N) (rationalArgument p Q r v) (rational h v g.1) := by
      by_contra no
      exact nr (mem_filter.mpr ⟨mem_univ _,no⟩)
    have algOK (noR : globalFactor N (rational h v g.1)=none)
        (paidR : accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v g.1).factors) :
        paid N (childY N) (algebraicArgument n Q r f xs v) (algebraic h v g.1 g.2) := by
      by_contra no
      apply ar
      have reached : globalFactor N (rational h v g.1)=none ∧
          accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v g.1).factors :=
        ⟨noR,paidR⟩
      simp only [A,if_pos reached,misses,mem_filter,mem_univ,true_and]
      exact no
    have winAt := @reachedPointWin N (rationalCutoff N) (childY N) (rationalArgument p Q r v)
      (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v g.1)
      (fun _ => algebraic h v g.1 g.2) (fun _ => completeRow h v g.1 g.2) basic ratOK algOK
    apply (observeWin N D K _ h (k,g)).mpr
    unfold sourceCall
    rw [decode]
    rcases winAt with factor|verified
    · exact Or.inl factor
    · have rank : k∈rankHit D K := by
        simp only [rankHit,mem_filter,mem_univ,true_and]
        with_reducible exact ⟨v,clean,decode⟩
      exact Or.inr ⟨verified,Or.inl rank⟩

theorem actual (rh : RiemannHypothesis) (reserve : ℚ) (reservePos : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ (n p Q r : ℕ), n+2=mainDegree N → printedWindow N p →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀ (C : ℝ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)),
        xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) →
        FifthCleanOctaves.SourceTest N n p Q r (f Q r) →
        ¬FifthCleanOctaves.fails C N n p Q r f xs →
        let D := domain N p Q r
        let K := cleanPoints C N n p Q r f xs
        ∀ {GR GA : Type*} [Fintype GR] [Fintype GA] [Nonempty GR] [Nonempty GA] {History : Type*}
          (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
          (completeRow : History→Point→GR→GA→Bool)
          (step : History→Block D (GR×GA)→History) (h : History),
          Tails N n p Q r (f Q r) xs K rational algebraic →
          abortProbability (blocks D (GR×GA))
            (observe N D K (sourceCall N n p Q r (f Q r) xs rational algebraic completeRow)) step N reserve h≤
            1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  filter_upwards [FifthPrintedStoppedSource.actual rh reserve reservePos,
    FifthPrintedStoppedSource.printedPrices rh reserve reservePos] with N counter prices
  intro n p Q r deg hp hQ hr C f xs done test passing D K GR GA _ _ _ _ History R A finish step h tails
  let call := sourceCall N n p Q r (f Q r) xs R A finish
  obtain ⟨_,_,_,pQ⟩ := prices n p Q r deg hp hQ hr C f xs test passing
  have prime := hp.1
  have K_Z : K⊆smoothPoints N n p Q r (f Q r) xs := by
    dsimp only [K,cleanPoints]
    exact Finset.sdiff_subset
  have law := gates prime hQ hr pQ (f Q r) xs done K K_Z R A finish tails
  exact counter n p Q r deg hp hQ hr C f xs test passing call step h law

end FifthPrintedGateWiring

#print axioms FifthPrintedGateWiring.rationalVerifiedPoint
#print axioms FifthPrintedGateWiring.algebraicVerifiedPoint
#print axioms FifthPrintedGateWiring.cleanNumericallyGood
#print axioms FifthPrintedGateWiring.tailsFromTrees
#print axioms FifthPrintedGateWiring.gates
#print axioms FifthPrintedGateWiring.actual
