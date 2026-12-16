module

public import MainRoutedRaw
public import FifthPrintedGateWiring

@[expose] public section

/-! Astra 6.2. Verification of actual factor-list reports on a routed
source rank. Recognition budgets are on reached histories. -/
noncomputable section
namespace MainRoutedGate
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedOwn MainRoutedRaw FifthOwnRationalPopulation
open FifthPrintedStoppedSource
open FifthOwnRawSearch (rankSpace rankHit ranks)
open FifthPrintedGateWiring (Report TreeResult accepts acceptsSmooth globalFactor globalFactorSound
  rationalArgument algebraicArgument rawChecks paid misses incompleteTrees missesFromTrees
  decodedInDomain reject)
open scoped Classical Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 3500000
variable {GR GA History : Type*}

theorem rationalVerifiedPoint {win : Fin 5} {N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) {v : Point} (hv : v∈domain N win p Q r)
    (basic : rawChecks v) {L : SmallPart.Factors}
    (checked : accepts (rationalCutoff N) (rationalArgument p Q r v) L) :
    v∈rationalPoints N win p Q r := by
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
  have num : k∈nums (rationalCutoff N) (fieldHeight N) (sourceWidth N win) p := by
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
  have aa : v.1<r*sourceWidth N win+1 := by
    have b := (Nat.mul_le_mul_right (sourceWidth N win) r1)
    rw [one_mul] at b
    exact ((mem_range.mp av).trans_le b).trans (Nat.lt_succ_self _)
  unfold rationalPoints points FifthOwnRationalPopulation.dens RationalPointInverse.raw
  apply Finset.mem_filter.mpr
  simp only [childDenominators,PhysicalRationalHistogram.numerator]
  have bp : v.2.Prime := basic.1
  dsimp only [k,rationalArgument] at num phaseEq
  with_reducible
    exact ⟨mem_product.mpr ⟨mem_range.mpr aa,mem_filter.mpr ⟨bv,bp⟩⟩,num,phaseEq,Subsingleton.elim _ _⟩

theorem algebraicVerifiedPoint {win : Fin 5} {N n p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    {xs : List (Option ℤ)} (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    {v : Point} (hv : v∈rationalPoints N win p Q r) {L : SmallPart.Factors}
    (checked : accepts (childCeiling N win) (algebraicArgument n Q r f xs v) L) :
    v∈ordinaryPoints N n win p Q r f xs := by
  simp only [ordinaryPoints,if_pos done,mem_filter]
  with_reducible refine ⟨hv,?_⟩
  have sm := acceptsSmooth checked
  simpa only [FifthOwnFieldCount.fieldValue,←done,algebraicArgument,FieldIncidences.norm] using sm

theorem rationalCleanPoint {win : Fin 5} {N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) {v : Point} (hv : v∈rationalPoints N win p Q r) :
    rawChecks v ∧ SmoothIntervals.smooth (rationalCutoff N) (rationalArgument p Q r v) := by
  unfold rationalPoints at hv
  have point := by
    with_reducible exact @physical (rationalCutoff N) (fieldHeight N) (sourceWidth N win) p Q r pp.pos hQ hr v hv
  obtain ⟨_,_,primitive,_,hb,k,hk,eq⟩ := point
  have he : rationalArgument p Q r v=k := by
    unfold rationalArgument
    rw [←eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pp.pos]
  exact ⟨⟨(denominatorData hb).1,primitive⟩,he ▸ (tagData pp.pos hk).2.2.2.1⟩

theorem algebraicCleanPoint {win : Fin 5} {N n p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    {xs : List (Option ℤ)} {v : Point} (hv : v∈ordinaryPoints N n win p Q r f xs) :
    SmoothIntervals.smooth (childCeiling N win) (algebraicArgument n Q r f xs v) := by
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    simp only [ordinaryPoints,if_neg h,Finset.notMem_empty] at hv
  simp only [ordinaryPoints,if_pos done,mem_filter] at hv
  simpa only [FifthOwnFieldCount.fieldValue,←done,algebraicArgument,FieldIncidences.norm] using hv.2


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
def sourceCall (win : Fin 5) (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (completeRow : History→Point→GR→GA→Bool)
    (h : History) (u : Block (domain N win p Q r) (GR×GA)) : Attempt :=
  (ranks (domain N win p Q r) u.1).elim reject (fun v =>
    atPoint N (rationalCutoff N) (childCeiling N win) (rationalArgument p Q r v)
      (algebraicArgument n Q r f xs v) (rawChecks v)
      (rational h v u.2.1) (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2))


private theorem decodeFlag {d : Option Point} {run : Point→Attempt} (flag : Attempt→Bool)
    (skip : flag reject=false)
    (h : flag (d.elim reject run)=true) :
    ∃ v,d=some v ∧ flag (run v)=true := by
  cases d with
  | none => simp only [Option.elim,skip,Bool.false_eq_true] at h
  | some v => exact ⟨v,rfl,h⟩

private theorem invokeData {win : Fin 5} {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {rational : History→Point→GR→Report} {algebraic : History→Point→GR→GA→Report}
    {completeRow : History→Point→GR→GA→Bool} {h : History}
    {u : Block (domain N win p Q r) (GR×GA)}
    (inv : (sourceCall win N n p Q r f xs rational algebraic completeRow h u).invoked=true) :
    ∃ v, ranks (domain N win p Q r) u.1=some v ∧ rawChecks v ∧
      accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v u.2.1).factors := by
  unfold sourceCall at inv
  have t := by
    with_reducible
      exact @decodeFlag (ranks (domain N win p Q r) u.1)
        (fun v => atPoint N (rationalCutoff N) (childCeiling N win) (rationalArgument p Q r v)
          (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
          (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2))
        Attempt.invoked (by unfold reject; rfl) inv
  obtain ⟨v,hv,hit⟩ := t
  have b := by
    with_reducible
      exact @atPointInvoked N (rationalCutoff N) (childCeiling N win) (rationalArgument p Q r v)
        (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
        (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2) hit
  obtain ⟨a,b⟩ := b
  exact ⟨v,hv,a,b⟩

private theorem verifyData {win : Fin 5} {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {rational : History→Point→GR→Report} {algebraic : History→Point→GR→GA→Report}
    {completeRow : History→Point→GR→GA→Bool} {h : History}
    {u : Block (domain N win p Q r) (GR×GA)}
    (hit : (sourceCall win N n p Q r f xs rational algebraic completeRow h u).verified=true) :
    (sourceCall win N n p Q r f xs rational algebraic completeRow h u).invoked=true ∧
    ∃ v, ranks (domain N win p Q r) u.1=some v ∧ rawChecks v ∧
      accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v u.2.1).factors ∧
      accepts (childCeiling N win) (algebraicArgument n Q r f xs v) (algebraic h v u.2.1 u.2.2).factors := by
  unfold sourceCall at hit ⊢
  have t := by
    with_reducible
      exact @decodeFlag (ranks (domain N win p Q r) u.1)
        (fun v => atPoint N (rationalCutoff N) (childCeiling N win) (rationalArgument p Q r v)
          (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
          (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2))
        Attempt.verified (by unfold reject; rfl) hit
  obtain ⟨v,hv,got⟩ := t
  have data := by
    with_reducible
      exact @atPointVerified N (rationalCutoff N) (childCeiling N win) (rationalArgument p Q r v)
        (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
        (fun _ => algebraic h v u.2.1 u.2.2) (fun _ => completeRow h v u.2.1 u.2.2) got
  obtain ⟨inv,a,b,c⟩ := data
  rw [hv]
  exact ⟨inv,v,rfl,a,b,c⟩


structure Tails {GR GA : Type*} [Fintype GR] [Fintype GA] (win : Fin 5) (N n p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (K : Finset Point)
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report) : Prop where
  rationalBound : ∀h v,v∈K →
    16*(misses N (rationalCutoff N) (rationalArgument p Q r v) (rational h v)).card≤Fintype.card GR
  algebraicBound : ∀h v g,v∈K → globalFactor N (rational h v g)=none →
    accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v g).factors →
      16*(misses N (childCeiling N win) (algebraicArgument n Q r f xs v) (algebraic h v g)).card≤Fintype.card GA


theorem tailsFromTrees {win : Fin 5} {N n p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (K : Finset Point) (K_Z : K⊆ordinaryPoints N n win p Q r f xs)
    {GR GA : Type*} [Fintype GR] [Fintype GA]
    (rational : History→(v : Point)→GR→TreeResult (rationalArgument p Q r v))
    (algebraic : History→(v : Point)→GR→GA→TreeResult (algebraicArgument n Q r f xs v))
    (rationalBudget : ∀h v,v∈K →
      16*(incompleteTrees N (rationalCutoff N) (rational h v)).card≤Fintype.card GR)
    (algebraicBudget : ∀h v g,v∈K →
      globalFactor N ((rational h v g).report (rationalCutoff N))=none →
      accepts (rationalCutoff N) (rationalArgument p Q r v) ((rational h v g).report (rationalCutoff N)).factors →
      16*(incompleteTrees N (childCeiling N win) (algebraic h v g)).card≤Fintype.card GA) :
    Tails win N n p Q r f xs K (fun h v g => (rational h v g).report (rationalCutoff N))
      (fun h v g j => (algebraic h v g j).report (childCeiling N win)) := by
  constructor
  · intro h v hv
    have point : v∈rationalPoints N win p Q r := by
      have sm : v∈ordinaryPoints N n win p Q r f xs := K_Z hv
      have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
        by_contra h
        simp only [ordinaryPoints,if_neg h,Finset.notMem_empty] at sm
      simp only [ordinaryPoints,if_pos done,mem_filter] at sm
      with_reducible exact sm.1
    have smooth := by
      with_reducible exact (@rationalCleanPoint win N p Q r pp hQ hr v point).2
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N (rationalCutoff N) (rational h v) smooth)).trans
      (rationalBudget h v hv)
  · intro h v g hv noR okR
    have point : v∈ordinaryPoints N n win p Q r f xs := K_Z hv
    have smooth := by
      with_reducible exact @algebraicCleanPoint win N n p Q r f xs v point
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N (childCeiling N win) (algebraic h v g) smooth)).trans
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

theorem gates {win : Fin 5} {N n p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (K : Finset Point) (K_Z : K⊆ordinaryPoints N n win p Q r f xs)
    {GR GA : Type*} [Fintype GR] [Fintype GA]
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (completeRow : History→Point→GR→GA→Bool)
    (tails : Tails win N n p Q r f xs K rational algebraic) :
    let D := domain N win p Q r
    Gates D (rationalPoints N win p Q r) (ordinaryPoints N n win p Q r f xs) K
      (observe N D K (sourceCall win N n p Q r f xs rational algebraic completeRow)) := by
  intro D
  constructor
  · intro h k g hv
    simp only [observe] at hv
    have row := by
      with_reducible
        exact @invokeData _ _ _ win N n p Q r f xs rational algebraic completeRow h (k,g) hv
    obtain ⟨v,decode,basic,paid⟩ := row
    have raw : v∈domain N win p Q r := by
      with_reducible exact @decodedInDomain (domain N win p Q r) k v decode
    have point : v∈rationalPoints N win p Q r := by
      with_reducible exact @rationalVerifiedPoint win N p Q r pp hQ hr pQ v raw basic _ paid
    simp only [rankHit,mem_filter,mem_univ,true_and]
    with_reducible exact ⟨v,point,decode⟩
  · intro h k g hv
    simp only [observe] at hv
    have row := by
      with_reducible
        exact @verifyData _ _ _ win N n p Q r f xs rational algebraic completeRow h (k,g) hv
    obtain ⟨_,v,decode,basic,paid,alg⟩ := row
    have raw : v∈domain N win p Q r := by
      with_reducible exact @decodedInDomain (domain N win p Q r) k v decode
    have point : v∈rationalPoints N win p Q r := by
      with_reducible exact @rationalVerifiedPoint win N p Q r pp hQ hr pQ v raw basic _ paid
    have smooth : v∈ordinaryPoints N n win p Q r f xs := by
      with_reducible exact @algebraicVerifiedPoint win N n p Q r f xs done v point _ alg
    simp only [rankHit,mem_filter,mem_univ,true_and]
    with_reducible exact ⟨v,smooth,decode⟩
  · intro h k g hv
    simp only [observe] at hv ⊢
    with_reducible
      exact (@verifyData _ _ _ win N n p Q r f xs rational algebraic completeRow h (k,g) hv).1
  · intro h k hk
    simp only [rankHit,mem_filter,mem_univ,true_and] at hk
    obtain ⟨v,clean,decode⟩ := hk
    have smp : v∈ordinaryPoints N n win p Q r f xs := @K_Z v clean
    have rp : v∈rationalPoints N win p Q r := by
      simp only [ordinaryPoints,if_pos done,mem_filter] at smp
      with_reducible exact smp.1
    have basic := by
      with_reducible exact (@rationalCleanPoint win N p Q r pp hQ hr v rp).1
    let R := misses N (rationalCutoff N) (rationalArgument p Q r v) (rational h v)
    let A := fun g : GR => if globalFactor N (rational h v g)=none ∧
        accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v g).factors then
      misses N (childCeiling N win) (algebraicArgument n Q r f xs v) (algebraic h v g) else ∅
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
        paid N (childCeiling N win) (algebraicArgument n Q r f xs v) (algebraic h v g.1 g.2) := by
      by_contra no
      apply ar
      have reached : globalFactor N (rational h v g.1)=none ∧
          accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v g.1).factors :=
        ⟨noR,paidR⟩
      simp only [A,if_pos reached,misses,mem_filter,mem_univ,true_and]
      exact no
    have winAt := @reachedPointWin N (rationalCutoff N) (childCeiling N win) (rationalArgument p Q r v)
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

theorem ordinaryFirstHit (rh : RiemannHypothesis) (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (win : Fin 5) (p Q r n : ℕ),Tagged N win p →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)),
    xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) →
    let V := sourceWidth N win
    let D := domain N win p Q r
    let Z := ordinaryPoints N n win p Q r f xs
    let y := rationalCutoff N
    let M := fieldHeight N
    let mean := μ N n win p Q r f
    ¬bad (mesh N) y M V p Q r →
    ((rationalPoints N win p Q r).card:ℝ)*exp (-(algebraicLoss reserve*H N))≤mean →
    mean/2≤Z.card → (Z.card:ℝ)≤3*mean/2 →
    ∀ {GR GA : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA] {History : Type*}
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report),
    Tails win N n p Q r f xs Z rational algebraic →
    ∀ (step : History→Block D (GR×GA)→History) (h : History),
      abortProbability (blocks D (GR×GA))
        (observe N D Z (sourceCall win N n p Q r f xs rational algebraic (fun _ _ _ _ => false)))
        step N reserve h ≤ 1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  filter_upwards [stoppedFirstHit reserve positive,referencePrice rh,originalPopulation rh,ownInputs]
      with N stop ref pop inputs
  intro win p Q r n hp hQ hr f xs done V D Z y M mean good mlow zlow zhigh
    GR GAi₁ GRn GA GAi₂ GAn History rational algebraic tails step h
  obtain ⟨_,_,_,short,_,_,_,_,_,_,_,_,_,_,_⟩ := inputs win p hp
  have pQ : p<Q := ((le_max_left _ _).trans ((le_max_left _ _).trans short)).trans_lt
    (fieldPrimeData hQ).2.1
  have m := (pop win p hp).2.1 Q hQ r hr good
  have mR : reference y M V p/2≤(rationalPoints N win p Q r).card := by
    simpa only [rationalPoints] using m.1
  have c : mean/4≤(Z.card:ℝ) := by linarith only [zlow,(Nat.cast_nonneg Z.card : (0:ℝ)≤Z.card)]
  have sub : Z⊆Z := Finset.Subset.refl _
  have gates' := gates hp.1 hQ hr pQ f xs done Z sub rational algebraic (fun _ _ _ _ => false) tails
  with_reducible
    exact stop win p Q r n hp hQ hr f xs Z sub (ref win p hp) mR mlow zhigh c _ step h gates'

#print axioms MainRoutedGate.ordinaryFirstHit
#print axioms MainRoutedGate.tailsFromTrees
private theorem atPointComplete {N y z a b : ℕ} {rawOK : Prop}
    (rat : Report) (alg : Unit→Report) (finished : Unit→Bool)
    (vh : (atPoint N y z a b rawOK rat alg finished).verified=true) :
    (atPoint N y z a b rawOK rat alg finished).completedRow=finished () := by
  unfold atPoint at vh ⊢
  split at vh
  · rename_i raw
    rw [if_pos raw]
    split at vh
    · contradiction
    · rename_i noR
      rw [if_neg noR]
      split at vh
      · rename_i paid
        rw [if_pos paid]
        dsimp only at vh ⊢
        split at vh
        · contradiction
        · rename_i noA
          rw [if_neg noA]
          split at vh
          · rename_i verified
            rw [if_pos verified]
          · contradiction
      · contradiction
  · contradiction

/-- A verified decoded trial completes precisely when its supplied
child-certificate computation returns true. The gate does not infer completion
from membership in the analyst's clean set. -/
theorem verifiedCompletion {win : Fin 5} {N n p Q r : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (finished : History→Point→GR→GA→Bool) (h : History) (u : Block (domain N win p Q r) (GR×GA)) (v : Point)
    (rank : ranks (domain N win p Q r) u.1=some v)
    (verified : (sourceCall win N n p Q r f xs rational algebraic finished h u).verified=true) :
    (sourceCall win N n p Q r f xs rational algebraic finished h u).completedRow=finished h v u.2.1 u.2.2 := by
  unfold sourceCall at verified ⊢
  rw [rank] at verified ⊢
  dsimp only [Option.elim] at verified ⊢
  with_reducible
    exact @atPointComplete N (rationalCutoff N) (childCeiling N win) (rationalArgument p Q r v)
      (algebraicArgument n Q r f xs v) (rawChecks v) (rational h v u.2.1)
      (fun _=>algebraic h v u.2.1 u.2.2) (fun _=>finished h v u.2.1 u.2.2) verified

#print axioms MainRoutedGate.verifiedCompletion
theorem verifiedReports {win : Fin 5} {N n p Q r : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (finished : History→Point→GR→GA→Bool) (h : History) (u : Block (domain N win p Q r) (GR×GA)) (v : Point)
    (rank : ranks (domain N win p Q r) u.1=some v)
    (verified : (sourceCall win N n p Q r f xs rational algebraic finished h u).verified=true) :
    rawChecks v ∧ accepts (rationalCutoff N) (rationalArgument p Q r v) (rational h v u.2.1).factors ∧
    accepts (childCeiling N win) (algebraicArgument n Q r f xs v) (algebraic h v u.2.1 u.2.2).factors := by
  obtain ⟨w,hw,data⟩ := (verifyData verified).2
  have eq : w=v := Option.some.inj (hw.symm.trans rank)
  exact eq ▸ data

#print axioms MainRoutedGate.verifiedReports
/-- The same numerical gate at an arbitrary ranked rectangle. Both arguments
are physical integers fixed by the point and its already sampled field. -/
def rankCall (D : Finset Point) (N y z : ℕ) (a b : Point→ℕ)
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (completeRow : History→Point→GR→GA→Bool) (h : History) (u : Block D (GR×GA)) : Attempt :=
  (ranks D u.1).elim reject (fun v=>atPoint N y z (a v) (b v) (rawChecks v)
    (rational h v u.2.1) (fun _=>algebraic h v u.2.1 u.2.2) (fun _=>completeRow h v u.2.1 u.2.2))

theorem rankGates (D R Z K : Finset Point) (N y z : ℕ) (a b : Point→ℕ)
    (ratPoint : ∀v∈D,rawChecks v → ∀factors,accepts y (a v) factors → v∈R)
    (algPoint : ∀v∈R,∀factors,accepts z (b v) factors → v∈Z)
    (cleanBasic : ∀v∈K,rawChecks v)
    [Fintype GR] [Fintype GA]
    (rational : History→Point→GR→Report) (algebraic : History→Point→GR→GA→Report)
    (completeRow : History→Point→GR→GA→Bool)
    (rBound : ∀h v,v∈K → 16*(misses N y (a v) (rational h v)).card≤Fintype.card GR)
    (aBound : ∀h v g,v∈K → globalFactor N (rational h v g)=none →
      accepts y (a v) (rational h v g).factors → 16*(misses N z (b v) (algebraic h v g)).card≤Fintype.card GA) :
    Gates D R Z K (observe N D K (rankCall D N y z a b rational algebraic completeRow)) := by
  let run (h : History) (g : GR×GA) (v : Point) := atPoint N y z (a v) (b v) (rawChecks v) (rational h v g.1)
    (fun _ => algebraic h v g.1 g.2) (fun _ => completeRow h v g.1 g.2)
  constructor
  · intro h k g hv
    change ((ranks D k).elim reject (run h g)).invoked=true at hv
    obtain ⟨v,dec,action⟩:=decodeFlag Attempt.invoked rfl hv
    obtain ⟨basic,paidR⟩:=atPointInvoked action
    exact mem_filter.mpr ⟨mem_univ _,v,ratPoint v (decodedInDomain dec) basic _ paidR,dec⟩
  · intro h k g hv
    change ((ranks D k).elim reject (run h g)).verified=true at hv
    obtain ⟨v,dec,action⟩:=decodeFlag Attempt.verified rfl hv
    obtain ⟨_,basic,paidR,paidA⟩:=atPointVerified action
    exact mem_filter.mpr ⟨mem_univ _,v,algPoint v (ratPoint v (decodedInDomain dec) basic _ paidR) _ paidA,dec⟩
  · intro h k g hv
    change ((ranks D k).elim reject (run h g)).verified=true at hv
    obtain ⟨v,dec,action⟩:=decodeFlag Attempt.verified rfl hv
    change ((ranks D k).elim reject (run h g)).invoked=true
    rw [dec]
    exact (atPointVerified action).1
  · intro h k hk
    simp only [rankHit,mem_filter,mem_univ,true_and] at hk
    obtain ⟨v,clean,decode⟩:=hk
    have basic:=cleanBasic v clean
    let R := misses N (y) (a v) (rational h v)
    let A := fun g : GR => if globalFactor N (rational h v g)=none ∧
        accepts (y) (a v) (rational h v g).factors then
      misses N (z) (b v) (algebraic h v g) else ∅
    let B := (univ : Finset (GR×GA)).filter (fun u => u.2∈A u.1)
    have boundA (g : GR) : 16*(A g).card≤Fintype.card GA := by
      dsimp only [A]
      split
      · rename_i reached
        exact aBound h v g clean reached.1 reached.2
      · simp
    have bc : B.card=∑g : GR,(A g).card := cardByFibre A
    have prodA : 16*B.card≤Fintype.card (GR×GA) := by
      rw [bc,mul_sum,Fintype.card_prod]
      exact (sum_le_sum (s:=univ) (fun g _ => boundA g)).trans_eq (by simp)
    have prodR : 16*(R ×ˢ (univ : Finset GA)).card≤Fintype.card (GR×GA) := by
      rw [card_product,card_univ,Fintype.card_prod,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (rBound h v clean)
    refine ⟨R ×ˢ univ,B,prodR,prodA,?_⟩
    intro g gr ga
    have nr : g.1∉R := fun yes => gr (mem_product.mpr ⟨yes,mem_univ _⟩)
    have ar : g.2∉A g.1 := fun yes => ga (mem_filter.mpr ⟨mem_univ _,yes⟩)
    have ratOK : paid N (y) (a v) (rational h v g.1) := by
      by_contra no
      exact nr (mem_filter.mpr ⟨mem_univ _,no⟩)
    have algOK (noR : globalFactor N (rational h v g.1)=none)
        (paidR : accepts (y) (a v) (rational h v g.1).factors) :
        paid N (z) (b v) (algebraic h v g.1 g.2) := by
      by_contra no
      apply ar
      have reached : globalFactor N (rational h v g.1)=none ∧
          accepts (y) (a v) (rational h v g.1).factors :=
        ⟨noR,paidR⟩
      simp only [A,if_pos reached,misses,mem_filter,mem_univ,true_and]
      exact no
    have winAt := @reachedPointWin N (y) (z) (a v)
      (b v) (rawChecks v) (rational h v g.1)
      (fun _ => algebraic h v g.1 g.2) (fun _ => completeRow h v g.1 g.2) basic ratOK algOK
    apply (observeWin N D K _ h (k,g)).mpr
    unfold rankCall
    rw [decode]
    rcases winAt with factor|verified
    · exact Or.inl factor
    · have rank : k∈rankHit D K := by
        simp only [rankHit,mem_filter,mem_univ,true_and]
        with_reducible exact ⟨v,clean,decode⟩
      exact Or.inr ⟨verified,Or.inl rank⟩

theorem rankVerified (D : Finset Point) (N y z : ℕ) (a b : Point→ℕ)
    (rat : History→Point→GR→Report) (alg : History→Point→GR→GA→Report)
    (finished : History→Point→GR→GA→Bool) (h : History) (u : Block D (GR×GA)) (v : Point)
    (rank : ranks D u.1=some v)
    (hit : (rankCall D N y z a b rat alg finished h u).verified=true) :
    accepts y (a v) (rat h v u.2.1).factors ∧ accepts z (b v) (alg h v u.2.1 u.2.2).factors ∧
    (rankCall D N y z a b rat alg finished h u).completedRow=finished h v u.2.1 u.2.2 := by
  unfold rankCall at hit ⊢
  rw [rank] at hit ⊢
  dsimp only [Option.elim] at hit ⊢
  let rr:=rat h v u.2.1
  let aa:=fun _ : Unit=>alg h v u.2.1 u.2.2
  let cc:=fun _ : Unit=>finished h v u.2.1 u.2.2
  have recovered:=@atPointVerified N y z (a v) (b v) (rawChecks v) rr aa cc hit
  exact ⟨recovered.2.2.1,recovered.2.2.2,@atPointComplete N y z (a v) (b v) (rawChecks v) rr aa cc hit⟩

end MainRoutedGate


#print axioms MainRoutedGate.rankGates
#print axioms MainRoutedGate.rankVerified
