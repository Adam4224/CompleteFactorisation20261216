module

public import MainInternalPhysicalSearch
public import MainInternalRecognizable
public import MainInternalChildWitness

@[expose] public section

/-! Astra 6.2. The three printed inverse odds on a live good internal
label, its actual verified-candidate population and its full child mask. -/
noncomputable section
namespace MainInternalRecognizedSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational OriginalMainRootedResidual OriginalMainLocalCount FifthIncomingPublic
open MainParentChildIncidences MainParentChildExchange MainActualRecursiveMass MainActualRecursiveTree
open MainActualDescentDepth MainReciprocalChildSum
open FifthOwnRationalPopulation (timeTop)
open MainInternalCleanQuotas (raw alg)
open FifthPrintedGateWiring (TreeResult globalFactor accepts acceptsSmooth incompleteTrees)
open FifthPrintedStoppedSource
open FifthOwnRawSearch (ranks)
open MainTopChildWitness (completeChildren)
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 7500000

theorem hit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n e p h : ℕ) (A : BaseFamily N n) [Fact p.Prime],
      n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 2^baseBits N≤p → p≤2^e → 2^step N e<p →
      0<N → ¬N.Prime → (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(s : ZMod p) (xs : List (Option ℤ)),xs.length=n+2 →
      marked Q r (fieldForm A Q r) s xs → ¬failedTree A (h+1) e p Q r s xs →
      let θ:=printedTheta N e
      let V:=internalWidth N e
      let S:=carrier (y N) (M N) V Q r
      let F:=tapeForm Q r (fieldForm A Q r) xs
      let T:=FifthChildRationalPopulation.rawBox p (M N) V Q r s
      let Y:=2^step N e
      let B:=failedTree A h (step N e)
      let K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
        (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
      let a:=fun v : Point=>r*v.2-Q*v.1
      let b:=fun v : Point=>FieldIncidences.norm F v/p
      ∀ {GR GA H : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
        (rat : H→(v : Point)→GR→TreeResult (a v)) (rec : H→(v : Point)→GR→GA→TreeResult (b v))
        (complete : H→Point→GR→GA→Bool) (update : H→Block T (GR×GA)→H) (initial : H),
      let call:=MainRoutedGate.rankCall T N (y N) Y a b (fun k v g=>(rat k v g).report (y N))
        (fun k v g j=>(rec k v g j).report Y) complete
      let trial:=observe N T K call
      let L:=FifthPrintedRawQuota.repeats N
      let rs:=rawFromInverse (raw N e) N
      let as:=4096*alg N e*L
      let cs:=128*L
      let ts:=tapes (blocks T (GR×GA)) rs
      (∀k v,SmoothIntervals.smooth (y N) (a v) → 16*(incompleteTrees N (y N) (rat k v)).card≤Fintype.card GR) →
      (∀k v g,SmoothIntervals.smooth Y (b v) →
        (∀q : ℕ,q.Prime → 2^baseBits N<q → q∣b v → ¬NumericalPrimeBands.bad q) →
        globalFactor N ((rat k v g).report (y N))=none →
        accepts (y N) (a v) ((rat k v g).report (y N)).factors →
        16*(incompleteTrees N Y (rec k v g)).card≤Fintype.card GA) →
      16*2^N.size*(N.size+1)*CommonField.mass ts (fun us=>CommonField.flag (aborts trial update us as cs initial))≤ts.length := by
  filter_upwards [MainInternalPhysicalSearch.hit rh grh,MainInternalRecognizable.divisors,
    FifthOwnSource.prices] with N stop factorable prices
  intro n e p h A fp deg lo hi pl ph live npos comp rough Q hQ r hr s xs len mark good θ V S F T Y B K a b GR GA H fg ng fa na rat rec complete update initial call trial L rs as cs ts ratBudget algBudget
  let Z:=FieldIncidences.candidates F S Y p s.val
  have root : FieldIncidences.isRoot F p s.val := by
    simpa only [F,onMark (fieldForm A Q r) s xs len mark] using mark.2.2
  have kz : K⊆Z := filter_subset _ _
  have shapes (v : Point) (hv : v∈K) :
      SmoothIntervals.smooth (y N) (a v) ∧ SmoothIntervals.smooth Y (b v) :=
    ((MainInternalNumerical.shape (y:=y N) (V:=V) (z:=Y) s F hQ hr root).2.2 v (kz hv)).2
  have roughY : ∀l : ℕ,l.Prime → l≤y N → ¬l∣N := by
    intro l pr cap
    exact rough l pr (cap.trans prices.2.1)
  refine stop n e p h A deg lo hi pl ph live roughY Q hQ r hr s xs len mark good
    (GR:=GR) (GA:=GA) (H:=H) rat rec complete update initial ?_ ?_
  · intro k v hv
    with_reducible exact ratBudget k v (shapes v hv).1
  · intro k v g hv nr ok
    have every (q : ℕ) (pr : q.Prime) (above : 2^baseBits N<q) (divides : q∣b v) : ¬NumericalPrimeBands.bad q := by
      with_reducible exact factorable e n p h A s lo hi npos comp rough Q hQ r hr xs len mark v hv q pr above divides
    with_reducible exact algBudget k v g (shapes v hv).2 every nr ok

/-- Merge repeated records of a rational prime before reducing its valuation modulo two. -/
def ledgerExponent (q : ℕ) (fs : SmallPart.Factors) : ℕ :=
  (fs.map fun z=>if z.1=q then z.2 else 0).sum

private theorem exponentValue (q : ℕ) (fs : SmallPart.Factors)
    (verified : ∀z∈fs,z.1.Prime) :
    SmallPart.value fs≠0 ∧ (SmallPart.value fs).factorization q=ledgerExponent q fs := by
  induction fs with
  | nil => simp [SmallPart.value,ledgerExponent]
  | cons z zs ih =>
    have p := verified z (List.mem_cons_self ..)
    obtain ⟨rest,ex⟩ := ih (fun w hw=>verified w (List.mem_cons_of_mem _ hw))
    have head := pow_ne_zero z.2 p.ne_zero
    refine ⟨mul_ne_zero head rest,?_⟩
    change (z.1^z.2*SmallPart.value zs).factorization q=ledgerExponent q (z::zs)
    rw [Nat.factorization_mul head rest,Finsupp.add_apply,p.factorization_pow,ex]
    simp only [ledgerExponent,List.map_cons,List.sum_cons,Finsupp.single_apply]

theorem checkedExponent (q cutoff x : ℕ) (fs : SmallPart.Factors) (verified : accepts cutoff x fs) :
    ledgerExponent q fs=x.factorization q := by
  have ex:= (exponentValue q fs (fun z hz=>(verified.2.1 z hz).1)).2
  rw [verified.2.2] at ex
  exact ex.symm

/-- The input bad integer is computed from the field; its prime factors
do not have to be enumerated. Calling code checks the base cutoff separately. -/
def needsChild (bad : ℤ) (fs : SmallPart.Factors) (q : ℕ) : Bool :=
  decide (¬(q:ℤ)∣bad ∧ ledgerExponent q fs % 2=1)

theorem needsChild_iff (bad : ℤ) (q cutoff x : ℕ) (fs : SmallPart.Factors)
    (verified : accepts cutoff x fs) :
    needsChild bad fs q=true ↔ ¬(q:ℤ)∣bad ∧ x.factorization q % 2=1 := by
  rw [needsChild,decide_eq_true_eq,checkedExponent q cutoff x fs verified]

/-- An occurrence that requires no recursive call is complete immediately. -/
def continueChild {H GR GA : Type*} (required : H→Point→GR→GA→ℕ→Bool)
    (child : H→Point→GR→GA→ℕ→Bool) (k : H) (v : Point) (g : GR) (j : GA) (q : ℕ) : Bool :=
  !(required k v g j q) || child k v g j q

private theorem primePowerEntry (q : ℕ) (prime : q.Prime) (fs : SmallPart.Factors)
    (good : ∀z∈fs,z.1.Prime ∧ 0<z.2) (dv : q∣SmallPart.value fs) :
    ∃k,(q,k)∈fs ∧ 0<k := by
  induction fs with
  | nil => exact (prime.not_dvd_one dv).elim
  | cons z zs ih =>
    rcases prime.dvd_mul.mp (show q∣z.1^z.2*SmallPart.value zs from dv) with head|tail
    · obtain ⟨zp,zk⟩ := good z (List.mem_cons_self ..)
      have eq := (Nat.prime_dvd_prime_iff_eq prime zp).mp (prime.dvd_of_dvd_pow head)
      exact ⟨z.2,by simpa only [eq] using (List.mem_cons_self (a := z) (l := zs)),zk⟩
    · obtain ⟨k,mem,pos⟩ := ih (fun w hw=>good w (List.mem_cons_of_mem _ hw)) tail
      exact ⟨k,List.mem_cons_of_mem _ mem,pos⟩

theorem carry {N n e p h Q r : ℕ} (A : BaseFamily N n) (s : ZMod p) (xs : List (Option ℤ))
    (small : p≤2^step N e) :
    failedTree A (h+1) e p Q r s xs ↔ failedTree A h (step N e) p Q r s xs := by
  simp only [failedTree,extend,if_pos small]

theorem nextCall : ∀ᶠ N : ℕ in atTop,∀(e n p h : ℕ) (A : BaseFamily N n) (s : ZMod p),
    baseBits N≤e → e≤firstBits N → 2^step N e<p → 0<N → ¬N.Prime →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),xs.length=n+2 →
    marked Q r (fieldForm A Q r) s xs →
    let θ:=printedTheta N e
    let V:=internalWidth N e
    let D:=FifthChildRationalPopulation.rawBox p (M N) V Q r s
    let S:=carrier (y N) (M N) V Q r
    let Y:=2^step N e
    let F:=tapeForm Q r (fieldForm A Q r) xs
    let B:=failedTree A h (step N e)
    let K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
      (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
    let a:=fun v : Point=>r*v.2-Q*v.1
    let b:=fun v : Point=>FieldIncidences.norm F v/p
    ∀ {H GR GA : Type*} (rat : H→(v : Point)→GR→TreeResult (a v))
      (rec : H→(v : Point)→GR→GA→TreeResult (b v))
      (required child : H→Point→GR→GA→ℕ→Bool) (update : H→Block D (GR×GA)→H)
      (us : List (Block D (GR×GA))) (ac cc : ℕ) (initial : H),
    let rational:=fun k v g=>(rat k v g).report (y N)
    let algebraic:=fun k v g j=>(rec k v g j).report Y
    let finish:=fun k v g j=>completeChildren (2^baseBits N) (algebraic k v g j).factors
      (continueChild required child k v g j)
    let call:=MainRoutedGate.rankCall D N (y N) Y a b rational algebraic finish
    aborts (observe N D ∅ call) update us ac cc initial=true →
    aborts (observe N D K call) update us ac cc initial=true ∨
    ∃k u v q,RecursiveStoppedWitness.Reached (observe N D K call) update us ac cc initial k u ∧
      ranks D u.1=some v ∧ v∈K ∧ (call k u).verified=true ∧ q.Prime ∧
      2^baseBits N<q ∧ q≤Y ∧ q<p ∧ q∣b v ∧
      accepts Y (b v) (algebraic k v u.2.1 u.2.2).factors ∧
      (∃f,(q,f)∈(algebraic k v u.2.1 u.2.2).factors ∧ 0<f) ∧
      required k v u.2.1 u.2.2 q=true ∧ child k v u.2.1 u.2.2 q=false ∧
      ((1<q ∧ q<N ∧ q∣N) ∨
       let t : ZMod q:=(v.1:ZMod q)*(v.2:ZMod q)⁻¹
       marked Q r (fieldForm A Q r) t xs ∧ ¬B q Q r t xs) := by
  filter_upwards [MainInternalChildWitness.actual] with N witness
  intro e n p h A s lo hi live npos composite Q hQ r hr xs len mark θ V D S Y F B K a b
    H GR GA rat rec required child update us ac cc initial rational algebraic finish call real
  cases stopped : aborts (observe N D K call) update us ac cc initial
  · right
    obtain ⟨k,u,v,q,reached,rank,clean,verified,prime,above,cap,divides,failed,good⟩ :=
      witness e n p h A s lo hi npos composite Q hQ r hr xs len mark rational algebraic
        (continueChild required child) update us ac cc initial real stopped
    have needed : required k v u.2.1 u.2.2 q=true := by
      cases t : required k v u.2.1 u.2.2 q <;> simp_all only [continueChild,Bool.not_false,
        Bool.true_or,Bool.true_eq_false]
    have loss : child k v u.2.1 u.2.2 q=false := by
      simpa only [continueChild,needed,Bool.not_true,Bool.false_or] using failed
    have report := (MainRoutedGate.rankVerified D N (y N) Y a b rational algebraic finish k u v rank verified).2.1
    have entry := primePowerEntry q prime (algebraic k v u.2.1 u.2.2).factors
      (fun z hz=>⟨(report.2.1 z hz).1,(report.2.1 z hz).2.2⟩) (report.2.2.symm ▸ divides)
    exact ⟨k,u,v,q,reached,rank,clean,verified,prime,above,cap,cap.trans_lt live,divides,
      report,entry,needed,loss,good⟩
  · exact Or.inl rfl

theorem restoreParent {Y p x : ℕ} (parent : p.Prime) (above : Y<p) (divides : p∣x)
    (fs : SmallPart.Factors) (verified : accepts Y (x/p) fs) :
    accepts p x ((p,1)::fs) ∧ x.factorization p=1 ∧
      ∀q≠p,x.factorization q=(x/p).factorization q := by
  have prod : p*(x/p)=x := Nat.mul_div_cancel' divides
  have pos : 0<x := prod ▸ Nat.mul_pos parent.pos verified.1
  have restored : accepts p x ((p,1)::fs) := by
    refine ⟨pos,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with eq|entry
      · subst z
        exact ⟨parent,le_rfl,Nat.zero_lt_one⟩
      · obtain ⟨prime,cap,positive⟩:=verified.2.1 z entry
        exact ⟨prime,cap.trans above.le,positive⟩
    · change p^1*SmallPart.value fs=x
      rw [pow_one,verified.2.2,prod]
  have np : ¬p∣x/p := by
    intro d
    have lt := Nat.mem_smoothNumbers'.mp (acceptsSmooth verified) p parent d
    omega
  have no : (x/p).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd np
  refine ⟨restored,?_,?_⟩
  · rw [←checkedExponent p p x ((p,1)::fs) restored]
    simp only [ledgerExponent,List.map_cons,List.sum_cons,if_pos rfl]
    change 1+ledgerExponent p fs=1
    rw [checkedExponent p Y (x/p) fs verified,no,Nat.add_zero]
  · intro q ne
    rw [←checkedExponent q p x ((p,1)::fs) restored]
    have ne' : p≠q := Ne.symm ne
    simp only [ledgerExponent,List.map_cons,List.sum_cons,if_neg ne',Nat.zero_add]
    exact checkedExponent q Y (x/p) fs verified

end MainInternalRecognizedSearch
#print axioms MainInternalRecognizedSearch.nextCall
#print axioms MainInternalRecognizedSearch.carry
#print axioms MainInternalRecognizedSearch.needsChild_iff
#print axioms MainInternalRecognizedSearch.hit
#print axioms MainInternalRecognizedSearch.restoreParent
