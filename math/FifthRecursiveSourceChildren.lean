module

public import MainInternalRecursiveEntry
public import MainTopChildWitness

@[expose] public section

/-! Astra 6.2. A verified fifth-source norm determines same-field requests
for exactly its odd, good, above-base prime factors. -/
noncomputable section
namespace FifthRecursiveSourceChildren
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthIncomingAllPrimes FifthSourceIncidence FifthOwnRationalPopulation
open MainActualRecursiveTree MainInternalRecursiveExecution MainInternalChildLoop
open MainInternalDepthFirst MainTopRecursiveSearch FifthPrintedStoppedSource
open FifthIncomingPublic (marked)
open FifthPrintedGateWiring (accepts)
open MainParentChildIncidences (tapeForm)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
universe u

theorem windowOctave {N p : ℕ} (win : printedWindow N p) :
    ∃ P, PrintedOctave N P ∧ p∈sourcePrimes P := by
  obtain ⟨prime,s,band,inside⟩ := win
  have sp : 0<s := by
    by_contra! z
    have : s=0 := by omega
    subst s
    simp at inside
  have two : 2*2^(s-1)=2^s := by
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (by omega : 1≤s)]
  exact ⟨2^(s-1),⟨s,band,sp,rfl⟩,mem_filter.mpr ⟨two.symm ▸ inside,prime⟩⟩

theorem childAt (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (n p Q r : ℕ) (A : OriginalMainLocalCount.BaseFamily N n)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)),
    printedWindow N p → Q∈fieldPrimes (M N) → r∈offsets (M N) → xs.length=n+2 →
    (∀q : ℕ,q.Prime → q≤FifthOwnSeparated.roughCutoff N → ¬q∣N) →
    f Q r=OriginalMainLocalCount.fieldForm A Q r →
    FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ) →
    ∀ v∈cleaned (failedTree A N.size.size (firstBits N)) N n p Q r f xs,
    ∀ q : ℕ,q.Prime → 2^baseBits N<q → q≤childY N →
    q∣FieldIncidences.norm (sampledForm Q r (f Q r) xs) v →
    marked Q r (OriginalMainLocalCount.fieldForm A Q r) (pointSlope q v) xs ∧
      ¬failedTree A N.size.size (firstBits N) q Q r (pointSlope q v) xs := by
  filter_upwards [FifthSourceIncidence.printedGuards rh] with N geom
  intro n p Q r A f xs win hQ hr len rough forms anchor v hv q prime lo hi divides
  obtain ⟨P,band,pP⟩ := windowOctave win
  obtain ⟨qQ,qV,qY⟩ := (geom P band).2.2 q hi
  have parts := mem_sdiff.mp hv
  letI : Fact q.Prime := ⟨prime⟩
  have charge := (chargedPoint pP hQ hr (qQ Q hQ) qV (rough q prime qY) (f Q r) anchor len parts.1 divides).1
  refine ⟨forms ▸ charge,?_⟩
  intro failure
  apply parts.2
  let c : Incoming N := ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,prime⟩⟩
  simp only [lostPoints,mem_filter]
  exact ⟨parts.1,c,divides,failure⟩

abbrev ChildTape (N Q r : ℕ) (GR GA : Type u) := FamilyTape N Q r GR GA N.size.size (firstBits N)

def dispatch {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (state : H) (q : ℕ) (s : ZMod q) (bits : ChildTape N Q r GR GA) :
    H×Outcome N MainInternalRequestLoop.Word :=
  if h : q.Prime ∧ q≤2^firstBits N then
    MainInternalRecursiveExecution.run R fieldBad N.size.size (firstBits N)
      (MainInternalRecursiveEntry.key N q h.1 h.2 s) bits state
  else (state,.failed)

def descendants {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (v : Point) (fs : SmallPart.Factors)
    (begin : H) (bits : Tape (ChildTape N Q r GR GA) (childY N)) :
    H×Outcome N (List MainInternalRequestLoop.Word) :=
  MainInternalChildLoop.run (fun state q=>dispatch R fieldBad state q (pointSlope q v)) (childY N)
    (ordered (2^baseBits N) fieldBad fs) bits begin

theorem descendantBudget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n p Q r : ℕ) (A : OriginalMainLocalCount.BaseFamily N n)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)),
    n+2=mainDegree N → 0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    (∀q : ℕ,q.Prime → q≤FifthOwnSeparated.roughCutoff N → ¬q∣N) →
    printedWindow N p → Q∈fieldPrimes (M N) → r∈offsets (M N) → xs.length=n+2 →
    f Q r=OriginalMainLocalCount.fieldForm A Q r →
    FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ) →
    ∀ {H GR GA : Type u} [Fintype GR] [Fintype GA] [Nonempty GR] [Nonempty GA]
      (R : Recognizers N n Q r (tapeForm Q r (OriginalMainLocalCount.fieldForm A Q r) xs) H GR GA)
      (fieldBad : ℤ), GateBounds R →
    ∀ v∈cleaned (failedTree A N.size.size (firstBits N)) N n p Q r f xs,
    ∀ (fs : SmallPart.Factors) (begin : H),
    accepts (childY N) (FieldIncidences.norm (sampledForm Q r (f Q r) xs) v) fs →
    let C := Tape (ChildTape N Q r GR GA) (childY N)
    16*((univ : Finset C).filter (fun bits=>(descendants R fieldBad v fs begin bits).2.failedFlag=true)).card
      ≤Fintype.card C := by
  filter_upwards [childAt rh,MainInternalRecursiveEntry.atRoot rh grh,MainActualDescentDepth.starts]
    with N mark child starts
  intro n p Q r A f xs deg pos comp rough roughCut win hQ hr len forms anchor H GR GA
    fGR fGA nonGR nonGA R fieldBad gate v hv fs begin verified C
  let demand := ordered (2^baseBits N) fieldBad fs
  let down := fun state q=>dispatch R fieldBad state q (pointSlope q v)
  have plen : demand.length≤childY N := orderedLength verified
  have nextPrice (q : ℕ) (entry : q∈demand) (state : H) :
      budgetScale N*((univ : Finset (ChildTape N Q r GR GA)).filter
        (fun bits=>(down state q bits).2.failedFlag=true)).card≤Fintype.card (ChildTape N Q r GR GA) := by
    obtain ⟨above,_,m,mem⟩ := orderedEntry entry
    obtain ⟨prime,cap,mp⟩ := verified.2.1 (q,m) mem
    have divs := verified.2.2 ▸ MainTopChildWitness.entryDivides mem mp
    obtain ⟨root,good⟩ := mark n p Q r A f xs win hQ hr len roughCut forms anchor v hv q prime above cap divs
    have pay := child n (firstBits N) q A deg pos comp rough (le_max_left _ _) le_rfl
      prime above cap Q hQ r hr xs len (pointSlope q v) root good R fieldBad state gate
    have admitted : q.Prime ∧ q≤2^firstBits N := ⟨prime,cap⟩
    simpa only [down,dispatch,dif_pos admitted] using pay
  let bad := (univ : Finset C).filter (fun bits=>(descendants R fieldBad v fs begin bits).2.failedFlag=true)
  have cost : budgetScale N*bad.card≤(childY N)*Fintype.card C :=
    (loopFailure down (budgetScale N) (childY N) demand begin plen nextPrice).trans
      (Nat.mul_le_mul_right _ plen)
  have t : 16*childY N≤budgetScale N := by
    have u : childY N≤2^N.size := Nat.pow_le_pow_right (by decide) starts
    exact (Nat.mul_le_mul_left 16 u).trans (Nat.le_mul_of_pos_right _ (by omega))
  have res := (Nat.mul_le_mul_right bad.card t).trans cost
  change 16*bad.card≤Fintype.card C
  apply Nat.le_of_mul_le_mul_left (c:=childY N) _ (Nat.pow_pos (by decide))
  calc
    childY N*(16*bad.card) = (16*childY N)*bad.card := by ac_rfl
    _ ≤ _ := res

end FifthRecursiveSourceChildren
#print axioms FifthRecursiveSourceChildren.childAt
#print axioms FifthRecursiveSourceChildren.descendantBudget
