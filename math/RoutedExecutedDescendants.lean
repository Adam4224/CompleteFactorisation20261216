module

public import RoutedExecutedChildren

@[expose] public section

/-! Astra 6.2. Recursive numerical and search calls from every window
start at its own printed child cutoff, with one shared field polynomial. -/
noncomputable section
namespace RoutedExecutedDescendants
open Filter Finset FifthIncoming FifthIncomingNormalization FifthWindowCase FifthIncomingPublic
open FieldIncidences (Point)
open OriginalMainLocalCount (fieldForm)
open RoutedExecutedChildren (start)
open MainRoutedSchedule MainInternalChildLoop MainInternalRecursiveExecution MainInternalDepthFirst
open FifthPrintedGateWiring (accepts)
open FifthSourceIncidence (pointSlope)
open MainParentChildIncidences (tapeForm)
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
universe u

abbrev ChildTape (N Q r : ℕ) (j : Fin 5) (GR GA : Type u) :=
    FamilyTape N Q r GR GA N.size.size (start N j)
abbrev AllTape (N Q r : ℕ) (j : Fin 5) (GR GA : Type u) :=
    Tape (ChildTape N Q r j GR GA) (childCeiling N j)

def dispatch {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (j : Fin 5) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (state : H) (q : ℕ) (s : ZMod q) (bits : ChildTape N Q r j GR GA) :
    H×Outcome N MainInternalRequestLoop.Word :=
  if h : q.Prime ∧ q≤2^firstBits N then
    MainInternalRecursiveExecution.run R fieldBad N.size.size (start N j)
      (MainInternalRecursiveEntry.key N q h.1 h.2 s) bits state
  else (state,.failed)

def run {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (j : Fin 5) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (v : Point) (fs : SmallPart.Factors)
    (state : H) (bits : AllTape N Q r j GR GA) : H×Outcome N (List MainInternalRequestLoop.Word) :=
  MainInternalChildLoop.run (fun z q=>dispatch j R fieldBad z q (pointSlope q v)) (childCeiling N j)
    (ordered (2^baseBits N) fieldBad fs) bits state

theorem budget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n p Q r : ℕ) (A : OriginalMainLocalCount.BaseFamily N n)
      (j : Fin 5) (xs : List (Option ℤ)),n+2=mainDegree N → 0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    Tagged N j p → Q∈fieldPrimes (M N) → r∈offsets (M N) → xs.length=n+2 →
    FieldIncidences.evaluation (fieldForm A Q r) (r,Q)=(N:ℤ) →
    ∀ {H GR GA : Type u} [Fintype GR] [Fintype GA] [Nonempty GR] [Nonempty GA]
      (R : Recognizers N n Q r (tapeForm Q r (fieldForm A Q r) xs) H GR GA) (bad : ℤ), GateBounds R →
    ∀v∈RoutedExecutedChildren.points A j p Q r xs,∀(fs : SmallPart.Factors) (state : H),
    accepts (childCeiling N j) (FieldIncidences.norm (sampledForm Q r (fieldForm A Q r) xs) v) fs →
    let C:=AllTape N Q r j GR GA
    16*((univ : Finset C).filter (fun bits=>(run j R bad v fs state bits).2.failedFlag=true)).card≤Fintype.card C := by
  filter_upwards [RoutedExecutedChildren.levels,RoutedExecutedChildren.usable,
    MainInternalRecursiveEntry.atRoot rh grh,MainActualDescentDepth.starts] with N levels marked child starts
  intro n p Q r A j xs deg pos comp rough tag hQ hr len anchor H GR GA fg fa ng na R bad gate v hv fs state checked C
  let demand:=ordered (2^baseBits N) bad fs
  let down:=fun z q=>dispatch j R bad z q (pointSlope q v)
  have plen : demand.length≤childCeiling N j := orderedLength checked
  obtain ⟨lo,hi,_⟩:=levels j
  have each (q : ℕ) (entry : q∈demand) (z : H) :
      budgetScale N*((univ : Finset (ChildTape N Q r j GR GA)).filter
        (fun bits=>(down z q bits).2.failedFlag=true)).card≤Fintype.card (ChildTape N Q r j GR GA) := by
    obtain ⟨above,_,m,mem⟩:=orderedEntry entry
    obtain ⟨prime,cap,mp⟩:=checked.2.1 (q,m) mem
    have divides:=checked.2.2 ▸ MainTopChildWitness.entryDivides mem mp
    obtain ⟨mark,pass⟩ := marked A j p Q r xs tag hQ hr len rough anchor v hv q prime above cap divides
    have price:=child n (start N j) q A deg pos comp rough lo hi prime above cap Q hQ r hr xs len (pointSlope q v)
      mark pass R bad z gate
    have ok : q.Prime ∧ q≤2^firstBits N := ⟨prime,cap.trans (Nat.pow_le_pow_right (by decide) hi)⟩
    simpa only [down,dispatch,dif_pos ok] using price
  let failed:=(univ : Finset C).filter (fun bits=>(run j R bad v fs state bits).2.failedFlag=true)
  have sum : budgetScale N*failed.card≤(childCeiling N j)*Fintype.card C :=
    (loopFailure down (budgetScale N) (childCeiling N j) demand state plen each).trans
    (Nat.mul_le_mul_right _ plen)
  have dy : childCeiling N j≤2^N.size := Nat.pow_le_pow_right (by decide) (hi.trans starts)
  have debit : 16*childCeiling N j≤budgetScale N :=
    (Nat.mul_le_mul_left 16 dy).trans (Nat.le_mul_of_pos_right _ (by omega))
  change 16*failed.card≤Fintype.card C
  apply Nat.le_of_mul_le_mul_left (c:=childCeiling N j) _ (Nat.pow_pos (by decide))
  calc
    (childCeiling N j)*(16*failed.card)=(16*childCeiling N j)*failed.card := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right _ debit).trans sum

end RoutedExecutedDescendants
#print axioms RoutedExecutedDescendants.budget
