module

public import MainExecutedRationalGate
public import CantorPointCountFibres
public import MainRoutedRaw
public import MainRoutedRational

@[expose] public section

/-! Astra 6.2. Executed rational recognition in each of the five source
windows and at every reached child on the same main field. -/
noncomputable section
namespace MainExecutedGateJoin
open Filter Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open MainInternalRecursiveExecution (Key Recognizers GateBounds FamilyTape)
open MainExecutedRationalGate (Tape report)
open FifthPrintedGateWiring (TreeResult rationalArgument incompleteTrees globalFactor accepts)
open MainActualDescentDepth (step)
open FieldIncidences (Point)
open MainRoutedSchedule
open OriginalMainLocalCount OriginalMainRootedResidual FifthIncomingPublic MainActualRecursiveTree
open MainParentChildIncidences (tapeForm)
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres
open scoped Classical Topology
set_option maxHeartbeats 4300000
set_option maxRecDepth 14000

theorem sources (rh : RiemannHypothesis) (lpp : LPPPointCountFibres) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5)(p Q r : ℕ),r∈offsets (M N) →
    ∀v∈MainRoutedRaw.domain N j p Q r,SmoothIntervals.smooth (y N) (rationalArgument p Q r v) →
    16*(incompleteTrees N (y N) (report N (y N) (rationalArgument p Q r v))).card≤
      Fintype.card (Tape N (y N)) := by
  filter_upwards [MainExecutedRationalGate.cutoffTop.eventually
    (MainExecutedRationalGate.allReports rh (publishedFibres lpp)),
    MainRoutedRational.actualGuards,eventually_gt_atTop (0:ℕ)] with N price geo n
  intro j p Q r hr v hv sm
  have centreIn : Bands N j (centre N j) := Finset.mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have wm := (geo j (centre N j) centreIn).widthPrime
  have width : sourceWidth N j≤M N := by change sourceWidth N j≤3*M N/4 at wm; omega
  have rat : r≤M N := by have := (Finset.mem_Ioc.mp hr).2; omega
  have bv := (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).2
  have vb := (Finset.mem_Ioc.mp bv).2
  change v.2≤3*sourceWidth N j/4 at vb
  have vM := vb.trans ((by omega : 3*sourceWidth N j/4≤sourceWidth N j).trans width)
  have mn := MainExecutedRationalGate.heightLe n
  have up := Nat.mul_le_mul (rat.trans mn) (vM.trans mn)
  have cube : N*N≤N^3 := by rw [pow_succ,pow_two]; exact Nat.le_mul_of_pos_right _ n
  exact price N _ n (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm))
    ((Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (up.trans cube)))

abbrev RatCoins (N : ℕ) := Tape N (y N)

structure Algebraic (N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (H GA : Type) where
  recognize : ℕ→(p : ℕ)→H→(v : Point)→RatCoins N→GA→TreeResult (FieldIncidences.norm F v/p)
  enter : ℕ→ℕ→H→Point→RatCoins N→GA→H
  resume : ℕ→ℕ→H→ℕ→RatCoins N→GA→H

def attach {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GA : Type}
    (A : Algebraic N n Q r F H GA) : Recognizers N n Q r F H (RatCoins N) GA where
  rational := fun _ _ _ v=>report N (y N) (r*v.2-Q*v.1)
  algebraic := A.recognize
  enter := A.enter
  resume := A.resume

def AlgPrice {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GA : Type} [Fintype GA]
    (A : Algebraic N n Q r F H GA) := ∀e (k : Key N),baseBits N≤e → e≤firstBits N →
    k.1.val.Prime → 2^step N e<k.1.val → k.1.val≤2^e →
    ∀z v g,v∈MainInternalRecursiveExecution.domain N Q r e k →
    SmoothIntervals.smooth (2^step N e) (FieldIncidences.norm F v/k.1.val) →
    (∀q : ℕ,q.Prime → 2^baseBits N<q → q∣FieldIncidences.norm F v/k.1.val → ¬NumericalPrimeBands.bad q) →
    globalFactor N ((report N (y N) (r*v.2-Q*v.1) g).report (y N))=none →
    accepts (y N) (r*v.2-Q*v.1) ((report N (y N) (r*v.2-Q*v.1) g).report (y N)).factors →
    16*(incompleteTrees N (2^step N e) (A.recognize e k.1.val z v g)).card≤Fintype.card GA

theorem gates (rh : RiemannHypothesis) (lpp : LPPPointCountFibres) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GA : Type} [Fintype GA]
    (A : Algebraic N n Q r F H GA),r∈offsets (M N) → AlgPrice A → GateBounds (attach A) := by
  filter_upwards [MainExecutedRationalGate.reached rh (publishedFibres lpp)] with N bound
  intro n Q r F H GA fg A hr alg
  exact ⟨fun e k lo hi _ _ _ _ v hv _=>bound Q r e hr lo hi k v hv,alg⟩

theorem atRoot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres) :
    ∀ᶠ N : ℕ in atTop,∀(n e q : ℕ) (A : BaseFamily N n), n+2=mainDegree N →
      0<N → ¬N.Prime → (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
      baseBits N≤e → (endp : e≤firstBits N) → (prime : q.Prime) → 2^baseBits N<q → (cap : q≤2^e) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(xs : List (Option ℤ)),xs.length=n+2 →
      ∀t : ZMod q,marked Q r (fieldForm A Q r) t xs → ¬failedTree A N.size.size e q Q r t xs →
      let F:=tapeForm Q r (fieldForm A Q r) xs
      ∀ {H GA : Type} [Fintype GA] [Nonempty GA] (alg : Algebraic N n Q r F H GA)
        (fieldBad : ℤ) (initial : H), AlgPrice alg →
      let cap' := cap.trans (Nat.pow_le_pow_right (by decide : 0<2) endp)
      let k := MainInternalRecursiveEntry.key N q prime cap' t
      let U := FamilyTape N Q r (RatCoins N) GA N.size.size e
      budgetScale N*((univ : Finset U).filter
        (fun bits=>(MainInternalRecursiveExecution.run (attach alg) fieldBad N.size.size e k bits initial).2.failedFlag=true)).card≤
        Fintype.card U := by
  filter_upwards [MainInternalRecursiveEntry.atRoot rh grh,gates rh lpp] with N entry sufficient
  intro n e q A deg npos composite rough lo hi prime bl cap Q hQ r hr xs len t mark good F
    H GA fg ng alg fieldBad initial cost
  exact entry n e q A deg npos composite rough lo hi prime bl cap Q hQ r hr xs len t mark good
    (attach alg) fieldBad initial (sufficient alg hr cost)

end MainExecutedGateJoin
#print axioms MainExecutedGateJoin.atRoot
