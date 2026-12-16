module

public import AuxiliaryLiteralGateLaw

@[expose] public section

/-! Astra 6.2. The actual two auxiliary recognizers and ordered child
loop meet the literal stopped-transaction gate contract. -/
noncomputable section
namespace AuxiliaryExecutedFrameGate
open Filter Finset Real FifthIncoming FifthPrintedStoppedSource
open AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryExecutedFrame
open AuxiliaryExecutedArguments AuxiliaryExecutedGatePrice
open GuardedCantorRecognition (PublishedFibres)
open FifthPrintedGateWiring (accepts misses)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open scoped Classical Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def Numeric (N y : ℕ) : Prop := ∀ a,0<a → a≤N^3 → SmoothIntervals.smooth y a →
  32*(misses N y a (report N y a)).card≤Fintype.card (Coins N y)

private theorem alphabetTop {δ E : ℝ} (d0 : 0<δ) (e0 : 0<E) :
    Tendsto (alphabet δ E) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have good := (alphabetScale δ E d0 e0).eventually (lt_mem_nhds (half_lt_self e0))
  filter_upwards [good,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log ((k:ℝ)+1)/(E/2))] with N lim Hp H
  have m : log ((k:ℝ)+1)≤(E/2)*IntegerInputScales.H N := by
    have h := (div_le_iff₀ (half_pos e0)).mp H
    simpa only [mul_comm] using h
  have b := (lt_div_iff₀ Hp).mp lim
  have ap : 0<(alphabet δ E N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hh : (k:ℝ)+1≤alphabet δ E N :=
    (log_le_log_iff (by positivity) ap).mp (m.trans b.le)
  exact Nat.cast_le.mp ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans hh)

theorem numeric (rh : RiemannHypothesis) (lpp : PublishedFibres) :
    ∀ᶠ N : ℕ in atTop,0<N ∧ 8≤baseCap N ∧ Numeric N (baseCap N) ∧
      ∀R∈table,Numeric N (childCap R N) := by
  have A := alphabetTop constants.2.2.1 constants.2.1
  have numericBase := A.eventually (misses32 rh lpp)
  have each (R : Row) (h : R∈table) : ∀ᶠ N : ℕ in atTop,0<N → Numeric N (childCap R N) := by
    have Y := alphabetTop (posDegree R).1 (realRow h).2.1
    filter_upwards [Y.eventually (misses32 rh lpp)] with N h n a ap cap sm
    exact h N a n ap cap sm
  filter_upwards [eventually_gt_atTop (0:ℕ), A.eventually_ge_atTop 8, numericBase,
    AuxiliaryObservedTape.allRows each] with N pos b base rows
  exact ⟨pos,b,fun a ap cap sm=>base N a pos ap cap sm,fun R hr=>rows R hr pos⟩

def NextPrice (N : ℕ) (R : Row) {n : ℕ} (m : Mode) (F : FieldIncidences.Form n)
    (fieldBad : ℤ) (K : Finset Point) {C : Type} [Fintype C]
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word) : Prop :=
  ∀v∈K,∀fs : SmallPart.Factors,accepts (childCap R N) (algebraic m.parent F v) fs →
    ∀q∈ordered (baseCap N) fieldBad fs,
      budgetScale N*((univ : Finset C).filter
        (fun bits=>(descend q (FifthSourceIncidence.pointSlope q v) bits).failedFlag=true)).card≤Fintype.card C

theorem actual (N : ℕ) (R : Row) {n : ℕ} (m : Mode) (F : FieldIncidences.Form n)
    (fieldBad : ℤ) (Q r : ℕ) (K : Finset Point) {C : Type} [Fintype C]
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word)
    (pos : 0<N) (baseEight : 8≤baseCap N) (valid : m.valid (baseCap N))
    (hQ : Q∈fieldPrimes (height d N)) (hr : r∈offsets (height d N))
    (rBudget : Numeric N (baseCap N)) (aBudget : Numeric N (childCap R N))
    (argCap : ∀v∈K,rational m.tag Q r v≤N^3 ∧ algebraic m.parent F v≤N^3)
    (nextPrice : NextPrice N R m F fieldBad K descend) :
    let V:=width R N
    let M:=height d N
    let D:=m.domain M V Q r
    let P:=m.rationalSet (baseCap N) M V Q r
    let Z:=m.ordinarySet F (childCap R N) (baseCap N) M V Q r
    K⊆P → K⊆Z →
    Gates D P Z K (observe N D ∅ (RoutedSourceTransaction.call (code N R m Q r D F fieldBad descend))) := by
  intro V M D P Z rSub aSub
  let S := code N R m Q r D F fieldBad descend
  have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
  apply AuxiliaryLiteralGateLaw.actual S
  · exact fun v hv raw fs h=>rationalSupport m valid rp hv raw h
  · exact fun v hv fs h=>algebraicSupport m F valid hv h
  · exact fun v hv=>rawOfRational m valid hQ hr (rSub hv)
  · intro v g
    exact noGlobal _ _ _ _
  · intro v _g j
    exact noGlobal N (childCap R N) (algebraic m.parent F v) j
  · intro v hv
    have sm := rationalSmooth m (rSub hv)
    exact (Nat.mul_le_mul_right _ (by decide : 16≤32)).trans
      (rBudget _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (argCap v hv).1 sm)
  · intro v hv _g
    have sm := algebraicSmooth m F (aSub hv)
    exact aBudget _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (argCap v hv).2 sm
  · intro v hv g j paid
    let fs := (S.algebraic () v g j).factors
    let qs := ordered (baseCap N) fieldBad fs
    have lengthBound : qs.length≤N.size+1 := orderedSmall baseEight paid (argCap v hv).2
    have every (q : ℕ) (hq : q∈qs) (state : Unit) :
        budgetScale N*((univ : Finset C).filter
          (fun bits=>(dispatchChild descend v state q bits).2.failedFlag=true)).card≤Fintype.card C :=
      nextPrice v hv fs paid q hq
    exact childLoop32 (dispatchChild descend v) qs lengthBound pos every

end AuxiliaryExecutedFrameGate
#print axioms AuxiliaryExecutedFrameGate.numeric
#print axioms AuxiliaryExecutedFrameGate.actual
