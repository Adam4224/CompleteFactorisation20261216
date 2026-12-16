module

public import LateAuxiliaryRawQuota
public import LateAuxiliaryExecutedSchedule

@[expose] public section

/-! Astra 6.2. The actual late auxiliary source and internal frame share
one numeric transaction implementation and spend a fresh block per child. -/
noncomputable section
namespace LateAuxiliaryExecutedFrame
open Filter Finset FifthIncoming FifthPrintedStoppedSource
open LateAuxiliarySchedule LateAuxiliaryRawQuota
open AuxiliaryExecutedFrame (Mode dispatchChild restore restoreFlag rationalSupport algebraicSupport rationalSmooth algebraicSmooth rawOfRational)
open AuxiliaryExecutedArguments
open AuxiliaryExecutedGatePrice (Coins report noGlobal orderedSmall childLoop32)
open AuxiliaryExecutedFrameGate (Numeric)
open FifthPrintedGateWiring (accepts)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 20500

def code (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) (D : Finset FieldIncidences.Point)
    {n : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) {C : Type}
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word) :
    RoutedSourceTransaction.Code N m.prime (baseCut j N) (childAt j R N) D
      (rational m.tag Q r) (algebraic m.parent F) Unit (Coins N (baseCut j N))
      (Coins N (childAt j R N)) (Tape C (N.size+1)) where
  rational _ v g := report N (baseCut j N) (rational m.tag Q r v) g
  algebraic _ v _ g := report N (childAt j R N) (algebraic m.parent F v) g
  resume _ _ := ()
  cont _ v _ _ alg bits := MainInternalChildLoop.run (dispatchChild descend v) (N.size+1)
    (ordered (baseCut j N) fieldBad alg.factors) bits ()

abbrev FrameTape (j N : ℕ) (R : Row) (D : Finset FieldIncidences.Point) (C : Type) :=
  RoutedSourceTransaction.SearchTape N D (Coins N (baseCut j N)) (Coins N (childAt j R N))
    (Tape C (N.size+1)) (inverse j N)

def run (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) (D : Finset FieldIncidences.Point)
    {n : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) {C : Type}
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word) (bits : FrameTape j N R D C) : Outcome N Word :=
  restore m (RoutedSourceTransaction.run (code j N R m Q r D F fieldBad descend)
    (inverse j N) (inverse j N) bits ()).2

theorem numeric (rh : RiemannHypothesis) (lpp : GuardedCantorRecognition.PublishedFibres)
    {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,0<N ∧ 8≤baseCut j N ∧ Numeric N (baseCut j N) ∧
      ∀R∈table j,Numeric N (childAt j R N) := by
  have ap := (LateAuxiliaryDensity.scalePos late (first j)).1
  have md : 0<mainD := by norm_num [mainD]
  have A := AuxiliaryRationalReference.alphTop mainD (base j) md ap
  have go (R : Row) (row : R∈table j) : ∀ᶠ N : ℕ in atTop,0<N → Numeric N (childAt j R N) := by
    have md' := (LateAuxiliaryDensity.scalePos late R).2.2
    have each := (AuxiliaryRationalReference.alphTop (LateAuxiliaryDensity.childD j R) R.child md'
      (ap.trans_le (LateAuxiliaryRows.all late R row).childLower)).eventually (AuxiliaryExecutedGatePrice.misses32 rh lpp)
    filter_upwards [each] with N hit np a pp cap sm
    rw [LateAuxiliaryDensity.childEq j R N] at sm ⊢
    exact hit N a np pp cap sm
  let l:=(table j).toFinset
  have each : ∀R : l,∀ᶠ N : ℕ in atTop,0<N → Numeric N (childAt j R.val N) :=
    fun R=>go R.val (List.mem_toFinset.mp R.property)
  filter_upwards [eventually_gt_atTop (0:ℕ),A.eventually_ge_atTop 8,
    A.eventually (AuxiliaryExecutedGatePrice.misses32 rh lpp),eventually_all.mpr each] with N np cut pay all
  exact ⟨np,cut,fun a pp cap sm=>pay N a np pp cap sm,fun R hr=>all ⟨R,List.mem_toFinset.mpr hr⟩ np⟩

def NextPrice (j N : ℕ) (R : Row) {n : ℕ} (m : Mode) (F : FieldIncidences.Form n)
    (fieldBad : ℤ) (K : Finset FieldIncidences.Point) {C : Type} [Fintype C]
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word) : Prop :=
  ∀v∈K,∀fs : SmallPart.Factors,accepts (childAt j R N) (algebraic m.parent F v) fs →
    ∀q∈ordered (baseCut j N) fieldBad fs,
      budgetScale N*((univ : Finset C).filter
        (fun bits=>(descend q (FifthSourceIncidence.pointSlope q v) bits).failedFlag=true)).card≤Fintype.card C

theorem gates (j N : ℕ) (R : Row) {n : ℕ} (m : Mode) (F : FieldIncidences.Form n)
    (fieldBad : ℤ) (Q r : ℕ) (K : Finset FieldIncidences.Point) {C : Type} [Fintype C]
    (descend : (q : ℕ)→ZMod q→C→Outcome N Word)
    (pos : 0<N) (baseEight : 8≤baseCut j N) (valid : m.valid (baseCut j N))
    (hQ : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N))
    (rBudget : Numeric N (baseCut j N)) (aBudget : Numeric N (childAt j R N))
    (argCap : ∀v∈K,rational m.tag Q r v≤N^3 ∧ algebraic m.parent F v≤N^3)
    (nextPrice : NextPrice j N R m F fieldBad K descend) :
    let V:=widthAt j R N
    let M:=fieldHeight j N
    let D:=m.domain M V Q r
    let P:=m.rationalSet (baseCut j N) M V Q r
    let Z:=m.ordinarySet F (childAt j R N) (baseCut j N) M V Q r
    K⊆P → K⊆Z →
    Gates D P Z K (observe N D ∅ (RoutedSourceTransaction.call (code j N R m Q r D F fieldBad descend))) := by
  intro V M D P Z rSub aSub
  let S := code j N R m Q r D F fieldBad descend
  have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
  apply AuxiliaryLiteralGateLaw.actual S
  · exact fun v hv raw fs h=>rationalSupport m valid rp hv raw h
  · exact fun v hv fs h=>algebraicSupport m F valid hv h
  · exact fun v hv=>rawOfRational m valid hQ hr (rSub hv)
  · intro v g
    exact noGlobal N (baseCut j N) (rational m.tag Q r v) g
  · intro v _ z
    exact noGlobal N (childAt j R N) (algebraic m.parent F v) z
  · intro v hv
    have sm := rationalSmooth m (rSub hv)
    exact (Nat.mul_le_mul_right _ (by decide : 16≤32)).trans
      (rBudget _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (argCap v hv).1 sm)
  · intro v hv _
    have sm := algebraicSmooth m F (aSub hv)
    exact aBudget _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (argCap v hv).2 sm
  · intro v hv g z paid
    let fs := (S.algebraic () v g z).factors
    let qs := ordered (baseCut j N) fieldBad fs
    have lengthBound : qs.length≤N.size+1 := orderedSmall baseEight paid (argCap v hv).2
    have every (q : ℕ) (hq : q∈qs) (state : Unit) :
        budgetScale N*((univ : Finset C).filter
          (fun bits=>(dispatchChild descend v state q bits).2.failedFlag=true)).card≤Fintype.card C :=
      nextPrice v hv fs paid q hq
    exact childLoop32 (dispatchChild descend v) qs lengthBound pos every

end LateAuxiliaryExecutedFrame
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedFrame.numeric
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedFrame.gates
