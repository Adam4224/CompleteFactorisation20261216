module

public import AuxiliaryExecutedTree

@[expose] public section

/-! Astra 6.2. The actual printed auxiliary list matches at every carry
and ends at the same integer base used by the recognition cutoff. -/
noncomputable section
namespace AuxiliaryExecutedSchedule
open Filter AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryPrintedFieldSupply
open AuxiliaryExecutedFrame
open scoped Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def LastLink (R : Row) : List Row→Prop
  | [] => R.child=OneNorm.Auxiliary.base
  | s::_ => follows R s

instance linkDecidable (R : Row) (rows : List Row) : Decidable (LastLink R rows) := by
  cases rows with
  | nil =>
    change Decidable (R.child=OneNorm.Auxiliary.base)
    infer_instance
  | cons S tail =>
    change Decidable (follows R S)
    infer_instance

def Chain : List Row→Prop
  | [] => True
  | R::rows => R∈table ∧ R.source=false ∧ LastLink R rows ∧ Chain rows

instance chainDecidable (rows : List Row) : Decidable (Chain rows) := by
  induction rows with
  | nil => exact isTrue True.intro
  | cons R rows ih =>
    change Decidable (_ ∧ _ ∧ _ ∧ Chain rows)
    exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance ih))

theorem actualChain : Chain rest := by decide

theorem sourceLink : LastLink first rest := by decide

def headCap (N : ℕ) : List Row→ℕ
  | [] => baseCap N
  | R::_ => parentCap R N

theorem linkCap (N : ℕ) {R : Row} {rows : List Row} (h : LastLink R rows) :
    childCap R N=headCap N rows := by
  cases rows with
  | nil =>
    change R.child=OneNorm.Auxiliary.base at h
    rw [childCap,childD,h,if_pos rfl]
    rfl
  | cons s rs => exact capMatch h N

private theorem comparison {R : Row} (h : R∈table) (other : R≠first) :
    value R.child<value first.child := by
  have finite : table.all (fun x=>decide (x=first ∨ x.child<first.child))=true := by decide
  have lt := (of_decide_eq_true (List.all_eq_true.mp finite R h)).resolve_left other
  have g : (0:ℝ)<OneNorm.Auxiliary.scale := by norm_num [OneNorm.Auxiliary.scale]
  unfold value units
  push_cast
  exact (div_lt_div_iff_of_pos_right g).mpr (Nat.cast_lt.mpr lt)

theorem childBelowFirst : ∀ᶠ N : ℕ in atTop,∀R∈table,childCap R N≤childCap first N := by
  have each (R : Row) (h : R∈table) : ∀ᶠ N : ℕ in atTop,childCap R N≤childCap first N := by
    by_cases same : R=first
    · subst R
      exact Filter.Eventually.of_forall (fun _=>le_rfl)
    · exact AuxiliaryTwentyReferences.compare (posDegree R).1 (realRow h).2.1
        (posDegree first).1 (realRow profile.1).2.1 (comparison h same)
  exact AuxiliaryObservedTape.allRows each

end AuxiliaryExecutedSchedule
#print axioms AuxiliaryExecutedSchedule.actualChain
#print axioms AuxiliaryExecutedSchedule.linkCap
#print axioms AuxiliaryExecutedSchedule.childBelowFirst
