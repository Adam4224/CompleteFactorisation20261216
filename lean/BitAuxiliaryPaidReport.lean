module

public import BitAuxiliaryPaidDrive
public import BitCantorPaidTreeBound
public import BitPrivateChildrenInput
public import BitPrivateTreeWork

@[expose] public section

/-! Astra 6.2. A reached report is taken from the paid genus tree on
the same suffix. Positional children are consumed left-to-right. -/
namespace BitAuxiliaryPaidReport

open BitAuxiliaryPaidDrive (Pay cursor ret bind map map_value bind_value)
open FifthPrintedGateWiring (Report TreeResult)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitCantorPaidTreeBound (potential)

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def reportAllowance (N y : ℕ) : ℕ :=
  BitCantorPaidTreeBound.allowance (N^3) y N.size (N^3)

def factors (y : ℕ) : {a : ℕ}→SmallPart.Tree a→SmallPart.Factors
  | _,.one=>[]
  | _,.prime p _=>if p≤y then [(p,1)] else []
  | _,.exhausted _ _=>[]
  | _,.split _ _ l r=>factors y l++factors y r
  | _,.power t k=>SmallPart.raise (k+1) (factors y t)

theorem factors_value {a : ℕ} (y : ℕ) (t : SmallPart.Tree a) :
    factors y t=(SmallPart.extract y t).1 := by
  induction t with
  | one => rfl
  | prime p hp =>
    by_cases h : p≤y
    · simp only [factors,SmallPart.extract,if_pos h]
    · simp only [factors,SmallPart.extract,if_neg h]
  | exhausted a h => rfl
  | split _ _ l r il ir => simp only [factors,SmallPart.extract,il,ir]
  | power t k ih => simp only [factors,SmallPart.extract,ih]

theorem factors_length {a : ℕ} (y : ℕ) (t : SmallPart.Tree a) :
    (factors y t).length≤BitPrivateTreeWork.nodes t := by
  induction t with
  | one => exact Nat.zero_le _
  | prime p hp =>
    by_cases h : p≤y
    · simp only [factors,BitPrivateTreeWork.nodes,if_pos h,List.length_cons,List.length_nil,zero_add,Nat.le_refl]
    · simp only [factors,BitPrivateTreeWork.nodes,if_neg h,List.length_nil,Nat.zero_le]
  | exhausted a h => exact Nat.zero_le _
  | split _ _ l r il ir =>
    simp only [factors,BitPrivateTreeWork.nodes,List.length_append]
    exact (Nat.add_le_add il ir).trans (Nat.le_add_right _ _)
  | power t k ih =>
    simp only [factors,SmallPart.raise,List.length_map,BitPrivateTreeWork.nodes]
    exact ih.trans (Nat.le_add_right _ _)

def report (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N y a : ℕ) : Pay Report := fun w=>
  if h : 0<a ∧ a≤N^3 then
    let ran := BitCantorPaidTree.walk rh grh y N.size (N^3) a h.1 w
    (fee+ran.paid,ran.out.map fun (t,tail)=>((⟨factors y t,none⟩ : Report),tail))
  else (fee,some ((⟨none,none⟩ : TreeResult a).report y,w))

theorem report_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N y a : ℕ) :
    cursor (report rh grh fee N y a)=BitAuxiliaryTrialCursor.rational rh grh N y a := by
  funext w
  by_cases h : 0<a ∧ a≤N^3
  · simp only [cursor,report,BitAuxiliaryTrialCursor.rational,dif_pos h,BitCantorPaidTree.walk_eq,
      SmallFactorStreamedTrials.transform,SmallFactorStreamedTrials.thenRead]
    cases SmallFactorStreamedWalk.execute rh grh y N.size (N^3) a h.1 w with
    | none => rfl
    | some z => cases z; simp only [Option.map, factors_value,TreeResult.report,Option.getD_some,SmallFactorStreamedTrials.ret]
  · simp only [cursor,report,BitAuxiliaryTrialCursor.rational,dif_neg h]
    rfl

theorem report_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee N y a : ℕ) (w : List Bool) :
    (report rh grh fee N y a w).1≤fee+reportAllowance N y := by
  by_cases h : 0<a ∧ a≤N^3
  · simp only [report,dif_pos h]
    have pos := BitCantorPaidTreeBound.walk_bound rh grh y N.size (N^3) a (N^3) h.1 h.2 w
    have mono : potential a≤potential (N^3) := by
      unfold potential
      exact max_le_max le_rfl (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.log_mono_right h.2)) _)
    exact Nat.add_le_add_left (pos.trans (Nat.mul_le_mul_right _ mono)) fee
  · simp only [report,dif_neg h,Nat.le_add_right]

def children {N : ℕ} (call : ℕ→Pay (Outcome N Word)) :
    ℕ→List ℕ→Pay (Outcome N (List Word))
  | _,[] => ret (.row [])
  | 0,_::_ => ret .failed
  | fuel+1,q::qs => bind (call q) fun out=>match out with
    | .failed => ret .failed
    | .factor d h => ret (.factor d h)
    | .row w => map (children call fuel qs) (ReachedFloorTrialDraft.prependWord w)

theorem children_value {N : ℕ} (call : ℕ→Pay (Outcome N Word)) (fuel : ℕ) (qs : List ℕ) :
    cursor (children call fuel qs)=BitAuxiliaryTrialCursor.children (fun q=>cursor (call q)) fuel qs := by
  induction fuel generalizing qs with
  | zero => cases qs <;> rfl
  | succ f ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      simp only [children,BitAuxiliaryTrialCursor.children,bind_value]
      apply congrArg (SmallFactorStreamedTrials.thenRead (cursor (call q)))
      funext out
      cases out with
      | failed => rfl
      | factor d h => rfl
      | row word => rw [map_value,ih]

theorem children_bound {N : ℕ} (call : ℕ→Pay (Outcome N Word)) (K fuel : ℕ) (qs : List ℕ)
    (cap : ∀q w,(call q w).1≤K) (w : List Bool) : (children call fuel qs w).1≤fuel*K := by
  induction fuel generalizing qs w with
  | zero => cases qs <;> exact Nat.zero_le _
  | succ f ih =>
    cases qs with
    | nil => exact Nat.zero_le _
    | cons q qs =>
      have first := cap q w
      simp only [children,BitAuxiliaryPaidDrive.bind,Nat.succ_mul]
      cases (call q w).2 with
      | none => exact first.trans (Nat.le_add_left _ _)
      | some got =>
        obtain ⟨out,tail⟩ := got
        cases out with
        | failed =>
          change (call q w).1+0≤_
          exact (Nat.add_zero _).trans_le (first.trans (Nat.le_add_left _ _))
        | factor d h =>
          change (call q w).1+0≤_
          exact (Nat.add_zero _).trans_le (first.trans (Nat.le_add_left _ _))
        | row word =>
          have next := ih qs tail
          change (call q w).1+(children call f qs tail).1≤_
          rw [Nat.add_comm]
          exact Nat.add_le_add next first

def descend {N : ℕ} (base room : ℕ) (bad : ℤ)
    (call : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) (v : ℕ×ℕ) (r : Report) :
    Pay (Outcome N (List Word)) :=
  children (fun q=>call q (FifthSourceIncidence.pointSlope q v)) room
    (BitPrivateChildrenInput.childList base bad r.factors)

theorem descend_value {N : ℕ} (base room : ℕ) (bad : ℤ)
    (call : ∀q : ℕ,ZMod q→Pay (Outcome N Word)) (v : ℕ×ℕ) (r : Report) :
    cursor (descend base room bad call v r)=
      BitAuxiliaryTrialCursor.children (fun q=>cursor (call q (FifthSourceIncidence.pointSlope q v)))
        room (MainInternalChildLoop.ordered base bad r.factors) := by
  rw [descend,BitPrivateChildrenInput.child_list,children_value]

end BitAuxiliaryPaidReport

set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidReport.report_value
set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidReport.report_bound
set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidReport.factors_length
set_option linter.hashCommand false in
#print axioms BitAuxiliaryPaidReport.children_bound
