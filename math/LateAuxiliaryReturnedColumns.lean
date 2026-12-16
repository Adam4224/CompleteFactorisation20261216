module

public import LateAuxiliaryReturnedWord
public import AuxiliaryReturnedIdealParity
public import PhysicalPivotIdentity
import all AuxiliaryReturnedIdealParity
import all PhysicalPivotIdentity

@[expose] public section

/-! Astra 6.2. The physical late auxiliary word has zero good high
ideal columns and the exact unit vector in the high rational block. -/
noncomputable section
namespace LateAuxiliaryReturnedColumns
open LateAuxiliarySchedule LateAuxiliaryExecutedTree
open LateAuxiliaryExecutedSchedule (rest)
open AuxiliaryExecutedFrame (Mode)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word Atom)
open MainWordIdealParity
open FifthSourceIncidence (pointSlope)
open FifthSourcePublicRow (publicColumn columnsOfReturned numericalColumn_eq)
open AuxiliaryReturnedFactors (restored restoredCons)
open AuxiliaryReturnedIdealParity (boundary)
open private boundarySlope rawBoundary headParts wordCons from AuxiliaryReturnedIdealParity
open private above from PhysicalPivotIdentity
open FifthRationalLedger
open FifthSignedSourceWord (correction)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22500
set_option maxHeartbeats 6400000
theorem internal {j N n Q r p : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (prime : p.Prime) (hi : baseCut j N<p) (good : ¬(p:ℤ)∣bad) (s : ZMod p) :
    ∀(rows : List Row) (k : Key j N) (bits : FamilyTape j N Q r rows) (W : Word),
    runInternal j N Q r F bad rows k bits=.row W → word W p s=boundary k.1.val k.2 p s := by
  intro rows
  induction rows with
  | nil =>
    intro k bits W returned
    simp only [runInternal] at returned <;> cases returned
  | cons R rows ih =>
    intro k bits W returned
    by_cases cap : k.1.val≤parentAt j R N
    · by_cases carry : k.1.val≤childAt j R N
      · rw [pass F bad R rows k bits cap carry] at returned
        exact ih k bits.1 W returned
      · rw [active F bad R rows k bits cap (Nat.lt_of_not_ge carry)] at returned
        let m := pointMode k
        let go := descend j N Q r F bad rows
        obtain ⟨v,rat,alg,ws,hv,_,_,_,shape,trace⟩ :=
          LateAuxiliaryReturnedWord.frame R m Q r (searchDomain j N Q r R m) F bad go (bits.2 k) W returned
        have child : List.Forall₂ (fun q w=>word w p s=if q=p ∧ pointSlope p v=s then 1 else 0)
            (ordered (baseCut j N) bad alg) ws := by
          refine List.Forall₂.imp ?_ trace
          intro q w existsRet
          obtain ⟨tape,out⟩ := existsRet
          dsimp only [go,descend] at out
          split at out
          · exact (ih _ tape w out).trans (boundarySlope q p v s prime)
          · cases out
        rw [shape,restoredCons,wordCons]
        have h : atom (restored m ⟨m.prime,v,rat,alg⟩) p s =
            atom (restored (.internal k.1.val k.2) ⟨k.1.val,v,rat,alg⟩) p s := rfl
        rw [h,headParts,add_assoc,cancelChildren _ _ _ _ _ _ hi good ws child,add_zero]
        exact rawBoundary hv prime s
    · simp only [runInternal,if_neg cap] at returned <;> cases returned

theorem sourceParity {j N n Q r p tag : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (prime : p.Prime) (hi : baseCut j N<p) (good : ¬(p:ℤ)∣bad) (s : ZMod p)
    (bits : SourceTape j N Q r tag) (W : Word)
    (returned : LateAuxiliaryExecutedTree.source j N Q r tag F bad bits=.row W) :
    word W p s=0 := by
  by_cases guard : tag.Prime ∧ baseCut j N<tag ∧ tag≤parentAt j (first j) N
  · rw [sourceEq F bad bits guard.1 guard.2.1 guard.2.2] at returned
    let m := Mode.source tag
    let go := descend j N Q r F bad (rest j)
    obtain ⟨v,rat,alg,ws,_,_,_,_,shape,trace⟩ :=
      LateAuxiliaryReturnedWord.frame (first j) m Q r (searchDomain j N Q r (first j) m) F bad go bits W returned
    have child : List.Forall₂ (fun q w=>word w p s=if q=p ∧ pointSlope p v=s then 1 else 0)
        (ordered (baseCut j N) bad alg) ws := by
      refine List.Forall₂.imp ?_ trace
      intro q w existsRet
      obtain ⟨tape,out⟩ := existsRet
      dsimp only [go,descend] at out
      split at out
      · exact (internal F bad prime hi good s (rest j) _ tape w out).trans (boundarySlope q p v s prime)
      · cases out
    rw [shape,restoredCons,wordCons]
    have h : atom (restored m ⟨m.prime,v,rat,alg⟩) p s =
        if pointSlope p v=s then (MainInternalRecognizedSearch.ledgerExponent p alg:ZMod 2) else 0 := by
      dsimp only [m,Mode.prime,restored,atom]
    rw [h]
    exact cancelChildren _ _ _ _ _ _ hi good ws child
  · simp only [LateAuxiliaryExecutedTree.source,if_neg guard] at returned <;> cases returned

theorem sourceColumns {j N n Q r tag : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (bits : SourceTape j N Q r tag) (W : Word)
    (ret : LateAuxiliaryExecutedTree.source j N Q r tag F bad bits=.row W) (lead : F (Fin.last n)∣bad) :
    ∀p : ℕ,p.Prime → baseCut j N<p → ¬(p:ℤ)∣bad →
      (∀s : ZMod p,publicColumn F W p s=0) ∧
      (W.map (fun a=>((FieldIncidences.norm F a.point).factorization p:ZMod 2))).sum=0 := by
  have exacts := (LateAuxiliaryReturnedWord.sourceValid F bad bits W ret).1
  have known : ∀a∈W,MainReturnedNormFactors.ValidNorm F a := fun a ha=>(exacts a ha).1
  intro p prime high good
  exact columnsOfReturned F W bad prime good lead known
    (fun s=>(numericalColumn_eq F W p s known).trans (sourceParity F bad prime high good s bits W ret))

theorem highRational {j N n p Q r : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) (field : ℕ)
    (bits : SourceTape j N Q r p) (W : Word)
    (ret : source j N Q r p F bad bits=.row W) (q : ℕ) (hi : baseCut j N<q) :
    ((PrintedPublicMatrixLayout.exponentVector ((W.map (correction field)).flatten) (.prime q):ℤ):ZMod 2)=
      if q=p then 1 else 0 := by
  rw [PrintedPublicMatrixLayout.exponentCoordinate,PhysicalPivotIdentity.word,←above (baseCut j N) q hi,
    (LateAuxiliaryReturnedWord.sourceValid F bad bits W ret).2]
  by_cases h:q=p
  · subst q
    norm_num [PhysicalPivotIdentity.debit]
    decide
  · simp [PhysicalPivotIdentity.debit,h]

end LateAuxiliaryReturnedColumns
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReturnedColumns.sourceColumns
set_option linter.hashCommand false in
#print axioms LateAuxiliaryReturnedColumns.highRational
