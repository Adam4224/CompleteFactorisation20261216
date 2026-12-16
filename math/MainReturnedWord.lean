module

public import FifthRecursiveSourceTransaction

@[expose] public section

/-! Astra 6.2. The stopped search and the child loop identify the actual
successful transaction and preserve the list of completed child words. -/
noncomputable section
namespace MainReturnedWord
open MainInternalChildLoop MainInternalRequestLoop FifthPrintedStoppedSource
open FifthOwnRawSearch (ranks)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

/-- A retained record was returned by one of the actual consumed blocks. -/
theorem stoppedRow {N : ℕ} {H U : Type*} (trial : H→U→Trial) (step : H→U→H×Outcome N Word)
    (coins : List U) (a c : ℕ) (state : H) (W : Word)
    (returned : (search trial step coins a c state).2=.row W) :
    ∃ k u,u∈coins ∧ (step k u).2=.row W := by
  induction coins generalizing state a c with
  | nil => simp [search] at returned
  | cons u us ih =>
    cases a with
    | zero => simp [search] at returned
    | succ a =>
      cases c with
      | zero => simp [search] at returned
      | succ c =>
        by_cases bad : (step state u).2.failedFlag=true
        · simp only [search,if_pos bad] at returned
          obtain ⟨k,w,mem,row⟩ := ih _ _ _ returned
          exact ⟨k,w,List.mem_cons.mpr (Or.inr mem),row⟩
        · simp only [search,if_neg bad] at returned
          exact ⟨state,u,List.mem_cons_self,returned⟩

/-- The list returned by the depth-first child loop has exactly the order
and multiplicity of the pending labels. -/
theorem childRows {N : ℕ} {W H C : Type*} (child : H→ℕ→C→H×Outcome N W) :
    ∀ (m : ℕ) (qs : List ℕ) (coins : Tape C m) (state : H) (words : List W),
    (MainInternalChildLoop.run child m qs coins state).2=.row words →
      List.Forall₂ (fun q word=>∃k cs,(child k q cs).2=.row word) qs words := by
  intro m
  induction m with
  | zero =>
    intro qs coins state words returned
    cases qs with
    | nil =>
      have same : []=words := Outcome.row.inj returned
      rw [←same]
      exact .nil
    | cons q qs => exact False.elim (by contradiction)
  | succ m ih =>
    intro qs coins state words returned
    cases qs with
    | nil =>
      have same : []=words := Outcome.row.inj returned
      rw [←same]
      exact .nil
    | cons q qs =>
      obtain ⟨cs,tail⟩ := coins
      simp only [MainInternalChildLoop.run] at returned
      cases event : child state q cs with
      | mk next out =>
        cases out with
        | failed => simp only [event] at returned <;> contradiction
        | factor d checked => simp only [event] at returned <;> contradiction
        | row w =>
          simp only [event] at returned
          cases h : (MainInternalChildLoop.run child m qs tail next).2 with
          | failed =>
            rw [h] at returned
            change (Outcome.failed : Outcome N (List W))=.row words at returned
            cases returned
          | factor d checked =>
            rw [h] at returned
            change (Outcome.factor d checked : Outcome N (List W))=.row words at returned
            cases returned
          | row Ws =>
            have same : (Outcome.row (w::Ws) : Outcome N (List W))=.row words := by simpa only [h] using! returned
            rw [←Outcome.row.inj same]
            exact .cons ⟨state,cs,congrArg Prod.snd event⟩ (ih qs tail next Ws h)

theorem reachedRow {N : ℕ} {H G : Type*} (D : Finset Point)
    (call : H→Block D G→Attempt) (abortState : H→Block D G→H)
    (finish : H→Point→G→H×Outcome N Word) (state : H) (bits : Block D G) (W : Word)
    (returned : (MainInternalRequestLoop.execute D call abortState finish state bits).2=.row W) :
    ∃ v,ranks D bits.1=some v ∧ (call state bits).verified=true ∧ (finish state v bits.2).2=.row W := by
  unfold MainInternalRequestLoop.execute at returned
  dsimp only at returned
  split at returned
  · contradiction
  · split at returned
    · rename_i t
      cases dec : ranks D bits.1 with
      | none => simp only [dec,Option.elim] at returned <;> contradiction
      | some v => exact ⟨v,rfl,t,by simpa only [dec,Option.elim] using returned⟩
    · contradiction

end MainReturnedWord
#print axioms MainReturnedWord.stoppedRow
#print axioms MainReturnedWord.childRows




#print axioms MainReturnedWord.reachedRow
