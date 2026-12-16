module

public import MainTopRecursiveSearch

@[expose] public section

/-! Astra 6.2. Separate a first verified clean hit from the actual
completion of its children, with the three original stopping counters. -/
noncomputable section
namespace RecursiveStoppedWitness
open Finset FifthPrintedStoppedSource FifthOwnRawSearch
open scoped Classical

variable {U H : Type*}

def genuine (o : Trial) : Trial := {o with reachesBoundary:=false}

/-- A transition is reached before the real call exhausts any counter
or succeeds. The same rank stream and sequence of public histories is used. -/
inductive Reached (trial : H→U→Trial) (step : H→U→H) :
    List U→ℕ→ℕ→H→H→U→Prop where
  | here (u : U) (xs : List U) (a c : ℕ) (h : H) : Reached trial step (u::xs) (a+1) (c+1) h h u
  | later {u v : U} {xs : List U} {a c : ℕ} {h h' : H} (live : (genuine (trial h u)).win=false)
      (rec : Reached trial step xs (a+1-CommonField.flag (trial h u).invocationMark)
        (c+1-CommonField.flag (trial h u).candidateMark) (step h u) h' v) :
      Reached trial step (u::xs) (a+1) (c+1) h h' v

private theorem mismatch (o : Trial) (first : o.win=true) (real : (genuine o).win=false) :
    o.verified=true ∧ o.reachesBoundary=true ∧ o.earlierCompletion=false := by
  rcases o with ⟨f,i,v,b,c⟩
  cases f <;> cases v <;> cases b <;> cases c <;> simp_all [genuine,Trial.win]

theorem failedHit (trial : H→U→Trial) (step : H→U→H) :
    ∀(xs : List U) (a c : ℕ) (h : H),
      aborts (fun k u=>genuine (trial k u)) step xs a c h=true →
      aborts trial step xs a c h=false →
      ∃k u,Reached trial step xs a c h k u ∧ (trial k u).verified=true ∧
        (trial k u).reachesBoundary=true ∧ (trial k u).earlierCompletion=false := by
  intro xs
  induction xs with
  | nil => simp [aborts]
  | cons u xs ih =>
    intro a c h real obs
    cases a with
    | zero => simp [aborts] at obs
    | succ a =>
      cases c with
      | zero => simp [aborts] at obs
      | succ c =>
        have live : (genuine (trial h u)).win=false := by
          cases hw : (genuine (trial h u)).win with
          | false => rfl
          | true => simp [aborts,hw] at real
        by_cases win : (trial h u).win=true
        · exact ⟨h,u,.here u xs a c h,mismatch _ win live⟩
        · simp only [aborts,live,Bool.false_eq_true,if_false] at real
          simp only [aborts,win,if_false] at obs
          obtain ⟨k,v,r,w⟩ := ih _ _ _ real obs
          exact ⟨k,v,.later live r,w⟩

theorem actualHit {G : Type*} {D K : Finset Point} (N : ℕ)
    (call : H→Block D G→Attempt) (step : H→Block D G→H)
    (xs : List (Block D G)) (a c : ℕ) (h : H)
    (real : aborts (observe N D ∅ call) step xs a c h=true)
    (obs : aborts (observe N D K call) step xs a c h=false) :
    ∃k u,Reached (observe N D K call) step xs a c h k u ∧
       (call k u).verified=true ∧ (∃v∈K,ranks D u.1=some v) ∧ (call k u).completedRow=false := by
  have eq : observe N D ∅ call=(fun k u=>genuine (observe N D K call k u)) := by
    funext k u
    simp [observe,genuine,rankHit]
  rw [eq] at real
  obtain ⟨k,u,r,v,b,no⟩ := failedHit _ step xs a c h real obs
  have hit : u.1∈rankHit D K := of_decide_eq_true b
  exact ⟨k,u,r,v,(mem_filter.mp hit).2,no⟩

end RecursiveStoppedWitness
#print axioms RecursiveStoppedWitness.actualHit
