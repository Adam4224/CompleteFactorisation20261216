module

public import BitDemand

@[expose] public section

/-! The compiled reader cannot manufacture a success. A paid success
determines a finite path available with the same budget. -/
namespace BitDemand
open BitEpochCostCutoff
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {α : Type}

theorem recover (s : State α) (w : List Bool) (v : α) (fuel budget : ℕ)
    (ok : (run step fuel budget s w).result = some v) :
    ∃ z c, Done (s ()) w v z c ∧ c ≤ budget := by
  induction fuel generalizing s budget w with
  | zero =>
    cases cmd : s () with
    | stop a =>
      simp only [run,step,cmd] at ok
      subst a
      exact ⟨w,0,.ret _ _,Nat.zero_le _⟩
    | pay | draw => simp only [run,step,cmd,reduceCtorEq] at ok
  | succ n ih =>
    cases cmd : s () with
    | stop a =>
      simp only [run,step,cmd] at ok
      subst a
      exact ⟨w,0,.ret _ _,Nat.zero_le _⟩
    | pay e t =>
      by_cases fit : e+1 ≤ budget
      · simp only [run,step,cmd,ite_eq_left fit] at ok
        obtain ⟨z,c,path,h⟩ := ih t w _ ok
        exact ⟨z,e+1+c,.pay e path,by omega⟩
      · simp only [run,step,cmd,ite_eq_right fit,reduceCtorEq] at ok
    | draw e t =>
      by_cases fit : e+1 ≤ budget
      · cases w with
        | nil => simp only [run,step,cmd,ite_eq_left fit,reduceCtorEq] at ok
        | cons b w =>
          have choose : (if b then (fun _ : Unit => t true) else (fun _ : Unit => t false)) =
              (fun _ : Unit => t b) := by cases b <;> rfl
          simp only [run,step,cmd,ite_eq_left fit,choose] at ok
          obtain ⟨z,c,path,h⟩ := ih (fun _ => t b) w _ ok
          exact ⟨z,e+1+c,.draw e b path,by omega⟩
      · simp only [run,step,cmd,ite_eq_right fit,reduceCtorEq] at ok

theorem success_iff (s : State α) (w : List Bool) (f : ℕ) (v : α) :
    (run step f f s w).result = some v ↔ ∃ z c, Done (s ()) w v z c ∧ c ≤ f := by
  refine ⟨recover s w v f f,?_⟩
  rintro ⟨z,c,path,h⟩
  rw [path.execute s rfl f f h h]

theorem exact_path (s : State α) (w : List Bool) (f : ℕ) (v : α)
    (ok : (run step f f s w).result = some v) :
    let bill := run step f f s w
    Done (s ()) w v (w.drop bill.draws) bill.paid ∧ bill.draws ≤ bill.paid ∧ bill.paid ≤ f := by
  obtain ⟨z,c,path,h⟩ := (success_iff s w f v).mp ok
  obtain ⟨u,rfl,b⟩ := path.tail
  rw [path.execute s rfl f f h h]
  simpa only [List.length_append,Nat.add_sub_cancel,List.drop_left] using And.intro path (And.intro b h)

end BitDemand
set_option linter.hashCommand false in
#print axioms BitDemand.exact_path
