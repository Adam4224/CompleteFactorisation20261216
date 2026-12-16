module

public import BitYCost

@[expose] public section

/-! The number of tree visits is determined by the two input trees.
The totalized function below uses zero on a divergent call. All uses
on the factoring program are accompanied by a termination proof. -/
namespace BitYVisits
open BitXHeap.Tree BitXCode
variable {p x y z : T} {i j : ℕ}
set_option maxHeartbeats 2400000

theorem unique (a : Counted p x y i) (b : Counted p x z j) : y = z ∧ i = j := by
  induction a generalizing z j with
  | literal => cases b; exact ⟨rfl,rfl⟩
  | env => cases b; exact ⟨rfl,rfl⟩
  | lam => cases b; exact ⟨rfl,rfl⟩
  | fst _ ih =>
    cases b with
    | fst e => obtain ⟨rfl,rfl⟩ := ih e; exact ⟨rfl,rfl⟩
  | snd _ ih =>
    cases b with
    | snd e => obtain ⟨rfl,rfl⟩ := ih e; exact ⟨rfl,rfl⟩
  | mk _ _ ia ib =>
    cases b with
    | mk r s =>
      obtain ⟨rfl,rfl⟩ := ia r
      obtain ⟨rfl,rfl⟩ := ib s
      exact ⟨rfl,rfl⟩
  | no _ _ ia ib =>
    cases b with
    | no r s =>
      obtain ⟨_,rfl⟩ := ia r
      obtain ⟨rfl,rfl⟩ := ib s
      exact ⟨rfl,rfl⟩
    | yes r _ => cases (ia r).1
  | yes _ _ ia ib =>
    cases b with
    | no r _ => cases (ia r).1
    | yes r s =>
      obtain ⟨_,rfl⟩ := ia r
      obtain ⟨rfl,rfl⟩ := ib s
      exact ⟨rfl,rfl⟩
  | app _ _ _ ia ib ic =>
    cases b with
    | app r s t =>
      obtain ⟨eq,rfl⟩ := ia r
      obtain ⟨rfl,rfl⟩ := T.pair.inj eq
      obtain ⟨rfl,rfl⟩ := ib s
      obtain ⟨rfl,rfl⟩ := ic t
      exact ⟨rfl,rfl⟩

open scoped Classical in
noncomputable def visits (p x : T) : ℕ :=
  if h : ∃ n, ∃ v, Counted p x v n then h.choose else 0

theorem visits_eq (a : Counted p x y i) : visits p x = i := by
  have h : ∃ n, ∃ v, Counted p x v n := ⟨i,y,a⟩
  rw [visits,dite_eq_left h]
  exact (unique h.choose_spec.choose_spec a).2

theorem reached (a : Eval p x y) : Counted p x y (visits p x) := by
  obtain ⟨_,h⟩ := counted a
  rwa [visits_eq h]

theorem visits_le (a : BitYCost.Within p x y i) : visits p x ≤ i := by
  obtain ⟨_,le,h⟩ := a
  rwa [visits_eq h]

end BitYVisits

#print axioms BitYVisits.reached
