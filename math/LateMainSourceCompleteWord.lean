module

public import LateMainSourceWordSupport
public import PhysicalFieldSetup

@[expose] public section

/-! Astra 6.2. A word returned by field setup, together with the exact
sampled length, is its own decoded coefficient vector. -/
noncomputable section
namespace LateMainSourceCompleteWord

theorem listed {xs : List (Option ℤ)} {d : ℕ} (len : xs.length=d)
    (ok : none∉xs) :
    xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs) := by
  subst d
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | none => exact (ok (List.mem_cons_self)).elim
    | some c =>
      have nt : none∉tail := fun h=>ok (List.mem_cons_of_mem _ h)
      unfold VectorCoefficientLaw.listed
      rw [List.length_cons,List.ofFn_succ]
      congr 1
      exact ih nt

end LateMainSourceCompleteWord
set_option linter.hashCommand false in
#print axioms LateMainSourceCompleteWord.listed
