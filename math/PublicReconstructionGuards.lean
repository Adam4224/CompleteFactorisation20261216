module

public import GuardedPublicDependency

@[expose] public section

/-! Astra 6.2. Exact ordinary-abort condition for the ordered modular
guards, and the nonvanishing denominator after field setup. -/

noncomputable section
namespace PublicReconstructionGuards
open GuardedPublicDependency PublicComplete PublicAnchorGuards
open Polynomial
open scoped NumberField Classical

theorem guardList_append_pass {N : ℕ} [NeZero N] (before after : List (ZMod N))
    (unit : ∀ z ∈ before, IsUnit z) :
    guardList (before ++ after) = guardList after := by
  induction before with
  | nil => rfl
  | cons z before ih =>
    obtain ⟨u, hu⟩ := guardUnit_ok (unit z (List.mem_cons_self))
    simp only [List.cons_append, guardList, hu]
    exact ih (fun x hx => unit x (List.mem_cons_of_mem _ hx))

theorem guardList_zero_exact {N : ℕ} [NeZero N] [Nontrivial (ZMod N)] (l : List (ZMod N)) :
    guardList l = .error .zero ↔
      ∃ before after : List (ZMod N), l = before ++ 0 :: after ∧
        ∀ z ∈ before, IsUnit z := by
  constructor
  · intro h
    induction l with
    | nil => simp [guardList] at h
    | cons z l ih =>
      cases hu : guardUnit z with
      | ok u =>
        simp only [guardList, hu] at h
        obtain ⟨before, after, eq, units⟩ := ih h
        refine ⟨z :: before, after, congrArg (z :: ·) eq, ?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨u.property ▸ u.val.isUnit, units⟩
      | error e =>
        simp only [guardList, hu, Except.error.injEq] at h
        have hz : z = 0 := (guardUnit_zero_iff z).mp (hu.trans (congrArg Except.error h))
        subst z
        exact ⟨[], l, rfl, by simp⟩
  · rintro ⟨before, after, rfl, units⟩
    rw [guardList_append_pass before _ units]
    simp only [guardList, (guardUnit_zero_iff (0 : ZMod N)).mpr rfl]

theorem final_denominator_unit {N : ℕ} {K : Type*} [Field K] [NumberField K]
    {I J : Type*} {P : Problem N K I J} (setup : SelectedFieldColumns.Prepared P) :
    IsUnit (aeval P.point (derivative P.g) * aeval P.point P.V) := by
  apply setup.derivative.mul
  change IsUnit (aeval P.point (SignedCertificates.side P.I P.A P.a P.b
    (fun i => !P.pos i) P.m))
  rw [RowComposition.sideAtInput _ _ _ _ _ _ _ P.Au P.x setup.au setup.atoms]
  exact Units.isUnit _

theorem final_denominator_nonzero {N : ℕ} [Nontrivial (ZMod N)] {K : Type*}
    [Field K] [NumberField K] {I J : Type*} {P : Problem N K I J}
    (setup : SelectedFieldColumns.Prepared P) :
    aeval P.point (derivative P.g) * aeval P.point P.V ≠ 0 :=
  (final_denominator_unit setup).ne_zero

section Ledger
variable {N : ℕ} {F R B : Type*} {K Atom Probe : F → Type*}
variable [∀j, Field (K j)] [∀j, NumberField (K j)]
variable (D : RawLedger N F R B K Atom Probe)

theorem zero_guard_iff_derivative
    (smallQ : ∀ j ∈ D.fields, (D.field j).Q ≠ 0 ∧ (D.field j).Q.natAbs < N)
    (smallA : ∀ j ∈ D.fields, (D.field j).A ≠ 0 ∧ (D.field j).A.natAbs < N)
    (rat : ∀ v ∈ D.base, D.rat v ≠ 0)
    (value : ∀ k ∈ D.offered, D.value k ≠ 0) :
    (0 : ZMod N) ∈ D.guards ↔ ∃ j ∈ D.fields, (D.field j).rawDerivative = 0 := by
  constructor
  · intro hz
    rcases (D.guard_membership 0).mp hz with
      ⟨j, hj, eq | eq | eq⟩ | ⟨v, hv, eq⟩ | ⟨k, hk, eq⟩
    · exact (residue_ne_zero_of_small _ (smallQ j hj).1 (smallQ j hj).2 eq.symm).elim
    · exact (residue_ne_zero_of_small _ (smallA j hj).1 (smallA j hj).2 eq.symm).elim
    · exact ⟨j, hj, eq.symm⟩
    · exact (rat v hv eq).elim
    · exact (value k hk eq).elim
  · rintro ⟨j, hj, eq⟩
    exact (D.guard_membership 0).mpr (Or.inl ⟨j, hj, Or.inr (Or.inr eq.symm)⟩)

end Ledger
end PublicReconstructionGuards

#print axioms PublicReconstructionGuards.guardList_zero_exact
#print axioms PublicReconstructionGuards.final_denominator_nonzero
#print axioms PublicReconstructionGuards.zero_guard_iff_derivative
