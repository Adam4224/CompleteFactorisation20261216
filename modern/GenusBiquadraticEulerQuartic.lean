module
public import GenusBiquadraticEuler
@[expose] public section

/-! Astra 6.2. The biquadratic zeta identity stated solely in terms
of the actual quadratic intermediate fields of a quartic Galois extension. -/
namespace GenusBiquadraticEuler
open scoped BigOperators NumberField

/-- The version stated in terms of the actual Galois group and the fixed
subgroups of the three quadratic intermediate fields. -/
theorem dedekind_identity_intermediate (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (M : Fin 3 → IntermediateField K L) (degree : ∀ j, Module.finrank K (M j) = 2)
    (labels : Labels ≃ (L ≃ₐ[K] L)) (identity : labels 0 = 1)
    (lines : ∀ j g, g ∈ (M j).fixingSubgroup ↔ g = 1 ∨ g = labels j.succ)
    (exponent : ∀ g : L ≃ₐ[K] L, g^2=1)
    (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta L s * (NumberField.dedekindZeta K s)^2 =
      ∏ j, NumberField.dedekindZeta (M j) s := by
  letI quadratic (j : Fin 3) : Algebra.IsQuadraticExtension K (M j) :=
    { toFree := inferInstance, finrank_eq_two' := degree j }
  let J (j : Fin 3) := (M j) ≃ₐ[K] (M j)
  let H (j : Fin 3) := _root_.fixingSubgroup (L ≃ₐ[K] L) (M j : Set L)
  letI upper (j : Fin 3) : IsGaloisGroup (H j) (𝓞 (M j)) (𝓞 L) := by
    change IsGaloisGroup (_root_.fixingSubgroup (L ≃ₐ[K] L) (M j : Set L)) (𝓞 (M j)) (𝓞 L)
    letI := IsGaloisGroup.intermediateField (G := L ≃ₐ[K] L) (K := K) (L := L) (M j)
    exact IsGaloisGroup.of_isFractionRing _ _ _ (M j) L
  have cardJ (j : Fin 3) : Nat.card (J j) = 2 :=
    (IsGaloisGroup.card_eq_finrank (J j) K (M j)).trans (degree j)
  exact dedekind_identity K L (L ≃ₐ[K] L) (fun j => M j) J H
    labels identity lines exponent cardJ s hs

/-- A quartic Galois extension with three distinct quadratic intermediate
fields has the actual Dedekind-zeta relation, with no supplied labelling. -/
theorem dedekind_identity_quartic (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (quartic : Module.finrank K L = 4) (M : Fin 3 → IntermediateField K L)
    (distinct : Function.Injective M) (degree : ∀ j, Module.finrank K (M j) = 2)
    (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta L s * (NumberField.dedekindZeta K s)^2 =
      ∏ j, NumberField.dedekindZeta (M j) s := by
  classical
  let G := L ≃ₐ[K] L
  let H (j : Fin 3) := (M j).fixingSubgroup
  have hc (j : Fin 3) : Nat.card (H j) = 2 := by
    change Nat.card (M j).fixingSubgroup = 2
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have h := Module.finrank_mul_finrank K (M j) L
    rw [degree j, quartic] at h
    omega
  have line (j : Fin 3) : ∃ g : G, g ≠ 1 ∧ ∀ x : G, x ∈ H j ↔ x = 1 ∨ x = g := by
    obtain ⟨a,b,ne,e⟩ := Set.ncard_eq_two.mp (show (H j : Set G).ncard = 2 from hc j)
    have one : (1 : G) ∈ ({a,b} : Set G) := e ▸ (H j).one_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at one
    rcases one with one | one
    · subst a
      exact ⟨b,ne.symm,fun x => by change x ∈ (H j : Set G) ↔ _; rw [e]; simp⟩
    · subst b
      exact ⟨a,ne,fun x => by change x ∈ (H j : Set G) ↔ _; rw [e]; simp [or_comm]⟩
  choose g ng line using line
  have gi : Function.Injective g := by
    intro j k eq
    apply distinct
    have he : H j = H k := by ext x; rw [line j,line k,eq]
    simpa only [H, IsGalois.fixedField_fixingSubgroup] using
      congrArg (IntermediateField.fixedField (F := K) (E := L)) he
  let f : Labels → G := Fin.cases 1 g
  have fi : Function.Injective f := by
    intro j k h
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact (ng k h.symm).elim
    | succ j =>
      cases k using Fin.cases with
      | zero => exact (ng j h).elim
      | succ k => exact congrArg Fin.succ (gi h)
  letI : Fintype G := Fintype.ofFinite _
  have cg : Fintype.card G = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact (IsGaloisGroup.card_eq_finrank G K L).trans quartic
  let other : Labels ≃ G := (Fintype.equivFinOfCardEq cg).symm
  let e : Labels ≃ G := Equiv.ofBijective f ⟨fi, (Finite.injective_iff_surjective_of_equiv other).mp fi⟩
  have square_g (j : Fin 3) : g j ^ 2 = 1 := by
    have mem : g j ∈ H j := (line j (g j)).mpr (Or.inr rfl)
    rcases (line j (g j ^ 2)).mp ((H j).pow_mem mem 2) with sq | sq
    · exact sq
    · apply (ng j).elim
      exact mul_left_cancel (by simpa [pow_two] using sq : g j * g j = g j * 1)
  have sq (x : G) : x ^ 2 = 1 := by
    obtain ⟨j, rfl⟩ := e.surjective x
    refine Fin.cases ?_ (fun j => ?_) j
    · exact one_pow 2
    · exact square_g j
  exact dedekind_identity_intermediate K L M degree e rfl (fun j => line j) sq s hs

end GenusBiquadraticEuler

#print axioms GenusBiquadraticEuler.dedekind_identity_intermediate
#print axioms GenusBiquadraticEuler.dedekind_identity_quartic
