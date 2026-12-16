-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0073
public import DZ436.P0130
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import DZ436.P0112

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorLocalComparison
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Narrow finite and local conductor exponents

The narrow finite conductor is the finite component of the conductor in
the all-real-positive convention.  We formulate its local condition
directly inside the idele class group: insert a higher unit at one finite
place and `1` at every other place, then pass to the idele class group.

The proof is constructive.  One inequality follows by restricting any
global defining modulus to one place.  For the reverse inequality, replace
one exponent of a fixed defining modulus by the local minimum and split an
idele into its one-place component and the remaining defining-modulus
component.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- If a global defining modulus exists, then at every finite place some
higher-unit class subgroup is already contained in the given subgroup. -/
theorem exists_localDefiningExponent
    (H : Subgroup (IdeleClassGroup K))
    (h : ∃ m, IsDefiningModulus H m)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ n : ℕ,
      RayClass.localHigherUnitClassSubgroup v n ≤ H := by
  let m := Classical.choose h
  refine ⟨m.finitePart v, ?_⟩
  exact
    (RayClass.localHigherUnitClassSubgroup_le_congruenceSubgroup
      m v).trans (Classical.choose_spec h)

namespace ConductorialSubgroup

/-- The finite local conductor exponent seen by a conductorial subgroup. -/
noncomputable def narrowFiniteLocalConductorExponent
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.find (exists_localDefiningExponent H.1 H.2 v)

/-- The finite local conductor exponent has its defining higher-unit
inclusion. -/
theorem narrowFiniteLocalConductorExponent_spec
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.localHigherUnitClassSubgroup v
        (H.narrowFiniteLocalConductorExponent v) ≤ H.1 :=
  Nat.find_spec (exists_localDefiningExponent H.1 H.2 v)

/-- Minimality of the finite local conductor exponent. -/
theorem narrowFiniteLocalConductorExponent_le
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ}
    (hn : RayClass.localHigherUnitClassSubgroup v n ≤ H.1) :
    H.narrowFiniteLocalConductorExponent v ≤ n := by
  exact Nat.find_min'
    (exists_localDefiningExponent H.1 H.2 v) hn

/-- The finite local conductor exponent vanishes exactly when the full
finite-place integral-unit class subgroup lies in the subgroup. -/
theorem narrowFiniteLocalConductorExponent_eq_zero_iff
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteLocalConductorExponent v = 0 ↔
      RayClass.localHigherUnitClassSubgroup v 0 ≤ H.1 := by
  constructor
  · intro hzero
    simpa only [hzero] using
      H.narrowFiniteLocalConductorExponent_spec v
  · intro hlocal
    exact Nat.eq_zero_of_le_zero
      (H.narrowFiniteLocalConductorExponent_le v hlocal)

end ConductorialSubgroup

/-- Replacing one finite exponent of a defining modulus, while retaining its
selected real places, again gives a defining modulus. -/
theorem replaceFiniteExponent_definingModulus
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K)
    (hm : IsDefiningModulus H m)
    (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ)
    (hn : RayClass.localHigherUnitClassSubgroup v n ≤ H) :
    IsDefiningModulus H
      (m.replaceFinitePart (m.finitePart.update v n)) := by
  let m' : RayClass.Modulus K :=
    m.replaceFinitePart (m.finitePart.update v n)
  change IsDefiningModulus H m'
  let q : IdeleGroup K →* IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  rw [IsDefiningModulus, RayClass.Modulus.congruenceSubgroup,
    Subgroup.map_le_iff_le_comap]
  apply sup_le
  · intro a ha
    have ha' := (RayClass.Modulus.mem_ideleCongruenceSubgroup_iff m' a).1 ha
    let s : IdeleGroup K :=
      IdeleGroup.finitePlaceIdele v (a.2 v)
    let b : IdeleGroup K := a * s⁻¹
    have hav :
        a.2 v ∈ RayClass.localHigherUnitGroup v n := by
      simpa [m', RayClass.Modulus.replaceFinitePart] using ha'.2 v
    have hsH : q s ∈ H := by
      apply hn
      exact ⟨a.2 v, hav, rfl⟩
    have hbCong : b ∈ m.ideleCongruenceSubgroup := by
      rw [RayClass.Modulus.mem_ideleCongruenceSubgroup_iff]
      refine ⟨?_, ?_⟩
      · rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff_local]
        intro w
        have haw :=
          (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff_local
            m' a.1).1 ha'.1 w
        have hlocal :
            m'.localInfiniteCongruenceSubgroup w =
              m.localInfiniteCongruenceSubgroup w := by
          simp [m']
        rw [hlocal] at haw
        change IdeleGroup.infiniteComponent w b ∈
          m.localInfiniteCongruenceSubgroup w
        dsimp only [b]
        rw [map_mul, map_inv]
        dsimp only [s]
        rw [IdeleGroup.finitePlaceIdele_infiniteComponent,
          inv_one, mul_one]
        exact haw
      · rw [RayClass.mem_finiteCongruenceSubgroup_iff]
        intro w
        by_cases hw : w = v
        · subst w
          change IdeleGroup.finiteComponent v b ∈
            RayClass.localHigherUnitGroup v (m.finitePart v)
          dsimp only [b]
          rw [map_mul, map_inv]
          dsimp only [s]
          rw [IdeleGroup.finitePlaceIdele_finiteComponent_same,
            IdeleGroup.finiteComponent_apply,
            mul_inv_cancel]
          exact Subgroup.one_mem _
        · have haw := ha'.2 w
          have hupdate : (m'.finitePart w) = m.finitePart w := by
            simp [m', RayClass.Modulus.replaceFinitePart, hw]
          rw [hupdate] at haw
          change IdeleGroup.finiteComponent w b ∈
            RayClass.localHigherUnitGroup w (m.finitePart w)
          dsimp only [b]
          rw [map_mul, map_inv]
          dsimp only [s]
          rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne
              v w (a.2 v) hw,
            inv_one, mul_one,
            IdeleGroup.finiteComponent_apply]
          exact haw
    have hbH : q b ∈ H := by
      apply hm
      rw [RayClass.Modulus.congruenceSubgroup]
      exact ⟨b, Subgroup.mem_sup_left hbCong, rfl⟩
    have hab : a = b * s := by
      dsimp [b]
      group
    change q a ∈ H
    rw [hab, map_mul]
    exact H.mul_mem hbH hsH
  · intro a ha
    change q a ∈ H
    have hqa : q a = 1 :=
      (QuotientGroup.eq_one_iff a).2 ha
    rw [hqa]
    exact H.one_mem

namespace ConductorialSubgroup

/-- The narrow finite conductor exponent equals the independently defined
finite local conductor exponent at every finite place. -/
theorem narrowFiniteConductorExponent_eq_narrowFiniteLocalConductorExponent
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductorExponent v =
      H.narrowFiniteLocalConductorExponent v := by
  apply le_antisymm
  · let m := H.chosenDefiningModulus
    have hm : IsDefiningModulus H.1 m :=
      H.chosenDefiningModulus_spec
    have hlocal :
        RayClass.localHigherUnitClassSubgroup v
            (H.narrowFiniteLocalConductorExponent v) ≤ H.1 :=
      H.narrowFiniteLocalConductorExponent_spec v
    have hupdate :
        IsDefiningModulus H.1
          (m.replaceFinitePart
            (m.finitePart.update v
              (H.narrowFiniteLocalConductorExponent v))) :=
      replaceFiniteExponent_definingModulus H.1 m hm v
        (H.narrowFiniteLocalConductorExponent v) hlocal
    have hle :=
      H.narrowFiniteConductorExponent_le hupdate v
    simpa [m, RayClass.Modulus.replaceFinitePart] using hle
  · obtain ⟨m, hm, hmv⟩ :=
      H.narrowFiniteConductorExponent_spec v
    have hlocal :
        RayClass.localHigherUnitClassSubgroup v (m.finitePart v) ≤ H.1 :=
      (RayClass.localHigherUnitClassSubgroup_le_congruenceSubgroup
        m v).trans hm
    exact (H.narrowFiniteLocalConductorExponent_le v hlocal).trans_eq hmv

/-- The exponent of the narrow finite conductor at every finite place is
its finite local conductor exponent. -/
theorem narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductor v =
      H.narrowFiniteLocalConductorExponent v := by
  rw [H.narrowFiniteConductor_apply,
    H.narrowFiniteConductorExponent_eq_narrowFiniteLocalConductorExponent v]

/-- A defining modulus can be chosen to agree with the narrow finite
conductor on any prescribed finite set of finite places and with the
fixed bounding modulus away from that set. -/
theorem exists_definingModulus_finitePart_agrees_on_finset
    (H : ConductorialSubgroup K)
    (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ m : RayClass.Modulus K,
      IsDefiningModulus H.1 m ∧
        (∀ v ∈ s, m.finitePart v = H.narrowFiniteConductor v) ∧
        (∀ v ∉ s, m.finitePart v = H.narrowFiniteConductorBoundingModulus v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine
        ⟨H.chosenDefiningModulus,
          H.chosenDefiningModulus_spec, ?_, ?_⟩
      · intro v hv
        simp at hv
      · intro v _hv
        rfl
  | @insert v s hv ih =>
      obtain ⟨m, hm, hmOn, hmOff⟩ := ih
      let m' : RayClass.Modulus K :=
        m.replaceFinitePart
          (m.finitePart.update v (H.narrowFiniteConductor v))
      have hlocal :
          RayClass.localHigherUnitClassSubgroup v
              (H.narrowFiniteConductor v) ≤ H.1 := by
        rw [H.narrowFiniteConductor_apply,
          H.narrowFiniteConductorExponent_eq_narrowFiniteLocalConductorExponent v]
        exact H.narrowFiniteLocalConductorExponent_spec v
      have hm' : IsDefiningModulus H.1 m' :=
        replaceFiniteExponent_definingModulus H.1 m hm v
          (H.narrowFiniteConductor v) hlocal
      refine ⟨m', hm', ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hws
        · simp [m', RayClass.Modulus.replaceFinitePart]
        · by_cases hwv : w = v
          · subst w
            simp [m', RayClass.Modulus.replaceFinitePart]
          · simpa [m', RayClass.Modulus.replaceFinitePart, hwv] using hmOn w hws
      · intro w hw
        have hwv : w ≠ v := by
          intro hwv
          subst w
          exact hw (Finset.mem_insert_self v s)
        have hws : w ∉ s := by
          intro hws
          exact hw (Finset.mem_insert_of_mem hws)
        simpa [m', RayClass.Modulus.replaceFinitePart, hwv] using hmOff w hws

/-- A defining full modulus can be chosen whose finite part is exactly the
narrow finite conductor. -/
theorem exists_definingModulus_finitePart_eq_narrowFiniteConductor
    (H : ConductorialSubgroup K) :
    ∃ m : RayClass.Modulus K,
      IsDefiningModulus H.1 m ∧
        m.finitePart = H.narrowFiniteConductor := by
  classical
  obtain ⟨m, hm, hmOn, hmOff⟩ :=
    H.exists_definingModulus_finitePart_agrees_on_finset
      H.narrowFiniteConductorBoundingModulus.support
  refine ⟨m, hm, ?_⟩
  ext v
  by_cases hv : v ∈ H.narrowFiniteConductorBoundingModulus.support
  · exact hmOn v hv
  · have hbound : H.narrowFiniteConductorBoundingModulus v = 0 := by
      exact Finsupp.notMem_support_iff.mp hv
    have hmzero : m.finitePart v = 0 :=
      (hmOff v hv).trans hbound
    have hfinite_le :
        H.narrowFiniteConductor v ≤
          H.narrowFiniteConductorBoundingModulus v := by
      simpa only [ConductorialSubgroup.narrowFiniteConductorBoundingModulus] using
        H.narrowFiniteConductor_le H.chosenDefiningModulus_spec v
    rw [hbound] at hfinite_le
    have hfinite_zero : H.narrowFiniteConductor v = 0 :=
      Nat.eq_zero_of_le_zero hfinite_le
    exact hmzero.trans hfinite_zero.symm

/-- The narrow finite conductor reverses inclusions of conductorial
subgroups. -/
theorem narrowFiniteConductor_antitone
    (H J : ConductorialSubgroup K)
    (hHJ : H.1 ≤ J.1) :
    J.narrowFiniteConductor ≤ H.narrowFiniteConductor := by
  intro v
  rw [J.narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent v,
    H.narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent v]
  apply J.narrowFiniteLocalConductorExponent_le v
  exact (H.narrowFiniteLocalConductorExponent_spec v).trans hHJ

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorLattice
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Lattice operations on narrow finite conductors

Increasing a modulus decreases its ray congruence subgroup.  This
contravariance makes the narrow finite conductor of an intersection of
norm subgroups the pointwise maximum of their narrow finite conductors.
Under class-field correspondence, this is the finite-part lcm formula
for a compositum.  For a generated subgroup one obtains the
complementary divisibility by the pointwise minimum.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- Finite idèle congruence subgroups are contravariant in the modulus. -/
theorem rayClassFiniteCongruenceSubgroup_antitone
    {m n : RayClass.FiniteModulus K} (hmn : m ≤ n) :
    RayClass.finiteCongruenceSubgroup n ≤
      RayClass.finiteCongruenceSubgroup m := by
  intro a ha v
  exact
    RayClass.localHigherUnitGroup_antitone
      (K := K) v (hmn v) (ha v)

/-- Infinite idèle congruence subgroups are contravariant in the full
modulus: selecting more real places imposes more positivity conditions. -/
theorem rayClassInfiniteCongruenceSubgroup_antitone
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    n.infiniteCongruenceSubgroup ≤
      m.infiniteCongruenceSubgroup := by
  intro a ha
  rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff] at ha ⊢
  intro v hv
  exact ha v (hmn.2 hv)

/-- Idèle congruence subgroups are contravariant in the modulus. -/
theorem rayClassIdeleCongruenceSubgroup_antitone
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    n.ideleCongruenceSubgroup ≤
      m.ideleCongruenceSubgroup := by
  rintro a ⟨haInfinite, haFinite⟩
  exact
    ⟨rayClassInfiniteCongruenceSubgroup_antitone
        (K := K) hmn haInfinite,
      rayClassFiniteCongruenceSubgroup_antitone
        (K := K) hmn.1 haFinite⟩

/-- Ray congruence subgroups in the idèle class group are
contravariant in the modulus. -/
theorem rayClassCongruenceSubgroup_antitone
    {m n : RayClass.Modulus K} (hmn : m ≤ n) :
    n.congruenceSubgroup ≤
      m.congruenceSubgroup := by
  unfold RayClass.Modulus.congruenceSubgroup
  apply Subgroup.map_mono
  exact
    sup_le
      ((rayClassIdeleCongruenceSubgroup_antitone
        (K := K) hmn).trans le_sup_left)
      le_sup_right

/-- Once a modulus defines a subgroup, every larger modulus also
defines it. -/
theorem isDefiningModulus_mono
    (H : Subgroup (IdeleClassGroup K))
    {m n : RayClass.Modulus K}
    (hm : IsDefiningModulus H m)
    (hmn : m ≤ n) :
    IsDefiningModulus H n :=
  (rayClassCongruenceSubgroup_antitone
    (K := K) hmn).trans hm

namespace ConductorialSubgroup

/-- The exact narrow finite conductor, interpreted as a full modulus with
positivity at every real place, is a defining modulus. -/
theorem narrowFiniteConductor_isDefiningModulus
    (H : ConductorialSubgroup K) :
    IsDefiningModulus H.1
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) := by
  obtain ⟨m, hm, hfinite⟩ :=
    H.exists_definingModulus_finitePart_eq_narrowFiniteConductor
  apply isDefiningModulus_mono H.1 hm
  exact ⟨hfinite.le, Finset.subset_univ _⟩

/-- The join of the narrow finite conductors defines the intersection of
the two underlying subgroups. -/
theorem inf_narrowFiniteConductor_isDefiningModulus
    (H J : ConductorialSubgroup K) :
    IsDefiningModulus (H.1 ⊓ J.1)
      (RayClass.Modulus.narrowOfFinite
        (H.narrowFiniteConductor ⊔ J.narrowFiniteConductor)) := by
  apply le_inf
  · exact
      isDefiningModulus_mono H.1 H.narrowFiniteConductor_isDefiningModulus
        ⟨le_sup_left, Finset.subset_univ _⟩
  · exact
      isDefiningModulus_mono J.1 J.narrowFiniteConductor_isDefiningModulus
        ⟨le_sup_right, Finset.subset_univ _⟩

/-- The intersection of two conductorial subgroups, with its defining
modulus obtained from the two actual narrow finite conductors. -/
noncomputable def inf
  (H J : ConductorialSubgroup K) :
    ConductorialSubgroup K :=
  ⟨H.1 ⊓ J.1,
    ⟨RayClass.Modulus.narrowOfFinite
        (H.narrowFiniteConductor ⊔ J.narrowFiniteConductor),
      H.inf_narrowFiniteConductor_isDefiningModulus J⟩⟩

/-- The subgroup generated by two conductorial subgroups. -/
noncomputable def sup
  (H J : ConductorialSubgroup K) :
    ConductorialSubgroup K :=
  ⟨H.1 ⊔ J.1,
    ⟨RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor,
      H.narrowFiniteConductor_isDefiningModulus.trans le_sup_left⟩⟩

/-- The narrow finite conductor of an intersection is the pointwise
maximum of the two narrow finite conductors. -/
theorem narrowFiniteConductor_inf
    (H J : ConductorialSubgroup K) :
    (H.inf J).narrowFiniteConductor =
      H.narrowFiniteConductor ⊔ J.narrowFiniteConductor := by
  apply le_antisymm
  · exact
      (H.inf J).narrowFiniteConductor_le
        (H.inf_narrowFiniteConductor_isDefiningModulus J)
  · apply sup_le
    · exact
        (H.inf J).narrowFiniteConductor_antitone H (by
          change H.1 ⊓ J.1 ≤ H.1
          exact inf_le_left)
    · exact
        (H.inf J).narrowFiniteConductor_antitone J (by
          change H.1 ⊓ J.1 ≤ J.1
          exact inf_le_right)

/-- The finite-prime support of the narrow finite conductor of an
intersection is the union of the two conductor supports. -/
theorem narrowFiniteConductor_inf_support
    (H J : ConductorialSubgroup K) :
    (H.inf J).narrowFiniteConductor.support =
      H.narrowFiniteConductor.support ∪
        J.narrowFiniteConductor.support := by
  rw [H.narrowFiniteConductor_inf J, Finsupp.support_sup]

/-- The narrow finite conductor of the subgroup generated by two
conductorial subgroups divides the pointwise minimum of their conductors. -/
theorem narrowFiniteConductor_sup_le_inf
    (H J : ConductorialSubgroup K) :
    (H.sup J).narrowFiniteConductor ≤
      H.narrowFiniteConductor ⊓ J.narrowFiniteConductor := by
  apply le_inf
  · exact
      H.narrowFiniteConductor_antitone (H.sup J) (by
        change H.1 ≤ H.1 ⊔ J.1
        exact le_sup_left)
  · exact
      J.narrowFiniteConductor_antitone (H.sup J) (by
        change J.1 ≤ H.1 ⊔ J.1
        exact le_sup_right)

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorInfinitePart
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Removing one real place from a defining modulus

This file gives the one-place archimedean step toward the full conductor.
Removing the positivity condition at a real place preserves the defining
property exactly when the whole one-place idèle-class image is already
contained in the target subgroup.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- Erasing a selected real place can only decrease a full modulus. -/
theorem eraseRealPlace_le
    (m : RayClass.Modulus K) (v : RayClass.RealPlace K) :
    m.eraseRealPlace v ≤ m :=
  ⟨le_rfl, Finset.erase_subset v m.infinitePart⟩

/-- If a real place is not selected by a modulus, its whole one-place
idèle-class image lies in the corresponding ray congruence subgroup. -/
theorem infinitePlaceIdeleClass_range_le_congruenceSubgroup_of_not_mem
    (m : RayClass.Modulus K) (v : RayClass.RealPlace K)
    (hv : v ∉ m.infinitePart) :
    (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤
      m.congruenceSubgroup := by
  rintro _ ⟨x, rfl⟩
  rw [RayClass.Modulus.congruenceSubgroup]
  refine ⟨IdeleGroup.infinitePlaceIdele v.1 x, ?_, rfl⟩
  apply Subgroup.mem_sup_left
  rw [RayClass.Modulus.mem_ideleCongruenceSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff]
    intro w hw
    have hwv : w ≠ v := by
      intro hwv
      subst w
      exact hv hw
    have hwv' : w.1 ≠ v.1 := by
      intro h
      exact hwv (Subtype.ext h)
    change
      IdeleGroup.infiniteComponent w.1
          (IdeleGroup.infinitePlaceIdele v.1 x) ∈
        RayClass.infinitePositiveSubgroup w.1
    rw [IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne
      v.1 w.1 x hwv']
    exact Subgroup.one_mem _
  · rw [RayClass.mem_finiteCongruenceSubgroup_iff]
    intro w
    change
      IdeleGroup.finiteComponent w
          (IdeleGroup.infinitePlaceIdele v.1 x) ∈
        RayClass.localHigherUnitGroup w (m.finitePart w)
    rw [IdeleGroup.infinitePlaceIdele_finiteComponent]
    exact Subgroup.one_mem _

private theorem eraseRealPlace_isDefiningModulus_of_range_le
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K)
    (hm : IsDefiningModulus H m)
    (v : RayClass.RealPlace K)
    (hvH : (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H) :
    IsDefiningModulus H (m.eraseRealPlace v) := by
  let m' : RayClass.Modulus K := m.eraseRealPlace v
  show IsDefiningModulus H m'
  let q : IdeleGroup K →* IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
  rw [IsDefiningModulus, RayClass.Modulus.congruenceSubgroup,
    Subgroup.map_le_iff_le_comap]
  apply sup_le
  · intro a ha
    have ha' :=
      (RayClass.Modulus.mem_ideleCongruenceSubgroup_iff m' a).1 ha
    let s : IdeleGroup K :=
      IdeleGroup.infinitePlaceIdele v.1
        (IdeleGroup.infiniteComponent v.1 a)
    let b : IdeleGroup K := a * s⁻¹
    have hsH : q s ∈ H := by
      change
        IdeleGroup.infinitePlaceIdeleClass v.1
            (IdeleGroup.infiniteComponent v.1 a) ∈ H
      apply hvH
      exact ⟨IdeleGroup.infiniteComponent v.1 a, rfl⟩
    have hbCong : b ∈ m.ideleCongruenceSubgroup := by
      rw [RayClass.Modulus.mem_ideleCongruenceSubgroup_iff]
      refine ⟨?_, ?_⟩
      · rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff]
        intro w hw
        by_cases hwv : w = v
        · subst w
          change
            IdeleGroup.infiniteComponent v.1 b ∈
              RayClass.infinitePositiveSubgroup v.1
          dsimp only [b]
          rw [map_mul, map_inv]
          dsimp only [s]
          rw [IdeleGroup.infinitePlaceIdele_infiniteComponent_same,
            mul_inv_cancel]
          exact Subgroup.one_mem _
        · have hw' : w ∈ m'.infinitePart := by
            change w ∈ m.infinitePart.erase v
            exact Finset.mem_erase.mpr ⟨hwv, hw⟩
          have haw :=
            (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff
              m' a.1).1 ha'.1 w hw'
          have hwv' : w.1 ≠ v.1 := by
            intro h
            exact hwv (Subtype.ext h)
          change
            IdeleGroup.infiniteComponent w.1 b ∈
              RayClass.infinitePositiveSubgroup w.1
          dsimp only [b]
          rw [map_mul, map_inv]
          dsimp only [s]
          rw [IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne
              v.1 w.1 _ hwv',
            inv_one, mul_one]
          exact haw
      · rw [RayClass.mem_finiteCongruenceSubgroup_iff]
        intro w
        have haw :
            a.2 w ∈ RayClass.localHigherUnitGroup w (m.finitePart w) := by
          simpa [m'] using ha'.2 w
        change
          IdeleGroup.finiteComponent w b ∈
            RayClass.localHigherUnitGroup w (m.finitePart w)
        dsimp only [b]
        rw [map_mul, map_inv]
        dsimp only [s]
        rw [IdeleGroup.infinitePlaceIdele_finiteComponent,
          inv_one, mul_one, IdeleGroup.finiteComponent_apply]
        exact haw
    have hbH : q b ∈ H := by
      apply hm
      rw [RayClass.Modulus.congruenceSubgroup]
      exact ⟨b, Subgroup.mem_sup_left hbCong, rfl⟩
    have hab : a = b * s := by
      dsimp [b]
      group
    change q a ∈ H
    rw [hab, map_mul]
    exact H.mul_mem hbH hsH
  · intro a ha
    change q a ∈ H
    have hqa : q a = 1 :=
      (QuotientGroup.eq_one_iff a).2 ha
    rw [hqa]
    exact H.one_mem

/-- Removing the positivity condition at one real place preserves the
defining-modulus property exactly when the whole one-place idèle-class
image is already contained in the target subgroup. -/
theorem eraseRealPlace_isDefiningModulus_iff
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K)
    (v : RayClass.RealPlace K) :
    IsDefiningModulus H (m.eraseRealPlace v) ↔
      IsDefiningModulus H m ∧
        (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H := by
  constructor
  · intro hm'
    refine ⟨?_, ?_⟩
    · exact
        (RayClass.Modulus.congruenceSubgroup_antitone
          (eraseRealPlace_le m v)).trans hm'
    · exact
        (infinitePlaceIdeleClass_range_le_congruenceSubgroup_of_not_mem
          (m.eraseRealPlace v) v (by simp)).trans hm'
  · rintro ⟨hm, hvH⟩
    exact eraseRealPlace_isDefiningModulus_of_range_le H m hm v hvH

/-- Erasing finitely many real places preserves the defining-modulus
property when every corresponding one-place idèle-class image is contained
in the target subgroup. -/
theorem eraseRealPlaces_isDefiningModulus_of_ranges_le
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K)
    (hm : IsDefiningModulus H m)
    (s : Finset (RayClass.RealPlace K))
    (hs : ∀ v ∈ s,
      (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H) :
    IsDefiningModulus H (m.eraseRealPlaces s) := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty =>
      intro _hs
      simpa only [RayClass.Modulus.eraseRealPlaces_empty] using hm
  | @insert v s _ ih =>
      intro hs
      rw [RayClass.Modulus.eraseRealPlaces_insert]
      exact
        (eraseRealPlace_isDefiningModulus_iff H
          (m.eraseRealPlaces s) v).2
          ⟨ih (fun w hw => hs w (Finset.mem_insert_of_mem hw)),
            hs v (Finset.mem_insert_self v s)⟩

namespace ConductorialSubgroup

/-- The real places whose one-place idèle-class image is not contained in
the target subgroup. -/
noncomputable def fullConductorInfinitePart
    (H : ConductorialSubgroup K) : Finset (RayClass.RealPlace K) :=
  (Finset.univ : Finset (RayClass.RealPlace K)).filter fun v =>
    ¬ (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H.1

/-- Membership in the infinite part of the full conductor is the failure of
the corresponding one-place idèle-class image to lie in the target subgroup. -/
@[simp]
theorem mem_fullConductorInfinitePart_iff
    (H : ConductorialSubgroup K) (v : RayClass.RealPlace K) :
    v ∈ H.fullConductorInfinitePart ↔
      ¬ (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H.1 := by
  simp only [fullConductorInfinitePart, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Every defining modulus contains the infinite part of the full conductor. -/
theorem fullConductorInfinitePart_subset_of_isDefiningModulus
    (H : ConductorialSubgroup K) {m : RayClass.Modulus K}
    (hm : IsDefiningModulus H.1 m) :
    H.fullConductorInfinitePart ⊆ m.infinitePart := by
  intro v hv
  have hvNot := (H.mem_fullConductorInfinitePart_iff v).1 hv
  by_contra hvm
  exact hvNot
    ((infinitePlaceIdeleClass_range_le_congruenceSubgroup_of_not_mem
      m v hvm).trans hm)

/-- The full conductor, with the narrow finite conductor as finite part and
exactly the required real places as infinite part. -/
noncomputable def fullConductor
    (H : ConductorialSubgroup K) : RayClass.Modulus K where
  finitePart := H.narrowFiniteConductor
  infinitePart := H.fullConductorInfinitePart

/-- The full conductor is itself a defining modulus. -/
theorem fullConductor_isDefiningModulus
    (H : ConductorialSubgroup K) :
    IsDefiningModulus H.1 H.fullConductor := by
  obtain ⟨m, hm, hfinite⟩ :=
    H.exists_definingModulus_finitePart_eq_narrowFiniteConductor
  let s : Finset (RayClass.RealPlace K) :=
    m.infinitePart \ H.fullConductorInfinitePart
  have hs : ∀ v ∈ s,
      (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤ H.1 := by
    intro v hv
    have hvNot : v ∉ H.fullConductorInfinitePart :=
      (Finset.mem_sdiff.mp hv).2
    by_contra hvRange
    exact hvNot (H.mem_fullConductorInfinitePart_iff v |>.2 hvRange)
  have hmErase :
      IsDefiningModulus H.1 (m.eraseRealPlaces s) :=
    eraseRealPlaces_isDefiningModulus_of_ranges_le H.1 m hm s hs
  have hsubset : H.fullConductorInfinitePart ⊆ m.infinitePart :=
    H.fullConductorInfinitePart_subset_of_isDefiningModulus hm
  have hmod : m.eraseRealPlaces s = H.fullConductor := by
    apply RayClass.Modulus.ext
    · simpa only [RayClass.Modulus.finitePart_eraseRealPlaces,
        fullConductor] using hfinite
    · simpa only [RayClass.Modulus.infinitePart_eraseRealPlaces,
        fullConductor, s] using
        Finset.sdiff_sdiff_eq_self hsubset
  rw [← hmod]
  exact hmErase

/-- A modulus is defining exactly when it is at least the full conductor. -/
theorem isDefiningModulus_iff_fullConductor_le
    (H : ConductorialSubgroup K) (m : RayClass.Modulus K) :
    IsDefiningModulus H.1 m ↔ H.fullConductor ≤ m := by
  constructor
  · intro hm
    exact
      ⟨H.narrowFiniteConductor_le hm,
        H.fullConductorInfinitePart_subset_of_isDefiningModulus hm⟩
  · intro hm
    exact
      (RayClass.Modulus.congruenceSubgroup_antitone hm).trans
        H.fullConductor_isDefiningModulus

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorRayClassMaximality
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Exact narrow finite conductor ray-class presentations

For a conductorial subgroup `H` of the idèle class group, the ray class
group at its exact narrow finite conductor maps canonically onto `C_K / H`.
This file characterizes injectivity of that map by equality of the two
finite orders and proves uniqueness of subgroups whose exact narrow finite
conductor ray-class presentations are maximal.
-/

open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Fix the canonical commutative structure used to infer normality of
subgroups of the idèle class group in this module. -/
local instance
    conductorRayClassMaximality_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

namespace ConductorialSubgroup

/-- The canonical quotient map from the ray class group at the exact
narrow finite conductor of `H` onto `C_K / H`. -/
noncomputable def narrowFiniteConductorRayClassGroupToQuotient
    (H : ConductorialSubgroup K) :
    RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) →*
      IdeleClassGroup K ⧸ H.1 :=
  QuotientGroup.map
    (RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor))
    H.1
    (MonoidHom.id _)
    (show
      RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ≤
        Subgroup.comap (MonoidHom.id _) H.1 from by
      intro x hx
      change x ∈ H.1
      exact H.narrowFiniteConductor_isDefiningModulus hx)

/-- The exact narrow finite conductor quotient map preserves every
idèle-class representative. -/
@[simp]
theorem narrowFiniteConductorRayClassGroupToQuotient_mk
    (H : ConductorialSubgroup K)
    (c : IdeleClassGroup K) :
    H.narrowFiniteConductorRayClassGroupToQuotient
      (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c) =
      QuotientGroup.mk' H.1 c :=
  rfl

/-- The exact narrow finite conductor ray-class map onto `C_K / H` is
surjective. -/
theorem narrowFiniteConductorRayClassGroupToQuotient_surjective
    (H : ConductorialSubgroup K) :
    Function.Surjective H.narrowFiniteConductorRayClassGroupToQuotient := by
  intro q
  obtain ⟨c, rfl⟩ :=
    QuotientGroup.mk'_surjective H.1 q
  exact
    ⟨QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c,
      rfl⟩

/-- The kernel of the exact narrow finite conductor ray-class map is the
image of `H` modulo the conductor congruence subgroup. -/
theorem narrowFiniteConductorRayClassGroupToQuotient_ker
    (H : ConductorialSubgroup K) :
    MonoidHom.ker H.narrowFiniteConductorRayClassGroupToQuotient =
      Subgroup.map
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
        H.1 := by
  unfold narrowFiniteConductorRayClassGroupToQuotient
  let N :=
    RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)
  let M := H.1
  change
    (QuotientGroup.map N M (MonoidHom.id (IdeleClassGroup K)) _).ker =
      Subgroup.map (QuotientGroup.mk' N) M
  simpa only [Subgroup.comap_id] using
    (QuotientGroup.ker_map (N := N) M
      (MonoidHom.id (IdeleClassGroup K))
      (show N ≤ Subgroup.comap (MonoidHom.id (IdeleClassGroup K)) M from
        fun _ hx => H.narrowFiniteConductor_isDefiningModulus hx))

/-- Quotienting the exact narrow finite conductor ray class group by the
image of `H` recovers `C_K / H`. -/
noncomputable def
    narrowFiniteConductorRayClassSubgroupQuotientEquivIdeleClassQuotient
    (H : ConductorialSubgroup K) :
    (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
          H.1) ≃*
      IdeleClassGroup K ⧸ H.1 :=
  (QuotientGroup.quotientMulEquivOfEq
      H.narrowFiniteConductorRayClassGroupToQuotient_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      H.narrowFiniteConductorRayClassGroupToQuotient
      H.narrowFiniteConductorRayClassGroupToQuotient_surjective)

/-- The exact narrow finite conductor ray class number factors as the
order of the image of `H` modulo conductor congruence times the order of
`C_K / H`. -/
theorem
    narrowFiniteConductorRayClassGroup_card_eq_subgroupImage_card_mul_quotient_card
    (H : ConductorialSubgroup K) :
    Nat.card (RayClass.RayClassGroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
      Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
            H.1) *
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
  let f := H.narrowFiniteConductorRayClassGroupToQuotient
  have hf : Function.Surjective f :=
    H.narrowFiniteConductorRayClassGroupToQuotient_surjective
  calc
    Nat.card (RayClass.RayClassGroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (MonoidHom.ker f) *
          (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) * Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]
    _ =
        Nat.card
            (Subgroup.map
              (QuotientGroup.mk'
                (RayClass.Modulus.congruenceSubgroup
                  (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)))
              H.1) *
          Nat.card (IdeleClassGroup K ⧸ H.1) := by
      rw [H.narrowFiniteConductorRayClassGroupToQuotient_ker]

/-- The order of `C_K / H` divides the ray class number at the exact
narrow finite conductor of `H`. -/
theorem ideleClassQuotient_card_dvd_narrowFiniteConductorRayClassGroup_card
    (H : ConductorialSubgroup K) :
      Nat.card (IdeleClassGroup K ⧸ H.1) ∣
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) := by
  simpa only [Subgroup.index_eq_card] using
    Subgroup.index_dvd_of_le H.narrowFiniteConductor_isDefiningModulus

/-- The exact narrow finite conductor ray-class map is injective exactly
when its finite source and target have the same order. -/
theorem narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq
    (H : ConductorialSubgroup K) :
    Function.Injective H.narrowFiniteConductorRayClassGroupToQuotient ↔
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
  let f := H.narrowFiniteConductorRayClassGroupToQuotient
  have hfSurjective : Function.Surjective f :=
    H.narrowFiniteConductorRayClassGroupToQuotient_surjective
  constructor
  · intro hfInjective
    exact
      Nat.card_congr
        (Equiv.ofBijective f
          ⟨hfInjective, hfSurjective⟩)
  · intro hcard
    exact
      (hfSurjective.bijective_of_nat_card_le hcard.le).1

/-- When the exact narrow finite conductor ray class group and `C_K / H`
have the same order, the canonical quotient map is a multiplicative
equivalence. -/
noncomputable def narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1)) :
    RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ≃*
      IdeleClassGroup K ⧸ H.1 :=
  MulEquiv.ofBijective
    H.narrowFiniteConductorRayClassGroupToQuotient
    ⟨H.narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq.2
        hcard,
      H.narrowFiniteConductorRayClassGroupToQuotient_surjective⟩

/-- The maximal exact narrow finite conductor equivalence preserves every
idèle-class representative. -/
@[simp]
theorem narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq_mk
    (H : ConductorialSubgroup K)
    (hcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (c : IdeleClassGroup K) :
    H.narrowFiniteConductorRayClassGroupEquivQuotientOfCardEq
        hcard
      (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c) =
      QuotientGroup.mk' H.1 c :=
  rfl

/-- A conductorial subgroup is exactly the congruence subgroup at its
narrow finite conductor precisely when its quotient has the full exact
narrow finite conductor ray class number. -/
theorem
    subgroup_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_quotient_card
    (H : ConductorialSubgroup K) :
    H.1 = RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) ↔
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1) := by
  constructor
  · intro hH
    calc
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)).index :=
        (Subgroup.index_eq_card _).symm
      _ = H.1.index := by
        rw [← hH]
      _ = Nat.card (IdeleClassGroup K ⧸ H.1) :=
        Subgroup.index_eq_card H.1
  · intro hcard
    let f := H.narrowFiniteConductorRayClassGroupToQuotient
    have hfInjective : Function.Injective f :=
      H.narrowFiniteConductorRayClassGroupToQuotient_injective_iff_card_eq.2
        hcard
    apply le_antisymm
    · intro c hc
      have hfc :
          f
              (QuotientGroup.mk'
                (RayClass.Modulus.congruenceSubgroup
                  (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c) =
            1 := by
        change QuotientGroup.mk' H.1 c = 1
        exact (QuotientGroup.eq_one_iff _).2 hc
      have hcOne :
          QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) c =
            1 :=
        hfInjective (hfc.trans (map_one f).symm)
      exact (QuotientGroup.eq_one_iff _).1 hcOne
    · exact H.narrowFiniteConductor_isDefiningModulus

/-- Conductorial subgroups with the same exact narrow finite conductor
and maximal exact-conductor ray-class presentations have equal underlying
subgroups. -/
theorem
    subgroups_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_quotient_cards
    (H J : ConductorialSubgroup K)
    (hconductor : H.narrowFiniteConductor = J.narrowFiniteConductor)
    (hHcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (hJcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ J.1)) :
    H.1 = J.1 := by
  calc
    H.1 = RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor) :=
      H.subgroup_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_quotient_card.2
        hHcard
    _ = RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor) :=
      congrArg
        (fun f => RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite f))
        hconductor
    _ = J.1 :=
      (J.subgroup_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_quotient_card.2
        hJcard).symm

/-- The quotients by two maximal exact narrow finite conductor subgroups
with the same conductor are canonically equivalent. -/
def ideleClassQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqQuotientCards
    (H J : ConductorialSubgroup K)
    (hconductor : H.narrowFiniteConductor = J.narrowFiniteConductor)
    (hHcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (hJcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ J.1)) :
    (IdeleClassGroup K ⧸ H.1) ≃*
      (IdeleClassGroup K ⧸ J.1) :=
  QuotientGroup.quotientMulEquivOfEq
    (H.subgroups_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_quotient_cards
      J hconductor hHcard hJcard)

/-- The canonical equivalence between maximal exact narrow finite
conductor quotients preserves every idèle-class representative. -/
@[simp]
theorem
    ideleClassQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqQuotientCards_mk
    (H J : ConductorialSubgroup K)
    (hconductor : H.narrowFiniteConductor = J.narrowFiniteConductor)
    (hHcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite H.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ H.1))
    (hJcard :
      Nat.card (RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite J.narrowFiniteConductor)) =
        Nat.card (IdeleClassGroup K ⧸ J.1))
    (c : IdeleClassGroup K) :
    H.ideleClassQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqQuotientCards
        J hconductor hHcard hJcard
        (QuotientGroup.mk' H.1 c) =
      QuotientGroup.mk' J.1 c :=
  rfl

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The big Hilbert class field

The big Hilbert class field is the ray class field of modulus one (the
zero finite modulus in the exponent-valued representation).  This file
identifies its defining norm quotient with the narrow class group.  The
maximal-unramified field statement follows from this input together with
the narrow finite conductor/ramification criterion.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The norm subgroup defining the big Hilbert class field. -/
def bigHilbertClassFieldNormSubgroup :
    Subgroup (IdeleClassGroup K) :=
  (RayClass.Modulus.narrowOfFinite
    (0 : RayClass.FiniteModulus K)).congruenceSubgroup

instance bigHilbertClassFieldNormSubgroup_normal :
    (bigHilbertClassFieldNormSubgroup (K := K)).Normal := by
  let : IsMulCommutative (IdeleClassGroup K) :=
    IsMulCommutative.of_comm (fun a b => mul_comm a b)
  exact Subgroup.normal_of_isMulCommutative _

/-- The norm subgroup defining the big Hilbert class field is closed. -/
theorem bigHilbertClassFieldNormSubgroup_isClosed :
    IsClosed
      ((bigHilbertClassFieldNormSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) :=
  RayClass.isClosed_congruenceSubgroup
    (RayClass.Modulus.narrowOfFinite
      (0 : RayClass.FiniteModulus K))

/-- The reciprocity quotient for the big Hilbert class field is the narrow
ideal class group. -/
def bigHilbertClassFieldQuotientEquivNarrowClassGroup :
    IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K) ≃*
      RayClass.NarrowClassGroup K :=
  RayClass.rayClassGroupNarrowZeroEquivNarrowClassGroup

/-- The narrow modulus with zero finite part is a defining modulus for the
big-Hilbert norm subgroup. -/
theorem bigHilbertClassFieldNormSubgroup_isDefiningModulus :
    IsDefiningModulus
      (bigHilbertClassFieldNormSubgroup (K := K))
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus K)) := by
  exact le_rfl

/-- The conductorial subgroup supplied by the intrinsic big-Hilbert norm
subgroup and its narrow zero-finite defining modulus. -/
noncomputable def bigHilbertClassFieldConductorialSubgroup :
    ConductorialSubgroup K :=
  ⟨bigHilbertClassFieldNormSubgroup (K := K),
    ⟨RayClass.Modulus.narrowOfFinite (0 : RayClass.FiniteModulus K),
      bigHilbertClassFieldNormSubgroup_isDefiningModulus (K := K)⟩⟩

/-- Among conductorial idèle-class subgroups, containing the big-Hilbert
norm subgroup is equivalent to having narrow finite conductor zero. -/
theorem
    bigHilbertClassFieldNormSubgroup_le_iff_narrowFiniteConductor_eq_zero
    (H : ConductorialSubgroup K) :
    bigHilbertClassFieldNormSubgroup (K := K) ≤ H.1 ↔
      H.narrowFiniteConductor = 0 := by
  constructor
  · intro hH
    have hdef :
        IsDefiningModulus H.1
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)) := by
      simpa only [IsDefiningModulus,
        bigHilbertClassFieldNormSubgroup] using hH
    apply le_antisymm
    · exact H.narrowFiniteConductor_le hdef
    · exact bot_le
  · intro hconductor
    have hdef := H.narrowFiniteConductor_isDefiningModulus
    rw [hconductor] at hdef
    simpa only [IsDefiningModulus,
      bigHilbertClassFieldNormSubgroup] using hdef

/-- The narrow finite conductor of the big-Hilbert norm subgroup is zero. -/
@[simp]
theorem bigHilbertClassField_narrowFiniteConductor :
    (bigHilbertClassFieldConductorialSubgroup
      (K := K)).narrowFiniteConductor = 0 := by
  apply le_antisymm
  · exact
      (bigHilbertClassFieldConductorialSubgroup
        (K := K)).narrowFiniteConductor_le
        (bigHilbertClassFieldNormSubgroup_isDefiningModulus (K := K))
  · exact bot_le

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassField
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The small Hilbert class field

The small Hilbert class field corresponds to the image in the idele class
group of the ideles integral at every finite place.  Its reciprocity
quotient is canonically the ordinary ideal class group; consequently its
order is the class number.
-/

open scoped NumberField IsMulCommutative

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Fix the canonical commutative idèle-class structure used by the Hilbert
class-field quotients in this module. -/
local instance smallHilbertClassFieldIdeleClassGroupIsMulCommutative
    {F : Type*} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The norm subgroup defining the small Hilbert class field.  The
principal subgroup is included before passing to the idele class group so
that the third-isomorphism equivalence applies literally. -/
def smallHilbertClassFieldNormSubgroup :
    Subgroup (IdeleClassGroup K) :=
  Subgroup.map
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))
    (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
      IdeleGroup.principalSubgroup K)

/-- The quotient by the small-Hilbert norm subgroup is the ordinary ideal
class group. -/
def smallHilbertClassFieldQuotientEquivClassGroup :
    IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K) ≃*
      ClassGroup (𝓞 K) :=
  (QuotientGroup.quotientQuotientEquivQuotient
      (IdeleGroup.principalSubgroup K)
      (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
        IdeleGroup.principalSubgroup K)
      le_sup_right).trans
    (IdeleGroup.quotientIntegralSupPrincipalEquiv (K := K))

/-- The small-Hilbert norm subgroup is open. -/
theorem smallHilbertClassFieldNormSubgroup_isOpen :
    IsOpen
      ((smallHilbertClassFieldNormSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) := by
  have hzero :
      (0 : RayClass.Modulus K).ideleCongruenceSubgroup ≤
        IdeleGroup.integralAtFinitePlaces (K := K) :=
    by
      intro a ha
      change a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)
      rw [← RayClass.finiteCongruenceSubgroup_zero (K := K)]
      exact ha.2
  have hden :
      (0 : RayClass.Modulus K).ideleCongruenceSubgroup ≤
        IdeleGroup.integralAtFinitePlaces (K := K) ⊔
          IdeleGroup.principalSubgroup K :=
    hzero.trans le_sup_left
  have hopen :
      IsOpen
        (((IdeleGroup.integralAtFinitePlaces (K := K) ⊔
          IdeleGroup.principalSubgroup K) :
          Subgroup (IdeleGroup K)) :
          Set (IdeleGroup K)) :=
    Subgroup.isOpen_mono hden
      (RayClass.isOpen_ideleCongruenceSubgroup 0)
  rw [smallHilbertClassFieldNormSubgroup, Subgroup.coe_map]
  exact QuotientGroup.isOpenMap_coe _ hopen

/-- The small-Hilbert norm subgroup is closed. -/
theorem smallHilbertClassFieldNormSubgroup_isClosed :
    IsClosed
      ((smallHilbertClassFieldNormSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) :=
  (smallHilbertClassFieldNormSubgroup (K := K)).isClosed_of_isOpen
    smallHilbertClassFieldNormSubgroup_isOpen

/-- The small-Hilbert norm subgroup has finite index. -/
instance smallHilbertClassFieldNormSubgroupFiniteIndex :
    (smallHilbertClassFieldNormSubgroup (K := K)).FiniteIndex := by
  let : Finite
      (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) :=
    Finite.of_equiv (ClassGroup (𝓞 K))
      (smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The order of the small-Hilbert reciprocity quotient is the class
number of `K`. -/
theorem smallHilbertClassFieldQuotient_card_eq_classNumber :
    Nat.card
        (IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) =
      NumberField.classNumber K := by
  rw [NumberField.classNumber]
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    (smallHilbertClassFieldQuotientEquivClassGroup (K := K)).toEquiv

/-- The big-Hilbert norm subgroup is contained in the small-Hilbert
norm subgroup.  Under class-field duality this is the inclusion of the
small Hilbert class field into the big Hilbert class field. -/
theorem
    bigHilbertClassFieldNormSubgroup_le_smallHilbertClassFieldNormSubgroup :
    bigHilbertClassFieldNormSubgroup (K := K) ≤
      smallHilbertClassFieldNormSubgroup (K := K) := by
  rw [bigHilbertClassFieldNormSubgroup,
    RayClass.Modulus.congruenceSubgroup,
    smallHilbertClassFieldNormSubgroup]
  apply Subgroup.map_mono
  exact sup_le
    ((RayClass.narrowIdeleCongruenceSubgroup_zero_le_integral
      (K := K)).trans le_sup_left)
    le_sup_right

/-- Modulus zero is a defining modulus for the small-Hilbert norm
subgroup. -/
theorem smallHilbertClassFieldNormSubgroup_isDefiningModulus :
    IsDefiningModulus
      (smallHilbertClassFieldNormSubgroup (K := K))
      (0 : RayClass.Modulus K) := by
  have hzero :
      (0 : RayClass.Modulus K).ideleCongruenceSubgroup ≤
        IdeleGroup.integralAtFinitePlaces (K := K) := by
    intro a ha
    change a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)
    rw [← RayClass.finiteCongruenceSubgroup_zero (K := K)]
    exact ha.2
  rw [IsDefiningModulus,
    RayClass.Modulus.congruenceSubgroup,
    smallHilbertClassFieldNormSubgroup]
  exact Subgroup.map_mono (sup_le (hzero.trans le_sup_left) le_sup_right)

/-- The conductorial subgroup supplied by the intrinsic small-Hilbert norm
subgroup and its zero defining modulus. -/
noncomputable def smallHilbertClassFieldConductorialSubgroup :
    ConductorialSubgroup K :=
  ⟨smallHilbertClassFieldNormSubgroup (K := K),
    ⟨0, smallHilbertClassFieldNormSubgroup_isDefiningModulus (K := K)⟩⟩

/-- The canonical quotient transition from the big-Hilbert reciprocity
quotient onto the small-Hilbert reciprocity quotient. -/
noncomputable def
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient :
    (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) →*
      (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) :=
  QuotientGroup.map
    (bigHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup (K := K))
    (MonoidHom.id _)
    (show
      bigHilbertClassFieldNormSubgroup (K := K) ≤
        Subgroup.comap (MonoidHom.id _)
          (smallHilbertClassFieldNormSubgroup (K := K)) from by
      intro x hx
      change x ∈ smallHilbertClassFieldNormSubgroup (K := K)
      exact
        bigHilbertClassFieldNormSubgroup_le_smallHilbertClassFieldNormSubgroup
          (K := K) hx)

/-- The big-to-small Hilbert quotient transition sends the class of an
idele class to the same class modulo the larger norm subgroup. -/
@[simp]
theorem bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_mk
    (x : IdeleClassGroup K) :
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) x) =
      QuotientGroup.mk'
        (smallHilbertClassFieldNormSubgroup (K := K)) x :=
  rfl

/-- The canonical transition from the big-Hilbert quotient to the
small-Hilbert quotient is surjective. -/
theorem
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_surjective :
    Function.Surjective
      (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
        (K := K)) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (smallHilbertClassFieldNormSubgroup (K := K)) q
  exact
    ⟨QuotientGroup.mk'
        (bigHilbertClassFieldNormSubgroup (K := K)) x, rfl⟩

/-- The kernel of the canonical big-to-small Hilbert quotient transition
is the image of the small-Hilbert norm subgroup modulo the big-Hilbert
norm subgroup. -/
theorem
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_ker :
    MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) =
      Subgroup.map
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)))
        (smallHilbertClassFieldNormSubgroup (K := K)) := by
  unfold bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
  rw [QuotientGroup.ker_map, Subgroup.comap_id]

/-- The order of the small-Hilbert reciprocity quotient divides the
order of the big-Hilbert reciprocity quotient. -/
theorem smallHilbertClassFieldQuotient_card_dvd_bigHilbertClassFieldQuotient_card :
    Nat.card
        (IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) ∣
      Nat.card
        (IdeleClassGroup K ⧸
          bigHilbertClassFieldNormSubgroup (K := K)) := by
  simpa only [Subgroup.index_eq_card] using
    Subgroup.index_dvd_of_le
      (bigHilbertClassFieldNormSubgroup_le_smallHilbertClassFieldNormSubgroup
        (K := K))

/-- The class number divides the order of the narrow class group. -/
theorem classNumber_dvd_narrowClassGroup_card :
    NumberField.classNumber K ∣
      Nat.card (RayClass.NarrowClassGroup K) := by
  calc
    NumberField.classNumber K =
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) :=
      (smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)).symm
    _ ∣
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      smallHilbertClassFieldQuotient_card_dvd_bigHilbertClassFieldQuotient_card
        (K := K)
    _ = Nat.card (RayClass.NarrowClassGroup K) :=
      Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv

/-- The kernel of the big-to-small Hilbert quotient transition measures
the exact difference between the narrow and ordinary class numbers. -/
theorem narrowClassGroup_card_eq_bigToSmallKernel_card_mul_classNumber :
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card
          (MonoidHom.ker
            (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
              (K := K))) *
        NumberField.classNumber K := by
  let f :=
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
      (K := K)
  change
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card (MonoidHom.ker f) *
        NumberField.classNumber K
  have hf : Function.Surjective f :=
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_surjective
      (K := K)
  calc
    Nat.card (RayClass.NarrowClassGroup K) =
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      (Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv).symm
    _ = Nat.card (MonoidHom.ker f) *
        (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]
    _ = Nat.card (MonoidHom.ker f) *
        NumberField.classNumber K := by
      rw [smallHilbertClassFieldQuotient_card_eq_classNumber]

/-- The exact difference between the narrow and ordinary class numbers
is the order of the image of the small-Hilbert norm subgroup in the
big-Hilbert reciprocity quotient. -/
theorem
    narrowClassGroup_card_eq_smallHilbertNormImage_card_mul_classNumber :
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup (K := K)))
            (smallHilbertClassFieldNormSubgroup (K := K))) *
        NumberField.classNumber K := by
  rw [narrowClassGroup_card_eq_bigToSmallKernel_card_mul_classNumber,
    bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_ker]

/-- The narrow finite conductor of the small-Hilbert norm subgroup is zero. -/
@[simp]
theorem smallHilbertClassField_narrowFiniteConductor :
    (smallHilbertClassFieldConductorialSubgroup
      (K := K)).narrowFiniteConductor = 0 := by
  apply le_antisymm
  · exact
      (smallHilbertClassFieldConductorialSubgroup
        (K := K)).narrowFiniteConductor_le
        (smallHilbertClassFieldNormSubgroup_isDefiningModulus (K := K))
  · exact bot_le

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassFieldNaturality
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Naturality of the big Hilbert class field

An equivalence of number fields preserves both finite integrality and
positivity at the real infinite places.  Consequently the actual
idele-class transport carries the big-Hilbert norm subgroup exactly onto
the corresponding subgroup of the target field.  This gives canonical
transport on the big-Hilbert reciprocity quotient and on the narrow class
group, with formulas on genuine idele representatives.
-/

open scoped NumberField NumberField.LiesOver Classical TensorProduct

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M]

private theorem bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk_aux
    (a : IdeleGroup K) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K))
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a :=
  rfl

 noncomputable def infinitePlaceCompletionCongrHom
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M) :
    (W.comap e.toRingHom).Completion →+*
      W.Completion := by
  letI : Algebra K M :=
    e.toRingHom.toAlgebra
  let v :=
    W.comap e.toRingHom
  letI : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  exact
    AbsoluteValue.Completion.map v.1 W.1

private theorem infinitePlaceCompletionCongrHom_algebraMap
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M)
    (x : K) :
    infinitePlaceCompletionCongrHom e W
        (algebraMap K (W.comap e.toRingHom).Completion x) =
      algebraMap M W.Completion (e x) := by
  let : Algebra K M :=
    e.toRingHom.toAlgebra
  let v : InfinitePlace K :=
    W.comap e.toRingHom
  let : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  change
    AbsoluteValue.Completion.map v.1 W.1
        (algebraMap K v.Completion x) =
      algebraMap M W.Completion
        (algebraMap K M x)
  rw [AbsoluteValue.Completion.algebraMap_def v.1, AbsoluteValue.Completion.map_coe,
    AbsoluteValue.Completion.algebraMap_def W.1]
  simp only [WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]
  rfl

private theorem
    relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr_infiniteComponent_tmul
    (e : K ≃ₐ[ℚ] M)
    (b : NumberField.AdeleRing (𝓞 ℚ) ℚ)
    (x : K)
    (W : InfinitePlace M) :
    (relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M) (b ⊗ₜ[ℚ] e x)).1 W =
      infinitePlaceCompletionCongrHom e W
        ((relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) (b ⊗ₜ[ℚ] x)).1
            (W.comap e.toRingHom)) := by
  let : Algebra K M :=
    e.toRingHom.toAlgebra
  let v : InfinitePlace K :=
    W.comap e.toRingHom
  let : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  change
    (relativeAdeleBaseChangeRingEquiv
        (K := ℚ) (L := M) (b ⊗ₜ[ℚ] e x)).1 W =
      AbsoluteValue.Completion.map v.1 W.1
        ((relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) (b ⊗ₜ[ℚ] x)).1 v)
  let qv :=
    infinitePlaceBelow (K := ℚ) v
  let qW :=
    infinitePlaceBelow (K := ℚ) W
  have hW :
      infinitePlaceBelow (K := K) W = v :=
    rfl
  have hq : qv = qW := by
    dsimp only [qv, qW]
    rw [← hW]
    exact
      infinitePlaceBelow_infinitePlaceBelow
        (K := ℚ) (M := K) (L := M) W
  let : v.1.LiesOver qv.1 :=
    ⟨rfl⟩
  let : W.1.LiesOver qW.1 :=
    ⟨rfl⟩
  let : W.1.LiesOver qv.1 :=
    ⟨congrArg (fun q : InfinitePlace ℚ => q.1) hq.symm⟩
  have hxMap :
      AbsoluteValue.Completion.map v.1 W.1
          (algebraMap K v.Completion x) =
        algebraMap M W.Completion (e x) := by
    simpa only [infinitePlaceCompletionCongrHom] using
      infinitePlaceCompletionCongrHom_algebraMap e W x
  have hcomponent
      (qv' : InfinitePlace ℚ)
      (h : qv' = qW)
      [v.1.LiesOver qv'.1] :
      AbsoluteValue.Completion.map qW.1 W.1 (b.1 qW) *
          algebraMap M W.Completion (e x) =
        AbsoluteValue.Completion.map v.1 W.1
            (AbsoluteValue.Completion.map qv'.1 v.1 (b.1 qv') *
              algebraMap K v.Completion x) := by
    subst qv'
    have hcomp :
        AbsoluteValue.Completion.map v.1 W.1
            (AbsoluteValue.Completion.map qW.1 v.1 (b.1 qW)) =
          AbsoluteValue.Completion.map qW.1 W.1 (b.1 qW) := by
      convert
        (infinitePlaceCompletionMap_comp_apply
          (K := ℚ) (M := K) (L := M) W (b.1 qW)) using 1
      rfl
    rw [map_mul, hcomp, hxMap]
  rw [relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul,
    relativeAdeleBaseChangeRingEquiv_infiniteComponent_tmul]
  exact hcomponent qv hq

private theorem adeleCongr_infiniteComponent
    (e : K ≃ₐ[ℚ] M)
    (a : NumberField.AdeleRing (𝓞 K) K)
    (W : InfinitePlace M) :
    (adeleCongr e a).1 W =
      infinitePlaceCompletionCongrHom e W
        (a.1 (W.comap e.toRingHom)) := by
  let v : InfinitePlace K :=
    W.comap e.toRingHom
  let componentK :=
    (infiniteAdeleComponentAlgHom v).toAddMonoidHom
  let componentM :=
    (infiniteAdeleComponentAlgHom W).toAddMonoidHom
  change
    componentM (adeleCongr e a) =
      infinitePlaceCompletionCongrHom e W (componentK a)
  let z :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).symm a
  have ha :
      relativeAdeleBaseChangeRingEquiv
          (K := ℚ) (L := K) z = a :=
    (relativeAdeleBaseChangeRingEquiv
      (K := ℚ) (L := K)).apply_symm_apply a
  have htransport :
      componentM
          (relativeAdeleBaseChangeRingEquiv
            (K := ℚ) (L := M)
            (relativeAdeleCongr (K := ℚ) e z)) =
        componentM
          (adeleCongr e
            (relativeAdeleBaseChangeRingEquiv
              (K := ℚ) (L := K) z)) :=
    congrArg componentM
      (relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr e z)
  rw [← ha, ← htransport]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simpa only [map_add, Prod.fst_add, Pi.add_apply] using
        congrArg₂ (· + ·) hx hy
  | tmul b x =>
      exact
        relativeAdeleBaseChangeRingEquiv_relativeAdeleCongr_infiniteComponent_tmul
          e b x W

private theorem ideleCongr_infiniteComponent
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K)
    (W : InfinitePlace M) :
    IdeleGroup.infiniteComponent W (ideleCongr e a) =
      Units.map
        (infinitePlaceCompletionCongrHom e W).toMonoidHom
        (IdeleGroup.infiniteComponent
          (W.comap e.toRingHom) a) := by
  apply Units.ext
  exact
    adeleCongr_infiniteComponent e
      (((IdeleGroup.equivAdeleRingUnits
        (K := K) a :
          (NumberField.AdeleRing (𝓞 K) K)ˣ) :
        NumberField.AdeleRing (𝓞 K) K)) W

private theorem
    infinitePlaceCompletionCongrHom_extensionEmbeddingOfIsReal
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M)
    (hW : W.IsReal)
    (x : (W.comap e.toRingHom).Completion) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hW
        (infinitePlaceCompletionCongrHom e W x) =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal
        (hW.comap e.toRingHom) x := by
  let : Algebra K M :=
    e.toRingHom.toAlgebra
  let v :=
    W.comap e.toRingHom
  let : W.1.LiesOver v.1 :=
    ⟨rfl⟩
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding W)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      W (hW.comap e.toRingHom)
  have hComplex :
      InfinitePlace.Completion.extensionEmbedding W
          (AbsoluteValue.Completion.map v.1 W.1 x) =
        InfinitePlace.Completion.extensionEmbedding v x := by
    rw [← AbsoluteValue.Completion.algebraMap_apply_of_liesOver]
    exact
      InfinitePlace.Completion.liesOver_extensionEmbedding_apply
        (v := v) (w := W) (φ := InfinitePlace.Completion.extensionEmbedding W) (x := x)
  apply Complex.ofReal_injective
  simpa only [
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply,
    infinitePlaceCompletionCongrHom] using hComplex

private theorem
    infinitePlaceCompletionCongrHom_mem_infinitePositiveSubgroup_iff
    (e : K ≃ₐ[ℚ] M)
    (W : InfinitePlace M)
    (x : (W.comap e.toRingHom).Completionˣ) :
    Units.map
          (infinitePlaceCompletionCongrHom e W).toMonoidHom x ∈
        RayClass.infinitePositiveSubgroup W ↔
      x ∈
        RayClass.infinitePositiveSubgroup
          (W.comap e.toRingHom) := by
  rw [RayClass.mem_infinitePositiveSubgroup_iff,
    RayClass.mem_infinitePositiveSubgroup_iff]
  constructor
  · intro h hv
    have hW :
        W.IsReal :=
      (InfinitePlace.isReal_comap_iff
        e.toRingEquiv).1 hv
    have hpos :=
      h hW
    change
      0 <
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hW
          (infinitePlaceCompletionCongrHom e W
            (x : (W.comap e.toRingHom).Completion)) at hpos
    rw [
      infinitePlaceCompletionCongrHom_extensionEmbeddingOfIsReal
        e W hW] at hpos
    simpa only using hpos
  · intro h hW
    have hv :
        (W.comap e.toRingHom).IsReal :=
      hW.comap e.toRingHom
    have hpos :=
      h hv
    change
      0 <
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hW
          (infinitePlaceCompletionCongrHom e W
            (x : (W.comap e.toRingHom).Completion))
    rw [
      infinitePlaceCompletionCongrHom_extensionEmbeddingOfIsReal
        e W hW]
    simpa only using hpos

private theorem ideleCongr_mem_infiniteCongruenceSubgroup_iff
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    (ideleCongr e a).1 ∈
        RayClass.narrowInfiniteCongruenceSubgroup (K := M) ↔
      a.1 ∈
        RayClass.narrowInfiniteCongruenceSubgroup (K := K) := by
  rw [RayClass.mem_narrowInfiniteCongruenceSubgroup_iff,
    RayClass.mem_narrowInfiniteCongruenceSubgroup_iff]
  constructor
  · intro h v
    let W : InfinitePlace M :=
      v.comap e.symm.toRingHom
    have hcomap :
        W.comap e.toRingHom = v := by
      change
        (v.comap e.symm.toRingHom).comap e.toRingHom = v
      rw [← InfinitePlace.comap_comp]
      convert InfinitePlace.comap_id v using 1
      ext x
      change v.1 (e.symm (e x)) = v.1 x
      exact congrArg v.1 (e.symm_apply_apply x)
    have hW :
        IdeleGroup.infiniteComponent W (ideleCongr e a) ∈
          RayClass.infinitePositiveSubgroup W := by
      simpa only [IdeleGroup.infiniteComponent_apply] using h W
    rw [ideleCongr_infiniteComponent] at hW
    have hv :=
      (infinitePlaceCompletionCongrHom_mem_infinitePositiveSubgroup_iff
        e W
        (IdeleGroup.infiniteComponent
          (W.comap e.toRingHom) a)).1 hW
    rw [hcomap] at hv
    simpa only [IdeleGroup.infiniteComponent_apply] using hv
  · intro h W
    have hW :
        IdeleGroup.infiniteComponent W (ideleCongr e a) ∈
          RayClass.infinitePositiveSubgroup W := by
      rw [ideleCongr_infiniteComponent]
      apply
        (infinitePlaceCompletionCongrHom_mem_infinitePositiveSubgroup_iff
          e W
          (IdeleGroup.infiniteComponent
            (W.comap e.toRingHom) a)).2
      simpa only [IdeleGroup.infiniteComponent_apply] using
        h (W.comap e.toRingHom)
    simpa only [IdeleGroup.infiniteComponent_apply] using hW

private theorem ideleCongr_mem_ideleCongruenceSubgroup_zero_iff
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    ideleCongr e a ∈
        (RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup ↔
      a ∈
        (RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup := by
  have hfinite :=
    ideleCongr_mem_integralAtFinitePlaces_iff e a
  change
    (ideleCongr e a).2 ∈
          FiniteIdeleGroup.integralSubgroup (K := M) ↔
      a.2 ∈
        FiniteIdeleGroup.integralSubgroup (K := K) at hfinite
  have hfiniteZero :
      (ideleCongr e a).2 ∈
            RayClass.finiteCongruenceSubgroup
              (0 : RayClass.FiniteModulus M) ↔
        a.2 ∈
          RayClass.finiteCongruenceSubgroup
            (0 : RayClass.FiniteModulus K) := by
    simpa only [RayClass.finiteCongruenceSubgroup_zero] using
      hfinite
  rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite,
    RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite]
  exact
    and_congr
      (ideleCongr_mem_infiniteCongruenceSubgroup_iff e a)
      hfiniteZero

private theorem ideleCongruenceSubgroup_zero_map_ideleCongr
    (e : K ≃ₐ[ℚ] M) :
    ((RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup).map
          (ideleCongr e).toMonoidHom =
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact
      (ideleCongr_mem_ideleCongruenceSubgroup_zero_iff
        e a).2 ha
  · intro hb
    let a : IdeleGroup K :=
      (ideleCongr e).symm b
    refine ⟨a, ?_, ?_⟩
    · apply
        (ideleCongr_mem_ideleCongruenceSubgroup_zero_iff
          e a).1
      simpa only [a, (ideleCongr e).apply_symm_apply] using hb
    · exact
        (ideleCongr e).apply_symm_apply b

private theorem narrowDenominator_map_ideleCongr
    (e : K ≃ₐ[ℚ] M) :
    (RayClass.narrowDenominator (K := K)).map
        (ideleCongr e).toMonoidHom =
      RayClass.narrowDenominator (K := M) := by
  rw [RayClass.narrowDenominator,
    RayClass.narrowDenominator,
    Subgroup.map_sup,
    ideleCongruenceSubgroup_zero_map_ideleCongr]
  apply congrArg
    (fun H =>
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup ⊔ H)
  change
    (IdeleGroup.principalSubgroup K).map
        (ideleCongr e) =
      IdeleGroup.principalSubgroup M
  exact idelePrincipalSubgroup_map_congr e

/-- Transport of actual idele classes along a number-field equivalence
carries the big-Hilbert norm subgroup exactly onto the big-Hilbert norm
subgroup of the target field. -/
theorem bigHilbertClassFieldNormSubgroup_map_ideleClassCongr
    (e : K ≃ₐ[ℚ] M) :
    (bigHilbertClassFieldNormSubgroup (K := K)).map
        (ideleClassCongr e).toMonoidHom =
      bigHilbertClassFieldNormSubgroup (K := M) := by
  have hcomp :
      (ideleClassCongr e).toMonoidHom.comp
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)) =
        (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup M)).comp
          (ideleCongr e).toMonoidHom := by
    ext a
    exact ideleClassCongr_mk e a
  rw [bigHilbertClassFieldNormSubgroup,
    bigHilbertClassFieldNormSubgroup,
    RayClass.Modulus.congruenceSubgroup,
    RayClass.Modulus.congruenceSubgroup,
    Subgroup.map_map, hcomp,
    ← Subgroup.map_map]
  rw [show
      ((RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K).map
            (ideleCongr e).toMonoidHom =
        (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus M)).ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup M by
    simpa only [RayClass.narrowDenominator] using
      narrowDenominator_map_ideleCongr e]

/-- The canonical equivalence of big-Hilbert reciprocity quotients
induced by an equivalence of number fields. -/
noncomputable def bigHilbertClassFieldQuotientCongr
    (e : K ≃ₐ[ℚ] M) :
    (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) ≃*
      (IdeleClassGroup M ⧸
        bigHilbertClassFieldNormSubgroup (K := M)) :=
  QuotientGroup.congr
    (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup (K := M))
    (ideleClassCongr e)
    (bigHilbertClassFieldNormSubgroup_map_ideleClassCongr e)

/-- The big-Hilbert quotient equivalence is induced on representatives
by the actual transport of idele classes. -/
@[simp]
theorem bigHilbertClassFieldQuotientCongr_mk
    (e : K ≃ₐ[ℚ] M)
    (c : IdeleClassGroup K) :
    bigHilbertClassFieldQuotientCongr e
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) c) =
      QuotientGroup.mk'
        (bigHilbertClassFieldNormSubgroup (K := M))
        (ideleClassCongr e c) :=
  rfl

/-- Canonical transport of narrow ideal classes determined by the
big-Hilbert reciprocity quotient. -/
noncomputable def bigHilbertNarrowClassGroupCongr
    (e : K ≃ₐ[ℚ] M) :
    RayClass.NarrowClassGroup K ≃*
      RayClass.NarrowClassGroup M :=
  (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm |>.trans
    ((bigHilbertClassFieldQuotientCongr e).trans
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := M)))

/-- Naturality of the canonical identification of the big-Hilbert
reciprocity quotient with the narrow class group. -/
@[simp]
theorem bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality
    (e : K ≃ₐ[ℚ] M)
    (q : IdeleClassGroup K ⧸
      bigHilbertClassFieldNormSubgroup (K := K)) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := M)
        (bigHilbertClassFieldQuotientCongr e q) =
      bigHilbertNarrowClassGroupCongr e
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q) := by
  simp only [bigHilbertNarrowClassGroupCongr,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- Homomorphism form of naturality for the big-Hilbert
quotient--narrow-class-group identification. -/
theorem
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality_hom
    (e : K ≃ₐ[ℚ] M) :
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := M)).toMonoidHom.comp
        (bigHilbertClassFieldQuotientCongr
          (K := K) (M := M) e).toMonoidHom =
      (bigHilbertNarrowClassGroupCongr
        (K := K) (M := M) e).toMonoidHom.comp
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toMonoidHom := by
  ext q
  exact
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality
      (K := K) (M := M) e q

/-- On an idele representative, canonical transport of narrow ideal
classes is represented by the transported idele itself. -/
@[simp]
theorem bigHilbertNarrowClassGroupCongr_mk
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    bigHilbertNarrowClassGroupCongr e
        (QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K)) a) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := M))
        (ideleCongr e a) := by
  let q :
      IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K) :=
    QuotientGroup.mk'
      (bigHilbertClassFieldNormSubgroup (K := K))
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a)
  calc
    bigHilbertNarrowClassGroupCongr e
          (QuotientGroup.mk'
            (RayClass.narrowDenominator (K := K)) a) =
        bigHilbertNarrowClassGroupCongr e
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K) q) := by
              simp only [q,
                bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk_aux]
    _ =
        bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := M)
          (bigHilbertClassFieldQuotientCongr e q) :=
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup_naturality
        e q).symm
    _ =
        QuotientGroup.mk'
          (RayClass.narrowDenominator (K := M))
          (ideleCongr e a) := by
      simp only [q, bigHilbertClassFieldQuotientCongr_mk,
        ideleClassCongr_mk,
        bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk_aux]

/-- Homomorphism form of naturality for narrow ideal classes under the
big-Hilbert narrow-class-group transport. -/
theorem bigHilbertNarrowClassGroupCongr_naturality
    (e : K ≃ₐ[ℚ] M) :
    (bigHilbertNarrowClassGroupCongr e).toMonoidHom.comp
        (QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K))) =
      (QuotientGroup.mk'
        (RayClass.narrowDenominator (K := M))).comp
          (ideleCongr e).toMonoidHom := by
  ext a
  exact bigHilbertNarrowClassGroupCongr_mk e a

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldComparison
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Comparison of the big and small Hilbert class fields

This file identifies the canonical transition from the big-Hilbert
reciprocity quotient to the small-Hilbert reciprocity quotient with the
canonical map from the narrow class group to the ordinary class group.
It then transports the archimedean sign exact sequence to a precise
description of the kernel of that transition.
-/

open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Fix the canonical commutativity needed for Hilbert norm-subgroup
quotients in this module. -/
theorem hilbertClassFieldComparison_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] hilbertClassFieldComparison_ideleClassGroupIsMulCommutative

/-- Keep the real-sign quotient normality instance stable across declarations. -/
local instance
    hilbertClassFieldComparison_realSignGroupIsMulCommutative :
    IsMulCommutative (RayClass.realSignGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- On an idele representative, the big-Hilbert quotient equivalence is
the canonical representative in the narrow class group. -/
@[simp]
theorem bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
    (a : IdeleGroup K) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K))
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a := by
  rfl

/-- On an idele representative, the small-Hilbert quotient equivalence is
the ordinary ideal-class map. -/
@[simp]
theorem smallHilbertClassFieldQuotientEquivClassGroup_mk
    (a : IdeleGroup K) :
    smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K))
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      IdeleGroup.idealClass a := by
  rfl

/-- Under the canonical quotient equivalences, the big-to-small Hilbert
transition is the map from the narrow class group to the ordinary class
group. -/
theorem bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
    (q : IdeleClassGroup K ⧸
      bigHilbertClassFieldNormSubgroup (K := K)) :
    smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K) q) =
      RayClass.narrowToClassGroup
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q) := by
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (bigHilbertClassFieldNormSubgroup (K := K)) q
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) x
  rw [bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_mk,
    smallHilbertClassFieldQuotientEquivClassGroup_mk,
    bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk,
    RayClass.narrowToClassGroup_mk]

/-- Homomorphism form of the compatibility between the Hilbert quotient
transition and the narrow-to-ordinary class-group map. -/
theorem bigToSmallHilbertQuotient_compatibility :
    (smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)).toMonoidHom.comp
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) =
      (RayClass.narrowToClassGroup (K := K)).comp
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toMonoidHom := by
  ext q
  exact
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
      (K := K) q

/-- The canonical map from real sign classes to the big-Hilbert
reciprocity quotient. -/
def realSignToBigHilbertClassFieldQuotient :
    RayClass.realSignGroup K →*
      (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) :=
  (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm.toMonoidHom.comp
    (RayClass.signToNarrow (K := K))

/-- The real-sign map to the big-Hilbert quotient is the composite used in
its definition. -/
@[simp]
theorem realSignToBigHilbertClassFieldQuotient_apply
    (s : RayClass.realSignGroup K) :
    realSignToBigHilbertClassFieldQuotient (K := K) s =
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm
          (RayClass.signToNarrow (K := K) s) :=
  rfl

/-- The kernel of the real-sign map to the big-Hilbert quotient is the
image of the sign classes of global integral units. -/
theorem
    integralUnitSign_range_eq_realSignToBigHilbertClassFieldQuotient_ker :
    (RayClass.integralUnitSignToRealSign (K := K)).range =
      (realSignToBigHilbertClassFieldQuotient (K := K)).ker := by
  calc
    (RayClass.integralUnitSignToRealSign (K := K)).range =
        (RayClass.signToNarrow (K := K)).ker :=
      RayClass.integralUnitSignToRealSign_range_eq_signToNarrow_ker
        (K := K)
    _ = (realSignToBigHilbertClassFieldQuotient (K := K)).ker := by
      ext s
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      change
        RayClass.signToNarrow (K := K) s = 1 ↔
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)).symm
              (RayClass.signToNarrow (K := K) s) = 1
      constructor
      · intro hs
        rw [hs, map_one]
      · intro hs
        apply
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)).symm.injective
        simpa only [map_one] using hs

private theorem
    realSignToBigHilbertClassFieldQuotient_range_le_bigToSmallHilbertKernel :
    (realSignToBigHilbertClassFieldQuotient (K := K)).range ≤
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  rintro q ⟨s, rfl⟩
  rw [MonoidHom.mem_ker]
  apply
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).injective
  rw [
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup,
    realSignToBigHilbertClassFieldQuotient_apply,
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).apply_symm_apply,
    map_one]
  apply MonoidHom.mem_ker.mp
  rw [← RayClass.signToNarrow_range_eq_narrowToClassGroup_ker]
  exact ⟨s, rfl⟩

private theorem
    bigToSmallHilbertKernel_le_realSignToBigHilbertClassFieldQuotient_range :
    MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) ≤
      (realSignToBigHilbertClassFieldQuotient (K := K)).range := by
  intro q hq
  have hnarrow :
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q ∈
        (RayClass.narrowToClassGroup (K := K)).ker := by
    rw [MonoidHom.mem_ker]
    rw [←
      bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
        (K := K) q]
    rw [MonoidHom.mem_ker.mp hq, map_one]
  have hsign :
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K) q ∈
        (RayClass.signToNarrow (K := K)).range := by
    rw [RayClass.signToNarrow_range_eq_narrowToClassGroup_ker]
    exact hnarrow
  obtain ⟨s, hs⟩ := hsign
  refine ⟨s, ?_⟩
  change
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm
        (RayClass.signToNarrow (K := K) s) = q
  rw [hs,
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm_apply_apply]

/-- The image of the real-sign map in the big-Hilbert quotient is
exactly the kernel of the transition to the small-Hilbert quotient. -/
theorem
    realSignToBigHilbertClassFieldQuotient_range_eq_bigToSmallHilbertKernel :
    (realSignToBigHilbertClassFieldQuotient (K := K)).range =
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  exact le_antisymm
    (realSignToBigHilbertClassFieldQuotient_range_le_bigToSmallHilbertKernel
      (K := K))
    (bigToSmallHilbertKernel_le_realSignToBigHilbertClassFieldQuotient_range
      (K := K))

/-- The archimedean sign exact sequence written directly on the big and
small Hilbert reciprocity quotients:

`1 → unit signs → real signs → big Hilbert quotient
  → small Hilbert quotient → 1`. -/
theorem hilbertClassFieldSign_exact_sequence :
    Function.Injective
        (RayClass.integralUnitSignToRealSign (K := K)) ∧
      (RayClass.integralUnitSignToRealSign (K := K)).range =
        (realSignToBigHilbertClassFieldQuotient (K := K)).ker ∧
      (realSignToBigHilbertClassFieldQuotient (K := K)).range =
        MonoidHom.ker
          (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
            (K := K)) ∧
      Function.Surjective
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  exact
    ⟨RayClass.integralUnitSignToRealSign_injective,
      integralUnitSign_range_eq_realSignToBigHilbertClassFieldQuotient_ker
        (K := K),
      realSignToBigHilbertClassFieldQuotient_range_eq_bigToSmallHilbertKernel
        (K := K),
      bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient_surjective
        (K := K)⟩

 theorem bigHilbertQuotientEquiv_mem_narrowClassKernel
    (q : MonoidHom.ker
      (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
        (K := K))) :
    bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K) q.1 ∈
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) := by
  rw [MonoidHom.mem_ker]
  rw [←
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup
      (K := K) q.1]
  rw [MonoidHom.mem_ker.mp q.2, map_one]

 theorem bigHilbertQuotientEquiv_symm_mem_bigToSmallKernel
    (c : MonoidHom.ker
      (RayClass.narrowToClassGroup (K := K))) :
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm c.1 ∈
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) := by
  rw [MonoidHom.mem_ker]
  apply
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).injective
  rw [
    bigToSmallHilbertQuotient_compatible_with_narrowToClassGroup,
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).apply_symm_apply,
    MonoidHom.mem_ker.mp c.2, map_one]

/-- The kernel of the big-to-small Hilbert quotient transition is
canonically the kernel of the map from narrow to ordinary ideal classes. -/
def bigToSmallHilbertKernelEquivNarrowClassKernel :
    MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) ≃*
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) where
  toFun q :=
    ⟨bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K) q.1,
      bigHilbertQuotientEquiv_mem_narrowClassKernel
        (K := K) q⟩
  invFun c :=
    ⟨(bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm c.1,
      bigHilbertQuotientEquiv_symm_mem_bigToSmallKernel
        (K := K) c⟩
  left_inv q := by
    apply Subtype.ext
    exact
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).symm_apply_apply q.1
  right_inv c := by
    apply Subtype.ext
    exact
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).apply_symm_apply c.1
  map_mul' q r := by
    apply Subtype.ext
    exact
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)).map_mul q.1 r.1

 theorem signToNarrow_mem_narrowClassKernel
    (s : RayClass.realSignGroup K) :
    RayClass.signToNarrow (K := K) s ∈
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) := by
  rw [←
    RayClass.signToNarrow_range_eq_narrowToClassGroup_ker
      (K := K)]
  exact ⟨s, rfl⟩

/-- The real-sign map with codomain restricted to the kernel of the
narrow-to-ordinary class-group map. -/
def realSignToNarrowClassKernel :
    RayClass.realSignGroup K →*
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) where
  toFun s :=
    ⟨RayClass.signToNarrow (K := K) s,
      signToNarrow_mem_narrowClassKernel (K := K) s⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (RayClass.signToNarrow (K := K))
  map_mul' s t := by
    apply Subtype.ext
    exact map_mul (RayClass.signToNarrow (K := K)) s t

/-- The restricted real-sign map has the same underlying narrow ideal class
as `RayClass.signToNarrow`. -/
@[simp]
theorem realSignToNarrowClassKernel_apply
    (s : RayClass.realSignGroup K) :
    (realSignToNarrowClassKernel (K := K) s :
      RayClass.NarrowClassGroup K) =
      RayClass.signToNarrow (K := K) s :=
  rfl

/-- Every narrow ideal class mapping trivially to the ordinary class
group is represented by a real sign class. -/
theorem realSignToNarrowClassKernel_surjective :
    Function.Surjective
      (realSignToNarrowClassKernel (K := K)) := by
  intro c
  have hc :
      c.1 ∈ (RayClass.signToNarrow (K := K)).range := by
    rw [RayClass.signToNarrow_range_eq_narrowToClassGroup_ker]
    exact c.2
  obtain ⟨s, hs⟩ := hc
  refine ⟨s, ?_⟩
  apply Subtype.ext
  exact hs

/-- Restricting the codomain of the real-sign map does not change its
kernel. -/
theorem realSignToNarrowClassKernel_ker :
    (realSignToNarrowClassKernel (K := K)).ker =
      (RayClass.signToNarrow (K := K)).ker := by
  ext s
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro hs
    exact congrArg Subtype.val hs
  · intro hs
    apply Subtype.ext
    exact hs

/-- The kernel of the narrow-to-ordinary class-group map is the quotient
of real sign classes by the sign classes of global integral units. -/
def realSignModuloIntegralUnitSignsEquivNarrowClassKernel :
    RayClass.realSignGroup K ⧸
        (RayClass.integralUnitSignToRealSign (K := K)).range ≃*
      MonoidHom.ker (RayClass.narrowToClassGroup (K := K)) := by
  let f := realSignToNarrowClassKernel (K := K)
  have hf : Function.Surjective f :=
    realSignToNarrowClassKernel_surjective (K := K)
  have hker :
      (RayClass.integralUnitSignToRealSign (K := K)).range =
        f.ker := by
    calc
      (RayClass.integralUnitSignToRealSign (K := K)).range =
          (RayClass.signToNarrow (K := K)).ker :=
        RayClass.integralUnitSignToRealSign_range_eq_signToNarrow_ker
          (K := K)
      _ = f.ker :=
        (realSignToNarrowClassKernel_ker (K := K)).symm
  exact
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (φ := f) hf)

/-- The relative big/small Hilbert kernel is exactly the quotient of real
sign classes by the sign classes contributed by global integral units. -/
def realSignModuloIntegralUnitSignsEquivBigToSmallHilbertKernel :
    RayClass.realSignGroup K ⧸
        (RayClass.integralUnitSignToRealSign (K := K)).range ≃*
      MonoidHom.ker
        (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
          (K := K)) :=
  (realSignModuloIntegralUnitSignsEquivNarrowClassKernel
      (K := K)).trans
    (bigToSmallHilbertKernelEquivNarrowClassKernel
      (K := K)).symm

/-- The order of the relative big/small Hilbert kernel is the order of
the real-sign quotient modulo signs of global integral units. -/
theorem bigToSmallHilbertKernel_card_eq_realSignQuotient_card :
    Nat.card
        (MonoidHom.ker
          (bigHilbertClassFieldQuotientToSmallHilbertClassFieldQuotient
            (K := K))) =
      Nat.card
        (RayClass.realSignGroup K ⧸
          (RayClass.integralUnitSignToRealSign (K := K)).range) :=
  (Nat.card_congr
    (realSignModuloIntegralUnitSignsEquivBigToSmallHilbertKernel
      (K := K)).toEquiv).symm

end GlobalClassFields
end GlobalClassFieldTheory

end

end
