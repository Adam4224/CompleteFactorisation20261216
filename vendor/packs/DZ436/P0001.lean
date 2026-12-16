-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import GaloisCohomology.Cyclic.TateComparison
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.Core
public import GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.TateComparison
public import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
public import GaloisCohomology.Cyclic.Herbrand.Induced
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

-- Begin source: GaloisCohomology.Cyclic.IntegralRepUniverse
section




/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-!
# Universe boundary for integral representations

Mathlib's `Rep ℤ G` currently requires the coefficient ring and acting group
to inhabit the same universe.  Since `ℤ : Type 0`, every representation-bearing
part of local class field theory uses this single named boundary.  Keeping the
restriction here makes a future universe-polymorphic migration searchable and
prevents individual subtrees from inventing private aliases.
-/

set_option autoImplicit false

/-- The universe-zero group boundary imposed by integral representations. -/
abbrev IntegralRepGroupType := Type 0

end

-- Begin source: GaloisCohomology.Cyclic.NormKernelVanishing
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace CyclicCohomology

/-!
# The cyclic-cohomology vanishing condition

This file formalizes the cyclic norm-kernel vanishing condition as a property, not as a new Lean axiom, and
the finite-cyclic cohomology calculation using the actual finite-cyclic group-cohomology computation.

The construction writes multiplicative modules with a right action.  Here an abelian
group is represented additively as a `ℤ`-linear left representation; passing
between the two conventions replaces a generator by its inverse and does not
change either quotient below.
-/

noncomputable section

open CategoryTheory

universe u

/-- A specified generator supplies the `IsCyclic` instance used throughout
the cyclic cohomology constructions. -/
theorem isCyclic_of_generator {G : Type} [Group G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) : IsCyclic G := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact hg x

/-- If the abstract field `L` extends `K`, this is exactly `G_L` regarded as
a subgroup of `G_K`.  The standard `Subgroup.subgroupOf` construction is the
canonical representation; the containment proof only changes the subtype
membership proof and therefore cannot create a second subgroup representation. -/
abbrev extensionSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (_hLK : L.toSubgroup ≤ K.toSubgroup) :
    Subgroup K.toSubgroup :=
  L.toSubgroup.subgroupOf K.toSubgroup

/-- The actual coefficient module `A_L` for an abstract Galois extension
`L | K`: restrict the global representation to `G_K`, take `G_L`-fixed
vectors, and descend the action to `G_K / G_L`.

The subgroup occurring in the quotient is `G_L` viewed inside `G_K`. -/
noncomputable def extensionFixedRepresentation {G : Type} [Group G]
    [TopologicalSpace G] (A : Rep.{0} ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    Rep ℤ (K.toSubgroup ⧸ extensionSubgroup K L hLK) := by
  exact Rep.quotientToInvariants
    (Rep.res K.toSubgroup.subtype A)
    (extensionSubgroup K L hLK)

/-- Continuity of the action on the coefficient module when its carrier has
the discrete topology, exactly as in this construction's definition of a continuous
`G`-module. -/
def IsContinuousDiscreteRepresentation {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep.{0} ℤ G) : Prop :=
  -- Mathlib orders topologies by reverse inclusion, so `⊥` is discrete.
  letI : TopologicalSpace A.V := ⊥
  Continuous fun p : G × A.V => A.ρ p.1 p.2

/-- **the cyclic norm-kernel vanishing condition.**  The condition on a continuous `G`-module used by the
construction: `H⁻¹(G(L | K), A_L)` is trivial for every finite cyclic abstract
extension `L | K`.

Profinite-ness of `G` and continuity of `A` are ambient hypotheses in the
construction, not parts of the cyclic norm-kernel vanishing condition itself.  This predicate therefore records only
the numbered vanishing condition.  `hLK` expresses `G_L ≤ G_K`, `hnormal`
that the extension is Galois, `hfinite` that it is finite, and `g, hg` that
its Galois group is cyclic. -/
def SatisfiesCyclicNormKernelVanishing {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep.{0} ℤ G) : Prop :=
  ∀ (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK))
    (g : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (_hg : ∀ x, x ∈ Subgroup.zpowers g),
      letI := hnormal
      letI := hfinite
      letI := Fintype.ofFinite
        (K.toSubgroup ⧸ extensionSubgroup K L hLK)
      Limits.IsZero
        (tateCohomology (extensionFixedRepresentation A K L hLK hnormal) (-1))

/-- **the finite-cyclic cohomology calculation.**  If `G` is finite cyclic, then
`H¹(G,A) ≅ H⁻¹(G,A)`.

The right-hand side is the actual homology object
`ker(N_G) / im(ρ(g) - 1)`, not a compatibility placeholder. -/
noncomputable def finiteCyclicH1IsoTateHMinusOne {G : Type} [Group G] [Fintype G]
    (A : Rep.{0} ℤ G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    groupCohomology.H1 A ≅ tateCohomology A (-1) := by
  letI : IsCyclic G := isCyclic_of_generator g hg
  letI : CommGroup G := IsCyclic.commGroup (α := G)
  let e :
      groupCohomology.H1 A ≅
        (Rep.FiniteCyclicGroup.subCompNormHom A g).homology := by
    simpa using
      (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 (by simp))
  exact e ≪≫ (TateCohomology.isoFiniteCyclicNegOne A g hg).symm

/-- Elementwise content of the vanishing condition in the cyclic norm-kernel vanishing condition: every
norm-zero element is in the image of `ρ(g) - 1`.  This is the source used in
the cyclic step of abstract Kummer theory; the conclusion is extracted from
the actual homology object rather than assumed separately. -/
theorem normKernel_le_sigmaMinusOneRange_of_tateHMinusOne_isZero
    {G : Type} [Group G] [Fintype G]
    (A : Rep.{0} ℤ G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hzero : Limits.IsZero (tateCohomology A (-1))) :
    ∀ x : A.V, A.norm.asHom.hom x = 0 →
      ∃ y : A.V, A.ρ g y - y = x := by
  let : IsCyclic G := isCyclic_of_generator g hg
  let : CommGroup G := IsCyclic.commGroup (α := G)
  have hH1 : Limits.IsZero (groupCohomology.H1 A) :=
    Limits.IsZero.of_iso hzero (finiteCyclicH1IsoTateHMinusOne A g hg)
  let : Subsingleton (groupCohomology.H1 A) :=
    ModuleCat.subsingleton_of_isZero hH1
  intro x hx
  let : Module ℤ A.V := A.hV2
  let x' : LinearMap.ker A.norm.asHom.hom.toLinearMap := ⟨x, hx⟩
  have hclass :
      Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg 1 (by simp) x' = 0 :=
    Subsingleton.elim _ _
  rcases (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
    A g hg 1 (by simp) x').1 hclass with ⟨y, hy⟩
  exact ⟨y, by simpa [Rep.sub_hom] using hy⟩

end
end CyclicCohomology

end

-- Begin source: GaloisCohomology.Kummer.Abstract.KummerCyclicOperator
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace KummerTheory

open CyclicCohomology

/-!
# finite abelian Kummer theory, the finite abelian Kummer decomposition: the cyclic abstract-operator step

This file isolates the finite cyclic step in the proof of the finite abelian Kummer decomposition.
It does not claim the full Kummer correspondence.  In additive notation, we
use a fixed kernel element `xi` of an equivariant operator `wp`, of order
`n`.  If the cyclic Galois group is killed by `n`, the vanishing of `H⁻¹`
produces one element `a` such that `wp a` is fixed and `a` has trivial
stabilizer.  This is the abstract analogue of the construction
`a^σ⁻¹ = ζ` and hence the single-radical generation step.
-/

noncomputable section

open CategoryTheory

/-- Stabilizer for the action carried by a representation.  We keep it
explicit because a `Representation` does not install its action as a global
`MulAction` instance on the underlying module. -/
def representationStabilizer {Q : IntegralRepGroupType} [Group Q]
    (B : Rep ℤ Q) (a : B.V) : Subgroup Q := by
  letI : Module ℤ B.V := B.hV2
  exact
    { carrier := {q | B.ρ q a = a}
      one_mem' := by
        change B.ρ (1 : Q) a = a
        exact congrArg (fun f : Module.End ℤ B.V => f a) (map_one B.ρ)
      mul_mem' := by
        intro q r hq hr
        change B.ρ (q * r) a = a
        rw [map_mul]
        change B.ρ q (B.ρ r a) = a
        rw [hr, hq]
      inv_mem' := by
        intro q hq
        change B.ρ q⁻¹ a = a
        calc
          B.ρ q⁻¹ a = B.ρ q⁻¹ (B.ρ q a) := congrArg (B.ρ q⁻¹) hq.symm
          _ = a := Representation.inv_self_apply B.ρ q a }

/-- The cohomological core of the finite cyclic case of the finite abelian Kummer decomposition.

The two conclusions say that `wp a` belongs to the base fixed module and
that the orbit of `a` has the full size of `Q`.  No radical element or
generation assertion is assumed. -/
theorem cyclic_single_radical_of_tateHMinusOne_isZero
    {Q : IntegralRepGroupType} [Group Q] [Fintype Q]
    (B : Rep ℤ Q) (g : Q) (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (hzero : Limits.IsZero (tateCohomology B (-1)))
    (wp : B ⟶ B) (n : ℕ+) (xi : B.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ q : Q, B.ρ q xi = xi)
    (hexponent : ∀ q : Q, q ^ (n : ℕ) = 1) :
    ∃ a : B.V,
      (∀ q : Q, B.ρ q (wp.hom a) = wp.hom a) ∧
      representationStabilizer B a = ⊥ := by
  let d := Fintype.card Q
  let eta : B.V := ((n : ℕ) / d) • xi
  have hd_pos : 0 < d := Fintype.card_pos
  have hn_pos : 0 < (n : ℕ) := n.pos
  have hg_order : orderOf g = d :=
    by simpa [d] using orderOf_eq_card_of_forall_mem_zpowers hg
  have hdegree : d ∣ (n : ℕ) := by
    rw [← hg_order]
    exact orderOf_dvd_of_pow_eq_one (hexponent g)
  have hquot_pos : 0 < (n : ℕ) / d :=
    Nat.div_pos (Nat.le_of_dvd hn_pos hdegree) hd_pos
  have hquot_dvd : (n : ℕ) / d ∣ addOrderOf xi := by
    rw [hxi_order]
    exact Nat.div_dvd_of_dvd hdegree
  have heta_order : addOrderOf eta = d := by
    calc
      addOrderOf eta = addOrderOf xi / ((n : ℕ) / d) :=
        addOrderOf_nsmul_of_dvd hquot_pos.ne' hquot_dvd
      _ = (n : ℕ) / ((n : ℕ) / d) := by rw [hxi_order]
      _ = d := Nat.div_div_self hdegree hn_pos.ne'
  have heta_fixed (q : Q) : B.ρ q eta = eta := by
    simp only [eta, map_nsmul, hxi_fixed]
  have heta_kernel : wp.hom eta = 0 := by
    simp only [eta, map_nsmul, hxi_kernel, smul_zero]
  have heta_norm : B.norm.asHom.hom eta = 0 := by
    have hnorm : B.norm.asHom.hom eta = d • eta := by
      simp [Rep.norm, Representation.norm, d, heta_fixed]
    rw [hnorm, ← heta_order]
    exact addOrderOf_nsmul_eq_zero eta
  obtain ⟨a, ha⟩ :=
    normKernel_le_sigmaMinusOneRange_of_tateHMinusOne_isZero
      B g hg hzero eta heta_norm
  have ha' : B.ρ g a = eta + a := by
    exact eq_add_of_sub_eq ha
  have hwp_g_fixed : B.ρ g (wp.hom a) = wp.hom a := by
    apply sub_eq_zero.mp
    calc
      B.ρ g (wp.hom a) - wp.hom a =
          wp.hom (B.ρ g a) - wp.hom a := by rw [Rep.hom_comm_apply]
      _ = wp.hom (B.ρ g a - a) := by rw [map_sub]
      _ = wp.hom eta := by rw [ha]
      _ = 0 := heta_kernel
  have hwp_fixed (q : Q) : B.ρ q (wp.hom a) = wp.hom a := by
    let H := representationStabilizer B (wp.hom a)
    have hg_mem : g ∈ H := hwp_g_fixed
    exact (Subgroup.zpowers_le.mpr hg_mem) (hg q)
  have horbit (i : ℕ) : B.ρ (g ^ i) a = i • eta + a := by
    induction i with
    | zero => simp
    | succ i hi =>
        rw [pow_succ', map_mul]
        change B.ρ g (B.ρ (g ^ i) a) = _
        rw [hi, map_add, map_nsmul, heta_fixed, ha']
        simp only [succ_nsmul]
        abel
  refine ⟨a, hwp_fixed, ?_⟩
  ext q
  constructor
  · intro hq
    have hq_fixed : B.ρ q a = a := hq
    obtain ⟨i, hi, _⟩ := IsCyclic.unique_zpow_zmod hg q
    have hi_smul : i.val • eta = 0 := by
      have := horbit i.val
      rw [← hi, hq_fixed] at this
      have hsub := congrArg (fun x : B.V => x - a) this
      simpa using hsub.symm
    have hd_dvd : d ∣ i.val := by
      rw [← heta_order]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hi_smul
    have hi_lt : i.val < d := i.val_lt
    have hi_zero : i.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hd_dvd hi_lt
    rw [hi, hi_zero, pow_zero]
    exact Subgroup.mem_bot.mpr rfl
  · intro hq
    rw [Subgroup.mem_bot] at hq
    subst q
    exact Subgroup.one_mem _

/-- Finite-cyclic, single-radical frontier of finite abelian Kummer theory, the finite abelian Kummer decomposition,
now obtained from `SatisfiesCyclicNormKernelVanishing` itself.

Here `B` is the actual coefficient representation `A_L` attached to the
abstract cyclic extension.  The operator is stated on `B`; constructing it
functorially from a global operator on `A`, and assembling cyclic
subextensions into the full abelian Kummer extension, are deliberately not
claimed in this theorem. -/
theorem cyclicOperator_singleRadical_of_normKernelVanishing
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (g : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (wp : extensionFixedRepresentation A K L hLK hnormal ⟶
      extensionFixedRepresentation A K L hLK hnormal)
    (n : ℕ+) (xi : (extensionFixedRepresentation A K L hLK hnormal).V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      (extensionFixedRepresentation A K L hLK hnormal).ρ q xi = xi)
    (hexponent : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      q ^ (n : ℕ) = 1) :
    ∃ a : (extensionFixedRepresentation A K L hLK hnormal).V,
      (∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
        (extensionFixedRepresentation A K L hLK hnormal).ρ q (wp.hom a) = wp.hom a) ∧
      representationStabilizer (extensionFixedRepresentation A K L hLK hnormal) a = ⊥ := by
  let : Fintype (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
    Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  have hzero : Limits.IsZero
      (tateCohomology (extensionFixedRepresentation A K L hLK hnormal) (-1)) :=
    hAxiom K L hLK hnormal hfinite g hg
  apply cyclic_single_radical_of_tateHMinusOne_isZero
    (extensionFixedRepresentation A K L hLK hnormal) g hg hzero
    wp n xi hxi_order hxi_kernel hxi_fixed hexponent

end
end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Abstract.KummerFixedField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace KummerTheory

open CyclicCohomology

/-!
# finite abelian Kummer theory: the abstract field `K(S)`

in this construction, for a subset `S` of the coefficient module, `K(S)` is the
abstract field whose subgroup consists of the elements of `G_K` fixing every
member of `S`.  This file constructs that subgroup and proves that it is
closed.  Closedness follows directly from continuity of each orbit map and
the discrete topology on the coefficient module.
-/

noncomputable section

/-- The subgroup of `G_K` fixing every element of `S`, viewed as a subgroup
of the ambient abstract Galois group `G`. -/
def setFixingSubgroup
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K : ClosedSubgroup G) (S : Set A.V) : Subgroup G := by
  letI : Module ℤ A.V := A.hV2
  exact
    { carrier := {σ | σ ∈ K ∧ ∀ a, a ∈ S → A.ρ σ a = a}
      one_mem' := by
        refine ⟨K.one_mem, ?_⟩
        intro a _ha
        exact congrArg (fun f : Module.End ℤ A.V => f a) (map_one A.ρ)
      mul_mem' := by
        intro σ τ hσ hτ
        refine ⟨K.mul_mem hσ.1 hτ.1, ?_⟩
        intro a ha
        rw [map_mul]
        change A.ρ σ (A.ρ τ a) = a
        rw [hτ.2 a ha, hσ.2 a ha]
      inv_mem' := by
        intro σ hσ
        refine ⟨K.inv_mem hσ.1, ?_⟩
        intro a ha
        calc
          A.ρ σ⁻¹ a = A.ρ σ⁻¹ (A.ρ σ a) :=
            congrArg (A.ρ σ⁻¹) (hσ.2 a ha).symm
          _ = a := Representation.inv_self_apply A.ρ σ a }

/-- For a continuous discrete representation, the stabilizer of one
coefficient element is closed. -/
theorem isClosed_setOf_representation_fixed
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (a : A.V) : IsClosed {σ : G | A.ρ σ a = a} := by
  let : TopologicalSpace A.V := ⊥
  let : DiscreteTopology A.V := discreteTopology_bot A.V
  have horbit : Continuous (fun σ : G => A.ρ σ a) :=
    hcontinuous.comp (continuous_id.prodMk continuous_const)
  have hsingleton : IsClosed ({a} : Set A.V) := isClosed_discrete {a}
  change IsClosed ((fun σ : G => A.ρ σ a) ⁻¹' ({a} : Set A.V))
  exact hsingleton.preimage horbit

/-- The subgroup defining `K(S)` is closed. -/
theorem setFixingSubgroup_isClosed
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K : ClosedSubgroup G) (S : Set A.V) :
    IsClosed (setFixingSubgroup A K S : Set G) := by
  change IsClosed ((K : Set G) ∩ {σ : G | ∀ a, a ∈ S → A.ρ σ a = a})
  apply K.isClosed'.inter
  have hset : {σ : G | ∀ a, a ∈ S → A.ρ σ a = a} =
      ⋂ a : S, {σ : G | A.ρ σ a.1 = a.1} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun a =>
    isClosed_setOf_representation_fixed A hcontinuous a.1

/-- The closed subgroup representing the abstract field `K(S)`.
Its underlying subgroup is exactly the elements of `G_K` which fix `S`
pointwise. -/
def closedSetFixingSubgroup
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K : ClosedSubgroup G) (S : Set A.V) : ClosedSubgroup G :=
  ⟨setFixingSubgroup A K S, setFixingSubgroup_isClosed A hcontinuous K S⟩

/-- An automorphism lies in the fixing subgroup exactly when it fixes every element
of the closed set. -/
@[simp]
theorem mem_closedSetFixingSubgroup_iff
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K : ClosedSubgroup G) (S : Set A.V) (σ : G) :
    σ ∈ closedSetFixingSubgroup A hcontinuous K S ↔
      σ ∈ K ∧ ∀ a, a ∈ S → A.ρ σ a = a :=
  Iff.rfl

end
end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Abstract.KummerGlobalOperator
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace KummerTheory

open CyclicCohomology

/-!
# finite abelian Kummer theory, the finite abelian Kummer decomposition: descending the global operator

This file constructs, rather than assumes, the endomorphism of `A_L` induced
by a global equivariant endomorphism `wp : A ⟶ A`.  It also embeds a
`G_K`-fixed global kernel element into the invariant subtype defining `A_L`
and supplies these constructions to the finite cyclic single-radical theorem.

The result remains only the finite cyclic step of the finite abelian Kummer decomposition, not the
full abelian Kummer correspondence.
-/

noncomputable section

open CategoryTheory

/-- The endomorphism of `A_L` induced functorially by a global equivariant
endomorphism `wp : A ⟶ A`: first restrict to `G_K`, then pass to the
`G_L`-invariants and the quotient action. -/
noncomputable def extensionFixedEndomorphism
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (wp : A ⟶ A) :
    extensionFixedRepresentation A K L hLK hnormal ⟶
      extensionFixedRepresentation A K L hLK hnormal :=
  (Rep.quotientToInvariantsFunctor (k := ℤ) (extensionSubgroup K L hLK)).map
    ((Rep.resFunctor K.toSubgroup.subtype).map wp)

/-- A global element fixed by `G_K`, viewed in the invariant subtype which
is the carrier of `A_L`. -/
noncomputable def extensionFixedKernelElement
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi) :
    (extensionFixedRepresentation A K L hLK hnormal).V :=
  ⟨xi, by
    intro s
    change A.ρ s.1.1 xi = xi
    exact hxi_fixed s.1⟩

/-- The underlying value of the fixed kernel element is the selected global kernel element. -/
@[simp]
theorem extensionFixedKernelElement_val
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi) :
    (extensionFixedKernelElement A K L hLK xi hxi_fixed).1 = xi := rfl

/-- The extension-fixed endomorphism acts on underlying values by the global operator. -/
@[simp]
theorem extensionFixedEndomorphism_apply_val
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (wp : A ⟶ A) (x : (extensionFixedRepresentation A K L hLK hnormal).V) :
    ((extensionFixedEndomorphism A K L hLK wp).hom x).1 = wp.hom x.1 := by
  rfl

/-- The additive order of the fixed kernel element is inherited from its ambient value. -/
theorem extensionFixedKernelElement_addOrderOf
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi) :
    addOrderOf (extensionFixedKernelElement A K L hLK xi hxi_fixed) = addOrderOf xi := by
  let incl : (extensionFixedRepresentation A K L hLK hnormal).V →+ A.V :=
    { toFun := fun x => x.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  calc
    addOrderOf (extensionFixedKernelElement A K L hLK xi hxi_fixed) =
        addOrderOf (incl (extensionFixedKernelElement A K L hLK xi hxi_fixed)) :=
      (addOrderOf_injective incl (fun _ _ h => Subtype.ext h)
        (extensionFixedKernelElement A K L hLK xi hxi_fixed)).symm
    _ = addOrderOf xi := by rfl

/-- The selected fixed element lies in the kernel of the extension-fixed endomorphism. -/
theorem extensionFixedKernelElement_in_kernel
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (wp : A ⟶ A) (xi : A.V)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hxi_kernel : wp.hom xi = 0) :
    (extensionFixedEndomorphism A K L hLK wp).hom
      (extensionFixedKernelElement A K L hLK xi hxi_fixed) = 0 := by
  apply Subtype.ext
  change wp.hom xi = 0
  exact hxi_kernel

/-- Every element of the extension subgroup fixes the selected kernel element. -/
theorem extensionFixedKernelElement_fixed
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    (xi : A.V) (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    (extensionFixedRepresentation A K L hLK hnormal).ρ q
        (extensionFixedKernelElement A K L hLK xi hxi_fixed) =
      extensionFixedKernelElement A K L hLK xi hxi_fixed := by
  refine QuotientGroup.induction_on q ?_
  intro k
  apply Subtype.ext
  exact hxi_fixed k

/-- The finite cyclic single-radical step with a genuinely global operator.
The endomorphism on `A_L` and its distinguished kernel element are both
constructed in the proof, not supplied as hypotheses. -/
theorem cyclicGlobalOperator_singleRadical
    {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (g : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (hg : ∀ q, q ∈ Subgroup.zpowers g)
    (wp : A ⟶ A) (n : ℕ+) (xi : A.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hexponent : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      q ^ (n : ℕ) = 1) :
    ∃ a : (extensionFixedRepresentation A K L hLK hnormal).V,
      (∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
        (extensionFixedRepresentation A K L hLK hnormal).ρ q
            ((extensionFixedEndomorphism A K L hLK wp).hom a) =
          (extensionFixedEndomorphism A K L hLK wp).hom a) ∧
      representationStabilizer (extensionFixedRepresentation A K L hLK hnormal) a = ⊥ := by
  let xiL := extensionFixedKernelElement A K L hLK xi hxi_fixed
  apply cyclicOperator_singleRadical_of_normKernelVanishing
    A hAxiom K L hLK g hg (extensionFixedEndomorphism A K L hLK wp)
    n xiL
  · simpa [xiL, extensionFixedKernelElement_addOrderOf] using hxi_order
  · exact extensionFixedKernelElement_in_kernel
      A K L hLK wp xi hxi_fixed hxi_kernel
  · exact extensionFixedKernelElement_fixed A K L hLK xi hxi_fixed
  · exact hexponent

end
end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Abstract.KummerAbelianCyclicFactors
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace KummerTheory

open CyclicCohomology

/-!
# finite abelian Kummer theory, the finite abelian Kummer decomposition: cyclic factors of a finite abelian extension

The proof of the finite abelian Kummer decomposition reduces a finite abelian extension to cyclic
subextensions.  This file supplies the group-theoretic source for that step.
A finite commutative group is written as a finite product of cyclic `ZMod`
groups.  The kernels of its coordinate maps have trivial intersection.
Pulling those kernels back along a quotient map produces intermediate
subgroups whose quotients are finite cyclic and whose intersection is the
original normal subgroup.

No radical generators or field-lattice endpoint are asserted here.
-/

noncomputable section

section FiniteAbelianCyclicFactors

/-- Coordinate characters obtained from the structure theorem separate the
elements of a finite commutative group. -/
theorem finiteCommGroup_exists_jointlyFaithful_cyclic_factors
    (Q : Type*) [CommGroup Q] [Finite Q] :
    ∃ (ι : Type 0) (_ : Fintype ι) (m : ι → ℕ),
      (∀ i, 1 < m i) ∧
      ∃ f : ∀ i, Q →* Multiplicative (ZMod (m i)),
        (∀ i, Function.Surjective (f i)) ∧
        (⨅ i, MonoidHom.ker (f i)) = ⊥ := by
  obtain ⟨ι, hι, m, hm, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  let f : ∀ i, Q →* Multiplicative (ZMod (m i)) := fun i =>
    (Pi.evalMonoidHom (fun j => Multiplicative (ZMod (m j))) i).comp e
  refine ⟨ι, hι, m, hm, f, ?_, ?_⟩
  · intro i
    exact (Function.surjective_eval i).comp e.surjective
  · apply le_antisymm
    · intro x hx
      rw [Subgroup.mem_bot]
      apply e.injective
      ext i
      have hxi : x ∈ MonoidHom.ker (f i) :=
        (Subgroup.mem_iInf.mp hx) i
      simpa [f] using MonoidHom.mem_ker.mp hxi
    · exact bot_le

section Pullback

variable {P C : Type*} [Group P] [Group C]
  (H : Subgroup P) [H.Normal]

/-- Pull a quotient-factor kernel back to the original group. -/
def cyclicFactorSubgroup (f : (P ⧸ H) →* C) : Subgroup P :=
  MonoidHom.ker (f.comp (QuotientGroup.mk' H))

/-- The kernel subgroup attached to a cyclic quotient factor is normal. -/
instance cyclicFactorSubgroup_normal (f : (P ⧸ H) →* C) :
    (cyclicFactorSubgroup H f).Normal :=
  MonoidHom.normal_ker _

/-- The original normal subgroup lies in every pulled-back factor kernel. -/
theorem le_cyclicFactorSubgroup (f : (P ⧸ H) →* C) :
    H ≤ cyclicFactorSubgroup H f := by
  intro x hx
  rw [cyclicFactorSubgroup, MonoidHom.mem_ker, MonoidHom.comp_apply]
  have hmk : (x : P ⧸ H) = 1 :=
    (QuotientGroup.eq_one_iff (N := H) x).2 hx
  exact (congrArg f hmk).trans (map_one f)

/-- A surjective cyclic factor gives a cyclic quotient of the original
group by its pulled-back kernel. -/
theorem cyclic_cyclicFactorSubgroup_quotient
    [IsCyclic C] (f : (P ⧸ H) →* C) (hf : Function.Surjective f) :
    IsCyclic (P ⧸ cyclicFactorSubgroup H f) := by
  let F : P →* C := f.comp (QuotientGroup.mk' H)
  have hF : Function.Surjective F :=
    hf.comp (QuotientGroup.mk'_surjective H)
  let e : (P ⧸ MonoidHom.ker F) ≃* C :=
    QuotientGroup.quotientKerEquivOfSurjective F hF
  change IsCyclic (P ⧸ MonoidHom.ker F)
  exact (e.isCyclic).2 inferInstance

/-- If the cyclic factor is finite, so is the corresponding quotient. -/
theorem finite_cyclicFactorSubgroup_quotient
    [Finite C] (f : (P ⧸ H) →* C) (hf : Function.Surjective f) :
    Finite (P ⧸ cyclicFactorSubgroup H f) := by
  let F : P →* C := f.comp (QuotientGroup.mk' H)
  have hF : Function.Surjective F :=
    hf.comp (QuotientGroup.mk'_surjective H)
  let e : (P ⧸ MonoidHom.ker F) ≃* C :=
    QuotientGroup.quotientKerEquivOfSurjective F hF
  change Finite (P ⧸ MonoidHom.ker F)
  exact Finite.of_equiv C e.symm.toEquiv

variable {ι : Type*} {Cι : ι → Type*} [∀ i, Group (Cι i)]

/-- Jointly faithful quotient factors pull back to subgroups whose
intersection is exactly the original normal subgroup. -/
theorem iInf_cyclicFactorSubgroup_eq
    (f : ∀ i, (P ⧸ H) →* Cι i)
    (hfaithful : (⨅ i, MonoidHom.ker (f i)) = ⊥) :
    (⨅ i, cyclicFactorSubgroup H (f i)) = H := by
  apply le_antisymm
  · intro x hx
    have hq : (x : P ⧸ H) ∈ ⨅ i, MonoidHom.ker (f i) := by
      rw [Subgroup.mem_iInf]
      intro i
      exact (Subgroup.mem_iInf.mp hx) i
    rw [hfaithful, Subgroup.mem_bot] at hq
    exact (QuotientGroup.eq_one_iff x).1 hq
  · exact le_iInf fun i => le_cyclicFactorSubgroup H (f i)

end Pullback

end FiniteAbelianCyclicFactors

section ClosedCyclicSubextensions

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A closed abstract field subgroup `G_L` remains closed when regarded as
a subgroup of the larger abstract field subgroup `G_K`. -/
theorem extensionSubgroup_isClosed
    {G : Type*} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup) :
    IsClosed (extensionSubgroup (G := G) K L hLK : Set K.toSubgroup) := by
  change IsClosed ((fun x : K.toSubgroup => (x : G)) ⁻¹' (L : Set G))
  exact L.isClosed'.preimage continuous_subtype_val

variable [IsTopologicalGroup G]

/-- A pulled-back cyclic factor kernel is closed inside `G_K`: the finite
quotient by `G_L` is discrete, and the factor kernel is pulled back along the
continuous quotient map. -/
theorem cyclicFactorSubgroup_isClosed
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    IsClosed
      (cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f :
        Set K.toSubgroup) := by
  let H := extensionSubgroup (G := G) K L hLK
  let : IsClosed (H : Set K.toSubgroup) := extensionSubgroup_isClosed K L hLK
  change IsClosed
    ((QuotientGroup.mk' H) ⁻¹' (MonoidHom.ker f : Set (K.toSubgroup ⧸ H)))
  exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk

/-- The closed abstract intermediate field attached to one cyclic coordinate
factor of `G_K/G_L`. -/
def closedCyclicFactorSubgroup
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    ClosedSubgroup G where
  toSubgroup :=
    (cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f).map
      K.toSubgroup.subtype
  isClosed' := by
    change IsClosed
      ((fun x : K.toSubgroup => (x : G)) ''
        (cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f :
          Set K.toSubgroup))
    exact K.isClosed'.isClosedMap_subtype_val _
      (cyclicFactorSubgroup_isClosed K L hLK f)

/-- The cyclic-factor intermediate subgroup lies below the base subgroup
`G_K`. -/
theorem closedCyclicFactorSubgroup_le_base
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    (closedCyclicFactorSubgroup K L hLK f).toSubgroup ≤ K.toSubgroup := by
  rintro x ⟨y, hy, rfl⟩
  exact y.property

/-- The original subgroup `G_L` lies below every cyclic-factor intermediate
subgroup.  Finiteness is needed by the closed intermediate object itself:
it makes the quotient discrete, hence its pulled-back kernel closed. -/
theorem le_closedCyclicFactorSubgroup
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    L.toSubgroup ≤
      (closedCyclicFactorSubgroup (hfinite := hfinite) K L hLK f).toSubgroup := by
  intro x hx
  let y : K.toSubgroup := ⟨x, hLK hx⟩
  have hyH : y ∈ extensionSubgroup (G := G) K L hLK := by
    exact hx
  have hyS : y ∈ cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f :=
    le_cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f hyH
  exact ⟨y, hyS, rfl⟩

/-- Viewed inside `G_K`, the closed cyclic-factor subgroup has exactly the
pulled-back coordinate kernel as its extension subgroup. -/
theorem extensionSubgroup_closedCyclicFactorSubgroup_eq
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
        (closedCyclicFactorSubgroup_le_base K L hLK f) =
      cyclicFactorSubgroup (extensionSubgroup (G := G) K L hLK) f := by
  ext x
  simp [extensionSubgroup, closedCyclicFactorSubgroup]
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyx : y = x := Subtype.ext hxy
    simpa [hyx] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The extension subgroup of a closed cyclic factor is normal in `G_K`. -/
instance extensionSubgroup_closedCyclicFactorSubgroup_normal
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C) :
    (extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
      (closedCyclicFactorSubgroup_le_base K L hLK f)).Normal := by
  rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f]
  infer_instance

/-- The quotient attached to a surjective finite cyclic coordinate is
finite. -/
theorem finite_extensionSubgroup_closedCyclicFactorSubgroup_quotient
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C] [Finite C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C)
    (hf : Function.Surjective f) :
    Finite
      (K.toSubgroup ⧸
        extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
          (closedCyclicFactorSubgroup_le_base K L hLK f)) := by
  rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f]
  exact finite_cyclicFactorSubgroup_quotient
    (extensionSubgroup (G := G) K L hLK) f hf

/-- The quotient attached to a surjective cyclic coordinate is cyclic. -/
theorem cyclic_extensionSubgroup_closedCyclicFactorSubgroup_quotient
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C] [IsCyclic C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C)
    (hf : Function.Surjective f) :
    IsCyclic
      (K.toSubgroup ⧸
        extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
          (closedCyclicFactorSubgroup_le_base K L hLK f)) := by
  let e := QuotientGroup.quotientMulEquivOfEq
    (extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f)
  exact e.isCyclic.2
    (cyclic_cyclicFactorSubgroup_quotient
      (extensionSubgroup (G := G) K L hLK) f hf)

/-- An exponent bound on `G_K/G_L` descends to the quotient attached to a
closed cyclic coordinate. -/
theorem extensionSubgroup_closedCyclicFactorSubgroup_quotient_pow_eq_one
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    {C : Type*} [Group C]
    (f : (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK) →* C)
    {n : ℕ}
    (hexponent : ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK,
      q ^ n = 1) :
    ∀ q : K.toSubgroup ⧸
        extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
          (closedCyclicFactorSubgroup_le_base K L hLK f),
      q ^ n = 1 := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  change (QuotientGroup.mk'
      (extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
        (closedCyclicFactorSubgroup_le_base K L hLK f))) x ^ n = 1
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff (N :=
    extensionSubgroup (G := G) K (closedCyclicFactorSubgroup K L hLK f)
      (closedCyclicFactorSubgroup_le_base K L hLK f)) (x ^ n)).2
  rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK f]
  change f ((QuotientGroup.mk'
    (extensionSubgroup (G := G) K L hLK)) (x ^ n)) = 1
  rw [map_pow, hexponent, map_one]

end ClosedCyclicSubextensions

end
end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Abstract.KummerAbelianAssembly
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace KummerTheory

open CyclicCohomology

/-!
# finite abelian Kummer theory, the finite abelian Kummer decomposition: assembling cyclic radicals

This file connects elements produced in the invariant subtype `A_M` to the
ambient representation `A`.  A cyclic radical with trivial stabilizer in
`G_K / G_M` is fixed in the ambient module by exactly `G_M`.  Consequently,
a family of such radicals whose subgroups intersect in `G_L` generates the
abstract field `L` over `K`.
-/

noncomputable section

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

/-- Membership in `G_L`, regarded as a subgroup of `G_K`, is the same as
ambient membership in the closed subgroup `G_L`. -/
@[simp]
theorem mem_extensionSubgroup_iff
    {G : Type*} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    (k : K.toSubgroup) :
    k ∈ extensionSubgroup (G := G) K L hLK ↔ (k : G) ∈ L :=
  Iff.rfl

/-- The quotient action on an invariant subtype is the original ambient
action after choosing a representative in `G_K`. -/
@[simp]
theorem extensionFixedRepresentation_quotient_mk_apply_val
    (A : Rep ℤ G) (K M : ClosedSubgroup G)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K M hMK).Normal]
    (a : (extensionFixedRepresentation A K M hMK hnormal).V)
    (k : K.toSubgroup) :
    ((extensionFixedRepresentation A K M hMK hnormal).ρ
      ((QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k) a).1 =
      A.ρ k.1 a.1 := rfl

/-- If an element of `A_M` has trivial stabilizer under `G_K/G_M`, its
ambient value is fixed by `k : G_K` exactly when `k` belongs to `G_M`. -/
theorem extensionFixedRepresentation_val_fixed_iff_mem
    (A : Rep ℤ G) (K M : ClosedSubgroup G)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K M hMK).Normal]
    (a : (extensionFixedRepresentation A K M hMK hnormal).V)
    (hstabilizer :
      representationStabilizer (extensionFixedRepresentation A K M hMK hnormal) a = ⊥)
    (k : K.toSubgroup) :
    A.ρ k.1 a.1 = a.1 ↔
      k ∈ extensionSubgroup (G := G) K M hMK := by
  constructor
  · intro hk
    have hq :
        (QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k ∈
          representationStabilizer
            (extensionFixedRepresentation A K M hMK hnormal) a := by
      change
        (extensionFixedRepresentation A K M hMK hnormal).ρ
          ((QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k) a = a
      apply Subtype.ext
      exact hk
    have hq_one :
        (QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k = 1 := by
      rw [← Subgroup.mem_bot]
      rwa [← hstabilizer]
    exact (QuotientGroup.eq_one_iff k).1 hq_one
  · intro hk
    exact a.2 ⟨k, hk⟩

/-- Quotient-fixedness of the descended global operator says precisely that
the ambient value `wp(a)` is fixed by `G_K`. -/
theorem extensionFixedEndomorphism_fixed_val
    (A : Rep ℤ G) (K M : ClosedSubgroup G)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K M hMK).Normal]
    (wp : A ⟶ A)
    (a : (extensionFixedRepresentation A K M hMK hnormal).V)
    (hfixed : ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K M hMK,
      (extensionFixedRepresentation A K M hMK hnormal).ρ q
          ((extensionFixedEndomorphism A K M hMK wp).hom a) =
        (extensionFixedEndomorphism A K M hMK wp).hom a)
    (k : K.toSubgroup) :
    A.ρ k.1 (wp.hom a.1) = wp.hom a.1 := by
  have h := hfixed
    ((QuotientGroup.mk' (extensionSubgroup (G := G) K M hMK)) k)
  have hval := congrArg (fun x => x.1) h
  exact hval

/-- A family of faithful cyclic radicals generates `L` once the associated
subgroups intersect in `G_L`.  The generation conclusion is derived from
the radicals' stabilizers; it is not an input. -/
theorem closedSetFixingSubgroup_range_extensionFixed_eq
    [IsTopologicalGroup G]
    (A : Rep ℤ G) (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    {iota : Type*}
    (M : iota → ClosedSubgroup G)
    (hMK : ∀ i, (M i).toSubgroup ≤ K.toSubgroup)
    (hnormalM : ∀ i, (extensionSubgroup (G := G) K (M i) (hMK i)).Normal)
    (a : ∀ i,
      (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)).V)
    (hstabilizer : ∀ i,
      representationStabilizer
        (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)) (a i) = ⊥)
    (hintersect :
      (⨅ i, extensionSubgroup (G := G) K (M i) (hMK i)) =
        extensionSubgroup (G := G) K L hLK) :
    closedSetFixingSubgroup A hcontinuous K (Set.range fun i => (a i).1) = L := by
  ext sigma
  change sigma ∈
      closedSetFixingSubgroup A hcontinuous K (Set.range fun i => (a i).1) ↔
    sigma ∈ L
  rw [mem_closedSetFixingSubgroup_iff]
  constructor
  · rintro ⟨hsigmaK, hfix⟩
    let k : K.toSubgroup := ⟨sigma, hsigmaK⟩
    have hk_all : k ∈ ⨅ i, extensionSubgroup (G := G) K (M i) (hMK i) := by
      rw [Subgroup.mem_iInf]
      intro i
      apply (extensionFixedRepresentation_val_fixed_iff_mem
        A K (M i) (hMK i) (a i) (hstabilizer i) k).1
      exact hfix (a i).1 ⟨i, rfl⟩
    have hkL : k ∈ extensionSubgroup (G := G) K L hLK := by
      rw [← hintersect]
      exact hk_all
    exact (mem_extensionSubgroup_iff K L hLK k).1 hkL
  · intro hsigmaL
    have hsigmaK : sigma ∈ K := hLK hsigmaL
    refine ⟨hsigmaK, ?_⟩
    rintro _ ⟨i, rfl⟩
    let k : K.toSubgroup := ⟨sigma, hsigmaK⟩
    apply (extensionFixedRepresentation_val_fixed_iff_mem
      A K (M i) (hMK i) (a i) (hstabilizer i) k).2
    have hkL : k ∈ extensionSubgroup (G := G) K L hLK :=
      (mem_extensionSubgroup_iff K L hLK k).2 hsigmaL
    have hk_all : k ∈ ⨅ j, extensionSubgroup (G := G) K (M j) (hMK j) := by
      rw [hintersect]
      exact hkL
    exact (Subgroup.mem_iInf.mp hk_all) i

/-- Finite abelian endpoint of the forward direction of the finite abelian Kummer decomposition.

The finite abelian quotient is decomposed into cyclic coordinates.  The
global cyclic-operator theorem produces one radical for each coordinate;
their ambient values form a finite set `S`.  The conclusions say that
`wp(S)` is fixed by `G_K` (the abstract `Delta` inclusion) and that the
pointwise fixing subgroup of `S` is exactly `G_L` (the generation
`L = K(S)`). -/
theorem finiteAbelian_globalOperator_generators
    [IsTopologicalGroup G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    [IsMulCommutative
      (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    (wp : A ⟶ A) (n : ℕ+) (xi : A.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hexponent :
      ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK,
        q ^ (n : ℕ) = 1) :
    ∃ S : Set A.V,
      S.Finite ∧
      (∀ a, a ∈ S → ∀ k : K.toSubgroup,
        A.ρ k.1 (wp.hom a) = wp.hom a) ∧
      closedSetFixingSubgroup A hcontinuous K S = L := by
  obtain ⟨iota, hiota, m, _hm, f, hf, hfaithful⟩ :=
    open scoped IsMulCommutative in
    finiteCommGroup_exists_jointlyFaithful_cyclic_factors
      (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)
  let : Fintype iota := hiota
  let M : iota → ClosedSubgroup G := fun i =>
    closedCyclicFactorSubgroup K L hLK (f i)
  have hMK (i : iota) : (M i).toSubgroup ≤ K.toSubgroup := by
    exact closedCyclicFactorSubgroup_le_base K L hLK (f i)
  have hnormalM (i : iota) :
      (extensionSubgroup (G := G) K (M i) (hMK i)).Normal := by
    dsimp only [M]
    infer_instance
  have hfiniteM (i : iota) :
      Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) := by
    let : NeZero (m i) := ⟨(Nat.zero_lt_one.trans (_hm i)).ne'⟩
    exact finite_extensionSubgroup_closedCyclicFactorSubgroup_quotient
      K L hLK (f i) (hf i)
  have hcyclicM (i : iota) :
      IsCyclic
        (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) := by
    exact cyclic_extensionSubgroup_closedCyclicFactorSubgroup_quotient
      K L hLK (f i) (hf i)
  have hexponentM (i : iota) :
      ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i),
        q ^ (n : ℕ) = 1 := by
    exact extensionSubgroup_closedCyclicFactorSubgroup_quotient_pow_eq_one
      K L hLK (f i) hexponent
  have hexists (i : iota) :
      ∃ a : (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)).V,
        (∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i),
          (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)).ρ q
              ((extensionFixedEndomorphism A K (M i) (hMK i) wp).hom a) =
            (extensionFixedEndomorphism A K (M i) (hMK i) wp).hom a) ∧
        representationStabilizer
          (extensionFixedRepresentation A K (M i) (hMK i) (hnormalM i)) a = ⊥ := by
    let : (extensionSubgroup (G := G) K (M i) (hMK i)).Normal := hnormalM i
    let : Finite
        (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) :=
      hfiniteM i
    let : IsCyclic
        (K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i)) :=
      hcyclicM i
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α :=
      K.toSubgroup ⧸ extensionSubgroup (G := G) K (M i) (hMK i))
    exact cyclicGlobalOperator_singleRadical
      A hAxiom K (M i) (hMK i) g hg wp n xi hxi_order hxi_kernel hxi_fixed
        (hexponentM i)
  choose a hwp_fixed hstabilizer using hexists
  let S : Set A.V := Set.range fun i => (a i).1
  have hintersect :
      (⨅ i, extensionSubgroup (G := G) K (M i) (hMK i)) =
        extensionSubgroup (G := G) K L hLK := by
    change
      (⨅ i, extensionSubgroup (G := G) K
        (closedCyclicFactorSubgroup K L hLK (f i))
          (closedCyclicFactorSubgroup_le_base K L hLK (f i))) =
        extensionSubgroup (G := G) K L hLK
    simp_rw [extensionSubgroup_closedCyclicFactorSubgroup_eq K L hLK]
    exact iInf_cyclicFactorSubgroup_eq
      (extensionSubgroup (G := G) K L hLK) f hfaithful
  refine ⟨S, Set.finite_range _, ?_, ?_⟩
  · intro b hb k
    obtain ⟨i, rfl⟩ := hb
    exact extensionFixedEndomorphism_fixed_val
      A K (M i) (hMK i) wp (a i) (hwp_fixed i) k
  · exact closedSetFixingSubgroup_range_extensionFixed_eq
      A hcontinuous K L hLK M hMK hnormalM a hstabilizer hintersect

end
end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Abstract.KummerDelta
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace KummerTheory

open CyclicCohomology

/-!
# finite abelian Kummer theory, the finite abelian Kummer decomposition: the exact Delta

For an equivariant additive operator `wp`, the construction defines
`Delta = wp(A_L) ∩ A_K`.  Here fixed modules are represented as ambient
additive subgroups.  The finite abelian assembly supplies finitely many
elements in `wp⁻¹(Delta)` generating `L`; the reverse fixing inclusion uses
the construction datum that the kernel of `wp` is generated by its distinguished
element `xi`.
-/

noncomputable section

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

/-- Ambient coefficient elements fixed pointwise by a closed abstract field
subgroup. -/
def ambientFixedAddSubgroup (A : Rep ℤ G) (H : ClosedSubgroup G) :
    AddSubgroup A.V := by
  exact
    { carrier := {a | ∀ h : H.toSubgroup, A.ρ h.1 a = a}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb h
        rw [map_add, ha h, hb h]
      neg_mem' := by
        intro a ha h
        rw [map_neg, ha h] }

/-- Membership in the ambient fixed subgroup is equivalent to invariance under every
subgroup element. -/
@[simp]
theorem mem_ambientFixedAddSubgroup_iff
    (A : Rep ℤ G) (H : ClosedSubgroup G) (a : A.V) :
    a ∈ ambientFixedAddSubgroup A H ↔
      ∀ h : H.toSubgroup, A.ρ h.1 a = a :=
  Iff.rfl

/-- The `Delta = wp(A_L) ∩ A_K`, as an additive subgroup of the
ambient coefficient module. -/
def kummerDeltaAddSubgroup
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G) :
    AddSubgroup A.V :=
  (ambientFixedAddSubgroup A L).map
      (AddMonoidHom.ofClass wp.hom) ⊓
    ambientFixedAddSubgroup A K

/-- The radical set `wp⁻¹(Delta)` in the additive abstract model. -/
def kummerRadicalAddSubgroup
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G) :
    AddSubgroup A.V :=
  (kummerDeltaAddSubgroup A wp K L).comap
    (AddMonoidHom.ofClass wp.hom)

/-- The Kummer radical consists of fixed elements annihilated by the Kummer exponent. -/
@[simp]
theorem mem_kummerRadicalAddSubgroup_iff
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G) (a : A.V) :
    a ∈ kummerRadicalAddSubgroup A wp K L ↔
      wp.hom a ∈ kummerDeltaAddSubgroup A wp K L :=
  Iff.rfl

/-- If `ker(wp)` is generated by the `G_K`-fixed element `xi`, every member
of `wp⁻¹(wp(A_L) ∩ A_K)` is fixed by `G_L`.  Only the inclusion
`ker(wp) ≤ ℤ xi` is needed for this direction. -/
theorem kummerRadical_fixed_of_ker_le_zmultiples
    (A : Rep ℤ G) (wp : A ⟶ A) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (xi : A.V)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hker : AddMonoidHom.ker (AddMonoidHom.ofClass wp.hom) ≤
      AddSubgroup.zmultiples xi)
    {a : A.V} (ha : a ∈ kummerRadicalAddSubgroup A wp K L)
    (l : L.toSubgroup) :
    A.ρ l.1 a = a := by
  have haDelta : wp.hom a ∈ kummerDeltaAddSubgroup A wp K L := ha
  have haImage : wp.hom a ∈
      (ambientFixedAddSubgroup A L).map
        (AddMonoidHom.ofClass wp.hom) :=
    haDelta.1
  obtain ⟨b, hb_fixed, hba⟩ := haImage
  have hba' : wp.hom b = wp.hom a := hba
  have hd_ker : a - b ∈
      AddMonoidHom.ker (AddMonoidHom.ofClass wp.hom) := by
    rw [AddMonoidHom.mem_ker]
    change wp.hom (a - b) = 0
    rw [map_sub, ← hba', sub_self]
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hker hd_ker)
  have hd_fixed : A.ρ l.1 (a - b) = a - b := by
    rw [← hz, map_zsmul, hxi_fixed ⟨l, hLK l.property⟩]
  have hb : A.ρ l.1 b = b :=
    (mem_ambientFixedAddSubgroup_iff A L b).1 hb_fixed l
  calc
    A.ρ l.1 a = A.ρ l.1 ((a - b) + b) := by rw [sub_add_cancel]
    _ = A.ρ l.1 (a - b) + A.ρ l.1 b := by rw [map_add]
    _ = (a - b) + b := by rw [hd_fixed, hb]
    _ = a := sub_add_cancel a b

/-- Exact finite-abelian Delta endpoint of the finite abelian Kummer decomposition:
`L = K(wp⁻¹(wp(A_L) ∩ A_K))`.

The cyclic factors, their radical generators, and the inclusion of those
generators in `wp⁻¹(Delta)` are constructed in the proof.  The only
additional operator datum beyond the finite assembly is the kernel
generation condition. -/
theorem finiteAbelian_kummerRadical_fixingSubgroup_eq
    [IsTopologicalGroup G]
    (A : Rep ℤ G) (hAxiom : SatisfiesCyclicNormKernelVanishing A)
    (hcontinuous : IsContinuousDiscreteRepresentation A)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup (G := G) K L hLK).Normal]
    [hfinite : Finite (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    [IsMulCommutative
      (K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK)]
    (wp : A ⟶ A) (n : ℕ+) (xi : A.V)
    (hxi_order : addOrderOf xi = (n : ℕ))
    (hxi_kernel : wp.hom xi = 0)
    (hxi_fixed : ∀ k : K.toSubgroup, A.ρ k.1 xi = xi)
    (hker : AddMonoidHom.ker (AddMonoidHom.ofClass wp.hom) ≤
      AddSubgroup.zmultiples xi)
    (hexponent :
      ∀ q : K.toSubgroup ⧸ extensionSubgroup (G := G) K L hLK,
        q ^ (n : ℕ) = 1) :
    closedSetFixingSubgroup A hcontinuous K
      (kummerRadicalAddSubgroup A wp K L : Set A.V) = L := by
  obtain ⟨S, _hSfinite, hwp_fixed, hgenerate⟩ :=
    finiteAbelian_globalOperator_generators
      A hAxiom hcontinuous K L hLK wp n xi hxi_order hxi_kernel hxi_fixed
        hexponent
  have hSpreimage : S ⊆ (kummerRadicalAddSubgroup A wp K L : Set A.V) := by
    intro a ha
    change a ∈ kummerRadicalAddSubgroup A wp K L
    apply (mem_kummerRadicalAddSubgroup_iff A wp K L a).2
    constructor
    · refine ⟨a, ?_, rfl⟩
      rw [← hgenerate]
      intro l
      exact (mem_closedSetFixingSubgroup_iff A hcontinuous K S l.1).1
        l.property |>.2 a ha
    · exact hwp_fixed a ha
  ext sigma
  change sigma ∈ closedSetFixingSubgroup A hcontinuous K
      (kummerRadicalAddSubgroup A wp K L : Set A.V) ↔ sigma ∈ L
  constructor
  · intro hsigma
    have hdata :=
      (mem_closedSetFixingSubgroup_iff A hcontinuous K
        (kummerRadicalAddSubgroup A wp K L : Set A.V) sigma).1 hsigma
    have hsigmaS : sigma ∈ closedSetFixingSubgroup A hcontinuous K S :=
      (mem_closedSetFixingSubgroup_iff A hcontinuous K S sigma).2
        ⟨hdata.1, fun a ha => hdata.2 a (hSpreimage ha)⟩
    rwa [hgenerate] at hsigmaS
  · intro hsigmaL
    apply (mem_closedSetFixingSubgroup_iff A hcontinuous K
      (kummerRadicalAddSubgroup A wp K L : Set A.V) sigma).2
    refine ⟨hLK hsigmaL, ?_⟩
    intro a ha
    exact kummerRadical_fixed_of_ker_le_zmultiples
      A wp K L hLK xi hxi_fixed hker ha ⟨sigma, hsigmaL⟩

end
end KummerTheory

end

-- Begin source: GaloisCohomology.Cyclic.TateH0.Invariants
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Invariant units

The actual invariant submodule of the unit representation, together with its
arithmetic identification with the units of the base field.
-/

namespace CyclicCohomology

noncomputable section

/-- The actual invariant submodule of the unit representation `Lˣ` under `Gal(L/K)`. -/
def unitsInvariantSubmodule (K L : Type) [Field K] [Field L] [Algebra K L] :
    Submodule ℤ (Additive Lˣ) :=
  (Rep.ofAlgebraAutOnUnits K L).ρ.invariants

 noncomputable def invariantUnitToBaseUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) : Kˣ := by
  classical
  let y : Lˣ := Additive.toMul (x : Additive Lˣ)
  have hfixed : ∀ σ : Gal(L/K), σ (y : L) = (y : L) := by
    intro σ
    have h :=
      congrArg (fun z : Additive Lˣ => ((Additive.toMul z : Lˣ) : L)) (x.property σ)
    have hρ :
        (Rep.ofAlgebraAutOnUnits K L).ρ σ (x : Additive Lˣ) =
          Additive.ofMul
            (Units.mapEquiv σ.toMulEquiv (Additive.toMul (x : Additive Lˣ))) :=
      rfl
    rw [hρ] at h
    simpa [y] using h
  have hmem : (y : L) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (y : L)).2 hfixed
  let a : K := Classical.choose hmem
  have ha : algebraMap K L a = (y : L) := Classical.choose_spec hmem
  have ha0 : a ≠ 0 := by
    intro hzero
    exact y.ne_zero (by rw [← ha, hzero, map_zero])
  exact ⟨a, a⁻¹, by simp [ha0], by simp [ha0]⟩

 lemma invariantUnitToBaseUnit_spec (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) :
    algebraMap K L (invariantUnitToBaseUnit K L x : K) =
      ((Additive.toMul (x : Additive Lˣ) : Lˣ) : L) := by
  classical
  let y : Lˣ := Additive.toMul (x : Additive Lˣ)
  have hfixed : ∀ σ : Gal(L/K), σ (y : L) = (y : L) := by
    intro σ
    have h :=
      congrArg (fun z : Additive Lˣ => ((Additive.toMul z : Lˣ) : L)) (x.property σ)
    have hρ :
        (Rep.ofAlgebraAutOnUnits K L).ρ σ (x : Additive Lˣ) =
          Additive.ofMul
            (Units.mapEquiv σ.toMulEquiv (Additive.toMul (x : Additive Lˣ))) :=
      rfl
    rw [hρ] at h
    simpa [y] using h
  have hmem : (y : L) ∈ Set.range (algebraMap K L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (y : L)).2 hfixed
  change algebraMap K L (Classical.choose hmem) = (y : L)
  exact Classical.choose_spec hmem

 noncomputable def baseUnitToInvariantUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] (x : Kˣ) : unitsInvariantSubmodule K L where
  val := Additive.ofMul (Units.map (algebraMap K L).toMonoidHom x)
  property := by
    intro σ
    change
      Additive.ofMul
          (Units.mapEquiv σ.toMulEquiv (Units.map (algebraMap K L).toMonoidHom x)) =
        Additive.ofMul (Units.map (algebraMap K L).toMonoidHom x)
    apply Additive.ofMul.injective
    ext
    simp

 lemma invariantUnitToBaseUnit_baseUnitToInvariantUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : Kˣ) :
    invariantUnitToBaseUnit K L (baseUnitToInvariantUnit K L x) = x := by
  ext
  apply FaithfulSMul.algebraMap_injective K L
  rw [invariantUnitToBaseUnit_spec]
  rfl

 lemma baseUnitToInvariantUnit_invariantUnitToBaseUnit (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) :
    baseUnitToInvariantUnit K L (invariantUnitToBaseUnit K L x) = x := by
  apply Subtype.ext
  apply Additive.ofMul.injective
  ext
  exact invariantUnitToBaseUnit_spec K L x

/-- The canonical additive equivalence `(Lˣ)^Gal(L/K) ≃ Kˣ` for finite Galois extensions. -/
noncomputable def invariantsUnitsAddEquivBaseUnits (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    unitsInvariantSubmodule K L ≃+ Additive Kˣ where
  toFun := fun x => Additive.ofMul (invariantUnitToBaseUnit K L x)
  invFun := fun x => baseUnitToInvariantUnit K L (Additive.toMul x)
  left_inv := baseUnitToInvariantUnit_invariantUnitToBaseUnit K L
  right_inv := by
    intro x
    apply Additive.ofMul.injective
    exact invariantUnitToBaseUnit_baseUnitToInvariantUnit K L (Additive.toMul x)
  map_add' := by
    intro x y
    apply Additive.ofMul.injective
    change
      invariantUnitToBaseUnit K L (x + y) =
        invariantUnitToBaseUnit K L x * invariantUnitToBaseUnit K L y
    ext
    apply FaithfulSMul.algebraMap_injective K L
    change
      algebraMap K L (invariantUnitToBaseUnit K L (x + y) : K) =
        algebraMap K L
          ((invariantUnitToBaseUnit K L x : K) *
            (invariantUnitToBaseUnit K L y : K))
    rw [map_mul, invariantUnitToBaseUnit_spec,
      invariantUnitToBaseUnit_spec, invariantUnitToBaseUnit_spec]
    rfl

/-- The canonical linear equivalence `(Lˣ)^Gal(L/K) ≃ Kˣ` for finite Galois extensions. -/
noncomputable def invariantsUnitsEquivBaseUnits (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    unitsInvariantSubmodule K L ≃ₗ[ℤ] Additive Kˣ :=
  (invariantsUnitsAddEquivBaseUnits K L).toIntLinearEquiv

/-- Restricting an invariant unit and re-embedding its value recovers the
underlying extension-field unit. -/
lemma invariantsUnitsAddEquivBaseUnits_spec (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (x : unitsInvariantSubmodule K L) :
    algebraMap K L
        ((Additive.toMul (invariantsUnitsAddEquivBaseUnits K L x) : Kˣ) : K) =
      ((Additive.toMul (x : Additive Lˣ) : Lˣ) : L) := by
  exact invariantUnitToBaseUnit_spec K L x

end
end CyclicCohomology

end

-- Begin source: GaloisCohomology.Cyclic.GaloisCohomology
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace CyclicCohomology

/-!
# Cyclic Tate low-degree boundary

For a finite cyclic group generated by `g`, mathlib computes odd group
cohomology using `Rep.FiniteCyclicGroup.subCompNormHom A g`.  The canonical
boundary comparison identifies that short-complex homology with
`tateCohomology A (-1)`.

This file applies that comparison to unit representations.  The resulting
objects are mathlib's Tate cohomology objects directly; no parallel
low-degree model is introduced.
-/

noncomputable section

open CategoryTheory

private theorem zpowers_eq_top_of_forall_mem_zpowers {G : Type} [Group G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    Subgroup.zpowers g = ⊤ := by
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact hg x

 theorem isCyclic_of_forall_mem_zpowers {G : Type} [Group G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    IsCyclic G := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  exact ⟨g, zpowers_eq_top_of_forall_mem_zpowers g hg⟩

/-- Low-degree Tate periodicity in degree one:
for a finite cyclic group, `H¹(G,A)` is canonically isomorphic to mathlib's
degree-minus-one Tate cohomology. -/
noncomputable def cyclic_H1_iso_HminusOne {k G : Type} [CommRing k] [Group G]
    [Fintype G] (A : Rep k G) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    groupCohomology A 1 ≅ tateCohomology A (-1) := by
  letI : IsCyclic G := isCyclic_of_forall_mem_zpowers g hg
  letI : CommGroup G := IsCyclic.commGroup (α := G)
  exact Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g hg 1 (by decide) ≪≫
    (TateCohomology.isoFiniteCyclicNegOne A g hg).symm

/-- The cyclic low-degree comparison for the unit representation. -/
noncomputable def unitsH1IsoTateHminusOne (K L : Type) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (g : Gal(L / K))
    (hg : ∀ x : Gal(L / K), x ∈ Subgroup.zpowers g) :
    groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L) ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1) :=
  cyclic_H1_iso_HminusOne (Rep.ofAlgebraAutOnUnits K L) g hg

/-- Hilbert 90 transported through the cyclic `H¹ ≅ H^{-1}` comparison.
This is low-degree cyclic Tate cohomology for the coefficient group `Lˣ`: the vanishing of
`H¹(G,Lˣ)` gives the vanishing of `H^{-1}(G,Lˣ)`. -/
theorem hilbert90_unitsTateHminusOne_isZero (K L : Type) [Field K]
    [Field L] [Algebra K L] [FiniteDimensional K L] (g : Gal(L / K))
    (hg : ∀ x : Gal(L / K), x ∈ Subgroup.zpowers g) :
    CategoryTheory.Limits.IsZero
      (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) := by
  have hzero :
      CategoryTheory.Limits.IsZero
        (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L)) := by
    let _ := groupCohomology.H1ofAutOnUnitsUnique K L
    exact ModuleCat.isZero_of_subsingleton _
  exact hzero.of_iso
    (unitsH1IsoTateHminusOne K L g hg).symm

end
end CyclicCohomology

end

-- Begin source: GaloisCohomology.Cyclic.Herbrand.HerbrandFiniteness
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace CyclicCohomology

/-!
# Finiteness in the Herbrand exact hexagon

This file supplies the finiteness clause in Herbrand-quotient multiplicativity:
for a short exact sequence of modules over a finite cyclic group, if the Herbrand
quotients of any two terms are defined, then the quotient of the third term is
defined as well.
-/

noncomputable section

namespace ProfiniteCohomology
namespace Herbrand

open CategoryTheory

universe uG uA

variable {G A B C : Type}
variable [Group G] [Fintype G] [CommGroup A] [CommGroup B] [CommGroup C]
variable [MulDistribMulAction G A] [MulDistribMulAction G B]
  [MulDistribMulAction G C]

/-- The condition that the Herbrand quotient of `A` is defined. -/
def HerbrandQuotientDefined (G : Type uG) (A : Type uA)
    [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]
    (σ : G) : Prop :=
  Finite (HerbrandH0 G A) ∧ Finite (HerbrandHMinusOne G A σ)

/-- In an exact pair `X → Y → Z`, finiteness of `X` and `Z` forces
finiteness of `Y`. -/
private theorem finite_middle_of_exact
    {X Y Z : Type}
    [Group X] [Group Y] [Group Z]
    (f : X →* Y) (g : Y →* Z) (hexact : MonoidHom.range f = MonoidHom.ker g)
    [Finite X] [Finite Z] :
    Finite Y := by
  apply g.finite_iff_finite_ker_range.mpr
  constructor
  · let : Finite (MonoidHom.range f) :=
      Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    rw [← hexact]
    infer_instance
  · infer_instance

private theorem finite_middle_of_moduleCat_exact
    {X Y Z : ModuleCat.{0} ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hexact : Function.Exact f g)
    [Finite X] [Finite Z] :
    Finite Y := by
  let fm : Multiplicative X →* Multiplicative Y :=
    f.hom.toAddMonoidHom.toMultiplicative
  let gm : Multiplicative Y →* Multiplicative Z :=
    g.hom.toAddMonoidHom.toMultiplicative
  exact finite_middle_of_exact
    (X := Multiplicative X) (Y := Multiplicative Y)
    (Z := Multiplicative Z) fm gm
    (mulExact_of_moduleCat_exact f g hexact).monoidHom_ker_eq.symm

 noncomputable def tateHOneIsoHerbrandHMinusOne
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    tateCohomology (Rep.ofMulDistribMulAction G A) 1 ≅
      ModuleCat.of ℤ (Additive (HerbrandHMinusOne G A σ)) := by
  letI : IsCyclic G := ⟨⟨σ, hgen⟩⟩
  letI : CommGroup G := IsCyclic.commGroup
  let M := Rep.ofMulDistribMulAction G A
  exact
    (TateCohomology.isoGroupCohomology 1).app M ≪≫
      Rep.FiniteCyclicGroup.groupCohomologyIsoOdd
        M σ hgen 1 (by simp) ≪≫
      (TateCohomology.isoFiniteCyclicNegOne M σ hgen).symm ≪≫
      tateHMinusOneIsoHerbrandHMinusOne σ hgen

 noncomputable def tateHMinusTwoIsoHerbrandH0
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    tateCohomology (Rep.ofMulDistribMulAction G A) (-2) ≅
      ModuleCat.of ℤ (Additive (HerbrandH0 G A)) := by
  classical
  letI : IsCyclic G := ⟨⟨σ, hgen⟩⟩
  letI : CommGroup G := IsCyclic.commGroup
  let M := Rep.ofMulDistribMulAction G A
  exact
    (TateCohomology.isoGroupHomology (-2) 1 (by norm_num)).app M ≪≫
      Rep.FiniteCyclicGroup.groupHomologyIsoOdd
        M σ hgen 1 (by simp) ≪≫
      (TateCohomology.isoFiniteCyclicZero M σ hgen).symm ≪≫
      tateH0IsoHerbrandH0

/-- Herbrand-quotient multiplicativity, finiteness transfer from the first and third terms to
the middle term. -/
theorem herbrandQuotientDefined_middle_of_left_right
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hA : HerbrandQuotientDefined G A σ)
    (hC : HerbrandQuotientDefined G C σ) :
    HerbrandQuotientDefined G B σ := by
  let : Finite (HerbrandH0 G A) := hA.1
  let : Finite (HerbrandHMinusOne G A σ) := hA.2
  let : Finite (HerbrandH0 G C) := hC.1
  let : Finite (HerbrandHMinusOne G C σ) := hC.2
  let S := equivariantShortComplex i j hi hj hker
  have hS : S.ShortExact :=
    equivariantShortComplex_shortExact
      i j hi hj hker hinj hsurj
  let : Finite (tateCohomology S.X₁ (-1)) :=
    finite_source_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := A) σ hgen)
  let : Finite (tateCohomology S.X₃ (-1)) :=
    finite_source_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := C) σ hgen)
  have hminusTate : Finite (tateCohomology S.X₂ (-1)) :=
    finite_middle_of_moduleCat_exact
      ((tateCohomologyFunctor (-1)).map S.f)
      ((tateCohomologyFunctor (-1)).map S.g)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((TateCohomology.map_tateComplexFunctor_shortExact hS)
          |>.homology_exact₂ (-1)))
  have hminus : Finite (HerbrandHMinusOne G B σ) := by
    let :
        Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction G B) (-1)) := by
      change Finite (tateCohomology S.X₂ (-1))
      exact hminusTate
    exact finite_target_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := B) σ hgen)
  let : Finite (tateCohomology S.X₁ 0) :=
    finite_source_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := A))
  let : Finite (tateCohomology S.X₃ 0) :=
    finite_source_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := C))
  have hzeroTate : Finite (tateCohomology S.X₂ 0) :=
    finite_middle_of_moduleCat_exact
      ((tateCohomologyFunctor 0).map S.f)
      ((tateCohomologyFunctor 0).map S.g)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((TateCohomology.map_tateComplexFunctor_shortExact hS)
          |>.homology_exact₂ 0))
  have hzero : Finite (HerbrandH0 G B) := by
    let :
        Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction G B) 0) := by
      change Finite (tateCohomology S.X₂ 0)
      exact hzeroTate
    exact finite_target_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := B))
  exact ⟨hzero, hminus⟩

/-- Herbrand-quotient multiplicativity, finiteness transfer from the first and middle terms to
the third term. -/
theorem herbrandQuotientDefined_right_of_left_middle
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hA : HerbrandQuotientDefined G A σ)
    (hB : HerbrandQuotientDefined G B σ) :
    HerbrandQuotientDefined G C σ := by
  let : Finite (HerbrandH0 G A) := hA.1
  let : Finite (HerbrandHMinusOne G A σ) := hA.2
  let : Finite (HerbrandH0 G B) := hB.1
  let : Finite (HerbrandHMinusOne G B σ) := hB.2
  let S := equivariantShortComplex i j hi hj hker
  have hS : S.ShortExact :=
    equivariantShortComplex_shortExact
      i j hi hj hker hinj hsurj
  let : Finite (tateCohomology S.X₂ (-1)) :=
    finite_source_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := B) σ hgen)
  have hA0 : Finite (tateCohomology S.X₁ 0) :=
    finite_source_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := A))
  let : Finite (tateCohomology S.X₁ ((-1) + 1)) := by
    norm_num
    exact hA0
  have hminusTate : Finite (tateCohomology S.X₃ (-1)) :=
    finite_middle_of_moduleCat_exact
      ((tateCohomologyFunctor (-1)).map S.g)
      (TateCohomology.δ hS (-1))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TateCohomology.exact₃ hS (-1)))
  have hminus : Finite (HerbrandHMinusOne G C σ) := by
    let :
        Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction G C) (-1)) := by
      change Finite (tateCohomology S.X₃ (-1))
      exact hminusTate
    exact finite_target_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := C) σ hgen)
  let : Finite (tateCohomology S.X₂ 0) :=
    finite_source_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := B))
  have hA1 : Finite (tateCohomology S.X₁ 1) :=
    finite_source_of_moduleIso
      (tateHOneIsoHerbrandHMinusOne
        (G := G) (A := A) σ hgen)
  let : Finite (tateCohomology S.X₁ (0 + 1)) := by
    norm_num
    exact hA1
  have hzeroTate : Finite (tateCohomology S.X₃ 0) :=
    finite_middle_of_moduleCat_exact
      ((tateCohomologyFunctor 0).map S.g)
      (TateCohomology.δ hS 0)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TateCohomology.exact₃ hS 0))
  have hzero : Finite (HerbrandH0 G C) := by
    let :
        Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction G C) 0) := by
      change Finite (tateCohomology S.X₃ 0)
      exact hzeroTate
    exact finite_target_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := C))
  exact ⟨hzero, hminus⟩

/-- Herbrand-quotient multiplicativity, finiteness transfer from the middle and third terms to
the first term. -/
theorem herbrandQuotientDefined_left_of_middle_right
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (hB : HerbrandQuotientDefined G B σ)
    (hC : HerbrandQuotientDefined G C σ) :
    HerbrandQuotientDefined G A σ := by
  let : Finite (HerbrandH0 G B) := hB.1
  let : Finite (HerbrandHMinusOne G B σ) := hB.2
  let : Finite (HerbrandH0 G C) := hC.1
  let : Finite (HerbrandHMinusOne G C σ) := hC.2
  let S := equivariantShortComplex i j hi hj hker
  have hS : S.ShortExact :=
    equivariantShortComplex_shortExact
      i j hi hj hker hinj hsurj
  let : Finite (tateCohomology S.X₃ (-2)) :=
    finite_source_of_moduleIso
      (tateHMinusTwoIsoHerbrandH0
        (G := G) (A := C) σ hgen)
  have hBminus : Finite (tateCohomology S.X₂ (-1)) :=
    finite_source_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := B) σ hgen)
  let : Finite ((tateCohomologyFunctor ((-2) + 1)).obj S.X₂) := by
    norm_num
    exact hBminus
  have hminusTate :
      Finite (tateCohomology S.X₁ ((-2) + 1)) :=
    finite_middle_of_moduleCat_exact
      (TateCohomology.δ hS (-2))
      ((tateCohomologyFunctor ((-2) + 1)).map S.f)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TateCohomology.exact₁ hS (-2)))
  have hminus : Finite (HerbrandHMinusOne G A σ) := by
    let :
        Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction G A) (-1)) := by
      norm_num at hminusTate ⊢
      exact hminusTate
    exact finite_target_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := A) σ hgen)
  let : Finite (tateCohomology S.X₃ (-1)) :=
    finite_source_of_moduleIso
      (tateHMinusOneIsoHerbrandHMinusOne
        (G := G) (A := C) σ hgen)
  let : Finite (tateCohomology S.X₂ 0) :=
    finite_source_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := B))
  have hzeroTate : Finite (tateCohomology S.X₁ 0) :=
    finite_middle_of_moduleCat_exact
      (TateCohomology.δ hS (-1))
      ((tateCohomologyFunctor 0).map S.f)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TateCohomology.exact₁ hS (-1)))
  have hzero : Finite (HerbrandH0 G A) := by
    let :
        Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction G A) 0) := by
      change Finite (tateCohomology S.X₁ 0)
      exact hzeroTate
    exact finite_target_of_moduleIso
      (tateH0IsoHerbrandH0 (G := G) (A := A))
  exact ⟨hzero, hminus⟩

/-- Herbrand-quotient multiplicativity, the complete "any two imply the third" finiteness
statement for a short exact sequence. -/
theorem herbrandQuotientDefined_anyTwo
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    (HerbrandQuotientDefined G A σ ∧ HerbrandQuotientDefined G B σ →
        HerbrandQuotientDefined G C σ) ∧
      (HerbrandQuotientDefined G A σ ∧ HerbrandQuotientDefined G C σ →
        HerbrandQuotientDefined G B σ) ∧
      (HerbrandQuotientDefined G B σ ∧ HerbrandQuotientDefined G C σ →
        HerbrandQuotientDefined G A σ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hA, hB⟩
    exact herbrandQuotientDefined_right_of_left_middle
      i j hi hj hker hinj hsurj σ hgen hA hB
  · rintro ⟨hA, hC⟩
    exact herbrandQuotientDefined_middle_of_left_right
      i j hi hj hker hinj hsurj σ hgen hA hC
  · rintro ⟨hB, hC⟩
    exact herbrandQuotientDefined_left_of_middle_right
      i j hi hj hker hinj hsurj σ hgen hB hC

/-- Herbrand-quotient multiplicativity, Herbrand-quotient multiplicativity once the three
quotients are defined. -/
theorem herbrandQuotient_multiplicative_of_shortExact
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    [Finite (HerbrandH0 G A)] [Finite (HerbrandHMinusOne G A σ)]
    [Finite (HerbrandH0 G B)] [Finite (HerbrandHMinusOne G B σ)]
    [Finite (HerbrandH0 G C)] [Finite (HerbrandHMinusOne G C σ)] :
    herbrandQuotient (G := G) (A := B) σ =
      herbrandQuotient (G := G) (A := A) σ *
        herbrandQuotient (G := G) (A := C) σ :=
  herbrandQuotient_exact_multiplicative
    i j hi hj hker hinj hsurj σ hgen

/-- Herbrand-quotient multiplicativity in its first two-defined form: if the quotients of `A`
and `C` are defined, the quotient of `B` is defined and multiplicativity
holds for that induced finiteness witness. -/
theorem herbrandQuotient_multiplicative_of_left_right_defined
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    [Finite (HerbrandH0 G A)] [Finite (HerbrandHMinusOne G A σ)]
    [Finite (HerbrandH0 G C)] [Finite (HerbrandHMinusOne G C σ)] :
    ∃ hB : HerbrandQuotientDefined G B σ,
      @herbrandQuotient G B _ _ _ _ σ hB.1 hB.2 =
        herbrandQuotient (G := G) (A := A) σ *
          herbrandQuotient (G := G) (A := C) σ := by
  let hA : HerbrandQuotientDefined G A σ := ⟨inferInstance, inferInstance⟩
  let hC : HerbrandQuotientDefined G C σ := ⟨inferInstance, inferInstance⟩
  let hB := herbrandQuotientDefined_middle_of_left_right
    i j hi hj hker hinj hsurj σ hgen hA hC
  refine ⟨hB, ?_⟩
  let : Finite (HerbrandH0 G B) := hB.1
  let : Finite (HerbrandHMinusOne G B σ) := hB.2
  exact herbrandQuotient_multiplicative_of_shortExact
    i j hi hj hker hinj hsurj σ hgen

/-- Herbrand-quotient multiplicativity in its second two-defined form: if the quotients of `A`
and `B` are defined, the quotient of `C` is defined and multiplicativity
holds for that induced finiteness witness. -/
theorem herbrandQuotient_multiplicative_of_left_middle_defined
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    [Finite (HerbrandH0 G A)] [Finite (HerbrandHMinusOne G A σ)]
    [Finite (HerbrandH0 G B)] [Finite (HerbrandHMinusOne G B σ)] :
    ∃ hC : HerbrandQuotientDefined G C σ,
      herbrandQuotient (G := G) (A := B) σ =
        herbrandQuotient (G := G) (A := A) σ *
          @herbrandQuotient G C _ _ _ _ σ hC.1 hC.2 := by
  let hA : HerbrandQuotientDefined G A σ := ⟨inferInstance, inferInstance⟩
  let hB : HerbrandQuotientDefined G B σ := ⟨inferInstance, inferInstance⟩
  let hC := herbrandQuotientDefined_right_of_left_middle
    i j hi hj hker hinj hsurj σ hgen hA hB
  refine ⟨hC, ?_⟩
  let : Finite (HerbrandH0 G C) := hC.1
  let : Finite (HerbrandHMinusOne G C σ) := hC.2
  exact herbrandQuotient_multiplicative_of_shortExact
    i j hi hj hker hinj hsurj σ hgen

/-- Herbrand-quotient multiplicativity in its third two-defined form: if the quotients of `B`
and `C` are defined, the quotient of `A` is defined and multiplicativity
holds for that induced finiteness witness. -/
theorem herbrandQuotient_multiplicative_of_middle_right_defined
    (i : A →* B) (j : B →* C)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a)
    (hj : ∀ (g : G) (b : B), j (g • b) = g • j b)
    (hker : ∀ b : B, j b = 1 ↔ ∃ a : A, i a = b)
    (hinj : Function.Injective i)
    (hsurj : ∀ c : C, ∃ b : B, j b = c)
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ)
    [Finite (HerbrandH0 G B)] [Finite (HerbrandHMinusOne G B σ)]
    [Finite (HerbrandH0 G C)] [Finite (HerbrandHMinusOne G C σ)] :
    ∃ hA : HerbrandQuotientDefined G A σ,
      herbrandQuotient (G := G) (A := B) σ =
        @herbrandQuotient G A _ _ _ _ σ hA.1 hA.2 *
          herbrandQuotient (G := G) (A := C) σ := by
  let hB : HerbrandQuotientDefined G B σ := ⟨inferInstance, inferInstance⟩
  let hC : HerbrandQuotientDefined G C σ := ⟨inferInstance, inferInstance⟩
  let hA := herbrandQuotientDefined_left_of_middle_right
    i j hi hj hker hinj hsurj σ hgen hB hC
  refine ⟨hA, ?_⟩
  let : Finite (HerbrandH0 G A) := hA.1
  let : Finite (HerbrandHMinusOne G A σ) := hA.2
  exact herbrandQuotient_multiplicative_of_shortExact
    i j hi hj hker hinj hsurj σ hgen

/-- Herbrand-quotient multiplicativity, the finite-module case. -/
theorem herbrandQuotient_eq_one_of_finite_module
    (σ : G) (hgen : ∀ g : G, g ∈ Subgroup.zpowers σ) [Finite A] :
    herbrandQuotient (G := G) (A := A) σ = 1 :=
  herbrandQuotient_finite_module_eq_one σ hgen

end Herbrand
end ProfiniteCohomology

end
end CyclicCohomology

end

-- Begin source: GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.EquivariantEquiv
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Low-degree Tate cohomology under equivariant equivalences

An equivariant multiplicative equivalence identifies fixed elements, norm
kernels, norm images, and augmentation images.  Consequently it induces
equivalences on the concrete low-degree Tate cohomology groups and preserves
the Herbrand quotient.

These transport results let calculations made on field units or local
coordinates be applied to their actual images inside idele groups without
introducing comparison assumptions.
-/

noncomputable section

namespace CyclicCohomology

open CyclicCohomology.ProfiniteCohomology.Herbrand

universe uG uA uB

variable {G : Type uG} {A : Type uA} {B : Type uB}
    [Group G] [Fintype G]
    [CommGroup A] [CommGroup B]
    [MulDistribMulAction G A]
    [MulDistribMulAction G B]

/-- An equivariant multiplicative equivalence commutes with the finite
group norm. -/
theorem equivariantMulEquiv_map_tateNorm
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a)
    (a : A) :
    e (tateNorm G A a) =
      tateNorm G B (e a) := by
  simpa using
    map_tateNorm
      (G := G) (A := A) (B := B)
      e.toMonoidHom
      (fun g x ↦ by simpa using he g x) a

omit [Fintype G] in
/-- An equivariant multiplicative equivalence commutes with the
augmentation operator. -/
theorem equivariantMulEquiv_map_sigmaMinusOne
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a)
    (σ : G) (a : A) :
    e (sigmaMinusOne G A σ a) =
      sigmaMinusOne G B σ (e a) := by
  simpa using
    map_sigmaMinusOne
      (G := G) (A := A) (B := B)
      e.toMonoidHom
      (fun g x ↦ by simpa using he g x) σ a

/-- An equivariant multiplicative equivalence restricted to fixed
subgroups. -/
noncomputable def fixedSubgroupEquivariantMulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a) :
    fixedSubgroup G A ≃* fixedSubgroup G B where
  toFun a :=
    ⟨e a.1, fun g ↦ by
      rw [← he g a.1, a.2 g]⟩
  invFun b :=
    ⟨e.symm b.1, fun g ↦ by
      rw [← mulEquiv_symm_commutes_smul e he, b.2 g]⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply a.1
  right_inv b := by
    apply Subtype.ext
    exact e.apply_symm_apply b.1
  map_mul' _ _ := by
    apply Subtype.ext
    exact e.map_mul _ _

/-- An equivariant multiplicative equivalence restricted to norm
kernels. -/
noncomputable def normKernelEquivariantMulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a) :
    normKernelSubgroup G A ≃*
      normKernelSubgroup G B where
  toFun a :=
    ⟨e a.1, by
      change tateNorm G B (e a.1) = 1
      calc
        tateNorm G B (e a.1) =
            e (tateNorm G A a.1) :=
          (equivariantMulEquiv_map_tateNorm
            e he a.1).symm
        _ = e 1 := congrArg e a.2
        _ = 1 := e.map_one⟩
  invFun b :=
    ⟨e.symm b.1, by
      change tateNorm G A (e.symm b.1) = 1
      apply e.injective
      calc
        e (tateNorm G A (e.symm b.1)) =
            tateNorm G B (e (e.symm b.1)) :=
          equivariantMulEquiv_map_tateNorm
            e he (e.symm b.1)
        _ = tateNorm G B b.1 := by
          rw [e.apply_symm_apply]
        _ = 1 := b.2
        _ = e 1 := e.map_one.symm⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply a.1
  right_inv b := by
    apply Subtype.ext
    exact e.apply_symm_apply b.1
  map_mul' _ _ := by
    apply Subtype.ext
    exact e.map_mul _ _

/-- An equivariant multiplicative equivalence induces an equivalence on
degree-zero Tate cohomology. -/
noncomputable def herbrandH0EquivariantMulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a) :
    HerbrandH0 G A ≃* HerbrandH0 G B := by
  let f := fixedSubgroupEquivariantMulEquiv e he
  let N :=
    (tateNormSubgroup G A).subgroupOf
      (fixedSubgroup G A)
  let M :=
    (tateNormSubgroup G B).subgroupOf
      (fixedSubgroup G B)
  exact quotientMulEquivOfSplit N M
    f.toMonoidHom f.symm.toMonoidHom
    (fun y ↦ f.apply_symm_apply y)
    (fun x hx ↦ by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      rcases hx with ⟨a, ha⟩
      refine ⟨e a, ?_⟩
      change tateNorm G B (e a) = e x.1
      calc
        tateNorm G B (e a) =
            e (tateNorm G A a) :=
          (equivariantMulEquiv_map_tateNorm
            e he a).symm
        _ = e x.1 := congrArg e ha)
    (fun y hy ↦ by
      rw [Subgroup.mem_subgroupOf] at hy ⊢
      rcases hy with ⟨b, hb⟩
      refine ⟨e.symm b, ?_⟩
      apply e.injective
      change
        e (tateNorm G A (e.symm b)) =
          e (e.symm y.1)
      calc
        e (tateNorm G A (e.symm b)) =
            tateNorm G B (e (e.symm b)) :=
          equivariantMulEquiv_map_tateNorm
            e he (e.symm b)
        _ = tateNorm G B b := by
          rw [e.apply_symm_apply]
        _ = y.1 := hb
        _ = e (e.symm y.1) :=
          (e.apply_symm_apply y.1).symm)
    (fun x hx ↦ by
      have hx1 : x = 1 := by
        apply f.injective
        simpa [f] using hx
      rw [hx1]
      exact N.one_mem)

@[simp]
theorem herbrandH0EquivariantMulEquiv_mk
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a)
    (a : fixedSubgroup G A) :
    herbrandH0EquivariantMulEquiv e he (HerbrandH0.mk a) =
      HerbrandH0.mk (fixedSubgroupEquivariantMulEquiv e he a) := by
  rfl

/-- An equivariant multiplicative equivalence induces an equivalence on
degree-minus-one Tate cohomology. -/
noncomputable def herbrandHMinusOneEquivariantMulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a)
    (σ : G) :
    HerbrandHMinusOne G A σ ≃*
      HerbrandHMinusOne G B σ := by
  let f := normKernelEquivariantMulEquiv e he
  let N :=
    (augmentationSubgroup G A σ).subgroupOf
      (normKernelSubgroup G A)
  let M :=
    (augmentationSubgroup G B σ).subgroupOf
      (normKernelSubgroup G B)
  exact quotientMulEquivOfSplit N M
    f.toMonoidHom f.symm.toMonoidHom
    (fun y ↦ f.apply_symm_apply y)
    (fun x hx ↦ by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      rcases hx with ⟨a, ha⟩
      refine ⟨e a, ?_⟩
      change sigmaMinusOne G B σ (e a) = e x.1
      calc
        sigmaMinusOne G B σ (e a) =
            e (sigmaMinusOne G A σ a) :=
          (equivariantMulEquiv_map_sigmaMinusOne
            e he σ a).symm
        _ = e x.1 := congrArg e ha)
    (fun y hy ↦ by
      rw [Subgroup.mem_subgroupOf] at hy ⊢
      rcases hy with ⟨b, hb⟩
      refine ⟨e.symm b, ?_⟩
      apply e.injective
      change
        e (sigmaMinusOne G A σ (e.symm b)) =
          e (e.symm y.1)
      calc
        e (sigmaMinusOne G A σ (e.symm b)) =
            sigmaMinusOne G B σ (e (e.symm b)) :=
          equivariantMulEquiv_map_sigmaMinusOne
            e he σ (e.symm b)
        _ = sigmaMinusOne G B σ b := by
          rw [e.apply_symm_apply]
        _ = y.1 := hb
        _ = e (e.symm y.1) :=
          (e.apply_symm_apply y.1).symm)
    (fun x hx ↦ by
      have hx1 : x = 1 := by
        apply f.injective
        simpa [f] using hx
      rw [hx1]
      exact N.one_mem)

/-- Finiteness of `H⁰` transports through an equivariant
multiplicative equivalence. -/
theorem herbrandH0Finite_of_equivariantMulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a)
    [Finite (HerbrandH0 G A)] :
    Finite (HerbrandH0 G B) :=
  Finite.of_equiv
    (HerbrandH0 G A)
    (herbrandH0EquivariantMulEquiv e he).toEquiv

/-- Finiteness of `H⁻¹` transports through an equivariant
multiplicative equivalence. -/
theorem herbrandHMinusOneFinite_of_equivariantMulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a)
    (σ : G)
    [Finite (HerbrandHMinusOne G A σ)] :
    Finite (HerbrandHMinusOne G B σ) :=
  Finite.of_equiv
    (HerbrandHMinusOne G A σ)
    (herbrandHMinusOneEquivariantMulEquiv
      e he σ).toEquiv

/-- Herbrand quotients are invariant under equivariant multiplicative
equivalence. -/
theorem herbrandQuotient_eq_of_equivariantMulEquiv
    (e : A ≃* B)
    (he : ∀ (g : G) (a : A),
      e (g • a) = g • e a)
    (σ : G)
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandHMinusOne G A σ)] :
    letI _h0B : Finite (HerbrandH0 G B) :=
      herbrandH0Finite_of_equivariantMulEquiv e he
    letI _hMinusOneB :
        Finite (HerbrandHMinusOne G B σ) :=
      herbrandHMinusOneFinite_of_equivariantMulEquiv
        e he σ
    herbrandQuotient (G := G) (A := A) σ =
      herbrandQuotient (G := G) (A := B) σ := by
  let h0B : Finite (HerbrandH0 G B) :=
    herbrandH0Finite_of_equivariantMulEquiv e he
  let hMinusOneB :
      Finite (HerbrandHMinusOne G B σ) :=
    herbrandHMinusOneFinite_of_equivariantMulEquiv
      e he σ
  have h0Card :
      Nat.card (HerbrandH0 G A) =
        Nat.card (HerbrandH0 G B) := by
    exact Nat.card_congr
      (herbrandH0EquivariantMulEquiv e he).toEquiv
  have hMinusOneCard :
      Nat.card (HerbrandHMinusOne G A σ) =
        Nat.card
          (HerbrandHMinusOne G B σ) := by
    exact Nat.card_congr
      (herbrandHMinusOneEquivariantMulEquiv
        e he σ).toEquiv
  rw [herbrandQuotient_eq_card_ratio,
    herbrandQuotient_eq_card_ratio,
    h0Card, hMinusOneCard]

end CyclicCohomology

end

end
