-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order
public import Mathlib.Topology.WithTopology
public import DZ436.P0052
public import DZ436.P0015
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Topology.Homeomorph.TransferInstance
public import DZ436.P0009
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import DZ436.P0055
public import Mathlib.RingTheory.AdicCompletion.Basic
public import DZ436.P0021

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.Topology.CompatibleInverseLimit
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Compatible families in inverse systems

The elementary inverse limits used in the local-field structure development are subobjects of dependent
products: their elements are precisely the families preserved by every
transition map.  Keeping this construction at the level of `Subring` and
`Subgroup` lets Lean inherit the ambient algebraic structure instead of
rebuilding the same pointwise instances for each inverse system.
-/

namespace LubinTate

/-- Families in a preorder-indexed system of rings that are preserved by all
transition maps.  No coherence hypotheses on `transition` are needed merely
to form this subring; concrete inverse systems supply them separately when
they are used. -/
def compatibleRingFamilies
    {ι : Type*} [Preorder ι] (R : ι → Type*) [∀ i, Ring (R i)]
    (transition : ∀ {i j : ι}, i ≤ j → R j →+* R i) :
    Subring (∀ i, R i) where
  carrier :=
    {x | ∀ {i j : ι} (hij : i ≤ j), transition hij (x j) = x i}
  zero_mem' := by
    intro i j hij
    exact map_zero (transition hij)
  one_mem' := by
    intro i j hij
    exact map_one (transition hij)
  add_mem' hx hy := by
    intro i j hij
    simpa using congrArg₂ (· + ·) (hx hij) (hy hij)
  mul_mem' hx hy := by
    intro i j hij
    simpa using congrArg₂ (· * ·) (hx hij) (hy hij)
  neg_mem' hx := by
    intro i j hij
    simpa using congrArg Neg.neg (hx hij)

/-- Families in a preorder-indexed system of groups that are preserved by all
transition maps.  The resulting subtype inherits its group structure from
the dependent product. -/
def compatibleGroupFamilies
    {ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) :
    Subgroup (∀ i, G i) where
  carrier :=
    {x | ∀ {i j : ι} (hij : i ≤ j), transition hij (x j) = x i}
  one_mem' := by
    intro i j hij
    exact map_one (transition hij)
  mul_mem' hx hy := by
    intro i j hij
    simpa using congrArg₂ (· * ·) (hx hij) (hy hij)
  inv_mem' hx := by
    intro i j hij
    simpa using congrArg Inv.inv (hx hij)

/-- The group structure transported from the concrete compatible-family
subgroup.  Declaring it explicitly keeps clients independent of reducibility
of `compatibleGroupFamilies`. -/
instance compatibleGroupFamiliesGroup
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) :
    Group (compatibleGroupFamilies G transition) := by
  unfold compatibleGroupFamilies
  infer_instance

/-- Coordinatewise commutativity descends to the compatible-family inverse
limit. -/
instance compatibleGroupFamiliesCommGroup
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, CommGroup (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) :
    CommGroup (compatibleGroupFamilies G transition) :=
  { (compatibleGroupFamiliesGroup G transition) with
    mul_comm := fun x y => by
      apply Subtype.ext
      funext i
      exact mul_comm (x.1 i) (y.1 i) }

/-- Evaluation of a compatible family at one coordinate. -/
def compatibleGroupFamiliesEval
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i) (i : ι) :
    compatibleGroupFamilies G transition →* G i :=
  (Pi.evalMonoidHom G i).comp (compatibleGroupFamilies G transition).subtype

/-- Evaluation of a compatible group family returns its component at the chosen index. -/
@[simp]
theorem compatibleGroupFamiliesEval_apply
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i)
    (i : ι) (x : compatibleGroupFamilies G transition) :
    compatibleGroupFamiliesEval G transition i x = x.1 i :=
  rfl

/-- The named compatibility law for an inverse-limit family. -/
theorem compatibleGroupFamilies_transition
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i)
    (x : compatibleGroupFamilies G transition) {i j : ι} (hij : i ≤ j) :
    transition hij (compatibleGroupFamiliesEval G transition j x) =
      compatibleGroupFamiliesEval G transition i x :=
  x.2 hij

/-- Compatible families are equal when all named coordinate evaluations
agree. -/
@[ext]
theorem compatibleGroupFamilies_ext
    { ι : Type*} [Preorder ι] (G : ι → Type*) [∀ i, Group (G i)]
    (transition : ∀ {i j : ι}, i ≤ j → G j →* G i)
    {x y : compatibleGroupFamilies G transition}
    (h : ∀ i, compatibleGroupFamiliesEval G transition i x =
      compatibleGroupFamiliesEval G transition i y) : x = y := by
  apply Subtype.ext
  funext i
  exact h i

/-- Stagewise multiplicative equivalences induce an equivalence of compatible
families when they commute with every transition map.  This is the reusable
inverse-limit boundary behind the quotient-unit comparisons between finite quotient systems. -/
def compatibleGroupFamiliesMulEquiv
    {ι : Type*} [Preorder ι]
    (G H : ι → Type*) [∀ i, Group (G i)] [∀ i, Group (H i)]
    (transitionG : ∀ {i j : ι}, i ≤ j → G j →* G i)
    (transitionH : ∀ {i j : ι}, i ≤ j → H j →* H i)
    (e : ∀ i, G i ≃* H i)
    (hcomm : ∀ {i j : ι} (hij : i ≤ j) (x : G j),
      transitionH hij (e j x) = e i (transitionG hij x)) :
    compatibleGroupFamilies G transitionG ≃*
      compatibleGroupFamilies H transitionH where
  toFun x :=
    ⟨fun i => e i (x.1 i), by
      intro i j hij
      rw [hcomm hij, x.2 hij]⟩
  invFun y :=
    ⟨fun i => (e i).symm (y.1 i), by
      intro i j hij
      apply (e i).injective
      calc
        e i (transitionG hij ((e j).symm (y.1 j))) =
            transitionH hij (e j ((e j).symm (y.1 j))) :=
          (hcomm hij ((e j).symm (y.1 j))).symm
        _ = transitionH hij (y.1 j) := by rw [(e j).apply_symm_apply]
        _ = y.1 i := y.2 hij
        _ = e i ((e i).symm (y.1 i)) := by rw [(e i).apply_symm_apply]
      ⟩
  left_inv x := by
    ext i
    exact (e i).symm_apply_apply (x.1 i)
  right_inv y := by
    ext i
    exact (e i).apply_symm_apply (y.1 i)
  map_mul' x y := by
    ext i
    exact (e i).map_mul (x.1 i) (y.1 i)

end LubinTate

end

-- Begin source: ValuedFieldTheory.Valuation.Topology.Models
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Topological API for `WithTopology`

This file adds only the two topology lemmas used by valuation theory. The
underlying type, topology, and basic API come directly from Mathlib. Algebraic
structures needed on a particular topology-indexed copy are installed at that
copy's owner rather than globally in the root `WithTopology` namespace.
-/

universe u v

namespace WithTopology

variable {X : Type u} {t : TopologicalSpace X}

/-- The canonical homeomorphism from Mathlib's topology-indexed copy to its
underlying carrier equipped with the indexed topology. -/
def homeomorph {α : Type u} {topology : TopologicalSpace α} :
    @Homeomorph (WithTopology α topology) α
      (inferInstance : TopologicalSpace (WithTopology α topology)) topology where
  toEquiv := WithTopology.equiv α topology
  continuous_toFun := continuous_ofTopology topology
  continuous_invFun := continuous_toTopology topology

/-- Convergence in a topology-indexed copy is convergence of the underlying
points for the indexed topology. -/
theorem tendsto_nhds_iff {ι : Type v} {l : Filter ι}
    {f : ι → WithTopology X t} {x : WithTopology X t} :
    Filter.Tendsto f l (nhds x) ↔
      Filter.Tendsto (fun i => (f i).ofTopology) l
        (@nhds X t x.ofTopology) := by
  have h :=
    (homeomorph (α := X) (topology := t)).isEmbedding.tendsto_nhds_iff
    (f := f) (l := l) (y := x)
  exact h

end WithTopology

end

-- Begin source: ValuedFieldTheory.Valuation.Topology.AdicCompletionInverseLimitRing
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Adic completion and inverse limits

This file contains the algebraic and topological projective-limit descriptions
of adically complete rings, complete discrete valuation rings, and their unit
groups.
-/

noncomputable section

namespace LubinTate
namespace Valuations

open ValuationTheory.DiscreteValuationField
open ValuationTheory.Valuations
open Filter Set Topology
open scoped Valued

/-- The adic inverse-limit equivalence, algebraic form: an adically complete ring is canonically
isomorphic to its adic completion. -/
def adicCompletionAlgEquiv
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    R ≃ₐ[R] AdicCompletion I R :=
  AdicCompletion.ofAlgEquiv I

/-- The canonical isomorphism to the adic completion is induced by the usual
completion map. -/
theorem adicCompletionAlgEquiv_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (x : R) :
    adicCompletionAlgEquiv I x = AdicCompletion.of I R x := by
  exact AdicCompletion.ofAlgEquiv_apply (S := R) I x

/-- The finite coordinates of the canonical adic-completion isomorphism are
the usual quotient classes modulo `I ^ n`. -/
theorem adicCompletion_eval_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (n : ℕ) (x : R) :
    AdicCompletion.evalₐ I n (adicCompletionAlgEquiv I x) =
      Ideal.Quotient.mk (I ^ n) x := by
  rw [adicCompletionAlgEquiv_apply]
  exact AdicCompletion.evalₐ_of (R := R) I n x

/-- The adic inverse-limit equivalence, projective-limit surjectivity in coordinates: every
compatible adic-completion point is represented by a unique element of the
original complete ring, and all finite coordinates agree with reduction modulo
`I ^ n`. -/
theorem adicCompletion_coordinates_surjective
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (z : AdicCompletion I R) :
    ∃ x : R,
      adicCompletionAlgEquiv I x = z ∧
        ∀ n : ℕ,
          Ideal.Quotient.mk (I ^ n) x = AdicCompletion.evalₐ I n z := by
  refine ⟨(adicCompletionAlgEquiv I).symm z, ?_, ?_⟩
  · simp
  · intro n
    simp [adicCompletionAlgEquiv,
      AdicCompletion.mk_ofAlgEquiv_symm]

/-- The adic inverse-limit equivalence, uniqueness in coordinates: two elements with the same
finite reductions modulo every `I ^ n` are equal. -/
theorem adicCompletion_coordinates_injective
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    {x y : R}
    (h :
      ∀ n : ℕ,
        Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) :
    x = y := by
  have hsub : ∀ n : ℕ, x - y ∈ I ^ n := by
    intro n
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := I ^ n) (x := x) (y := y)).1 (h n)
  have hz : x - y = 0 := by
    apply IsHausdorff.haus (show IsHausdorff I R from inferInstance)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hsub n
  exact sub_eq_zero.mp hz

/-- A finite adic quotient with its discrete topology fixed in the type. -/
structure DiscreteAdicQuotient
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) where
  /-- The underlying residue class modulo `I ^ n`. -/
  val : R ⧸ I ^ n

namespace DiscreteAdicQuotient

/-- Defines `equiv`. -/
def equiv {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    DiscreteAdicQuotient I n ≃ R ⧸ I ^ n where
  toFun := val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

/-- A discrete adic quotient inherits its commutative ring structure from the concrete quotient. -/
instance {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    CommRing (DiscreteAdicQuotient I n) :=
  (equiv I n).commRing

/-- Each adic quotient is equipped with the discrete topology. -/
instance {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    TopologicalSpace (DiscreteAdicQuotient I n) := ⊥

/-- The selected topology on an adic quotient is discrete. -/
instance {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    DiscreteTopology (DiscreteAdicQuotient I n) :=
  ⟨rfl⟩

/-- Defines `of`. -/
def of {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (x : R ⧸ I ^ n) : DiscreteAdicQuotient I n :=
  ⟨x⟩

/-- Forgetting the discrete adic wrapper after insertion recovers the original quotient element. -/
@[simp]
theorem val_of {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (x : R ⧸ I ^ n) : (of I n x).val = x :=
  rfl

/-- The explicit boundary homeomorphism to the raw quotient equipped with
the discrete topology. -/
def homeomorph {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    @Homeomorph (DiscreteAdicQuotient I n) (R ⧸ I ^ n)
      (inferInstance : TopologicalSpace (DiscreteAdicQuotient I n))
      (⊥ : TopologicalSpace (R ⧸ I ^ n)) := by
  letI : TopologicalSpace (R ⧸ I ^ n) := ⊥
  letI : DiscreteTopology (R ⧸ I ^ n) := ⟨rfl⟩
  exact
    { toEquiv := equiv I n
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The discrete adic homeomorphism evaluates as the underlying quotient equivalence. -/
@[simp]
theorem homeomorph_apply {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)
    (x : DiscreteAdicQuotient I n) : homeomorph I n x = x.val :=
  rfl

/-- The inverse quotient equivalence inserts a concrete quotient into its discrete copy. -/
@[simp]
theorem equiv_symm_apply {R : Type*} [CommRing R]
    (I : Ideal R) (n : ℕ) (x : R ⧸ I ^ n) :
    (equiv I n).symm x = of I n x :=
  rfl

end DiscreteAdicQuotient

/-- The adic inverse-limit object `lim_n R/I^n`.  This is an opaque public
type; its compatible-family implementation is exposed only through the named
equivalence and coordinate API below. -/
def adicQuotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) : Type _ :=
  compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
    (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn)

/-- The implementation representation of the all-level adic inverse limit. -/
def adicQuotientInverseLimitCompatibleFamiliesEquiv
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I ≃
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
        (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) := by
  unfold adicQuotientInverseLimit
  exact Equiv.refl _

/-- Compatible adic quotient families form a commutative ring coordinatewise. -/
instance adicQuotientInverseLimit.instCommRing
    {R : Type*} [CommRing R] (I : Ideal R) :
    CommRing (adicQuotientInverseLimit I) :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I).commRing

/-- The algebraic representation equivalence of the all-level adic inverse
limit. -/
def adicQuotientInverseLimitRepresentation
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I ≃+*
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
        (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I).ringEquiv

/-- Build an all-level adic inverse-limit point from a compatible family. -/
def adicQuotientInverseLimit_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ n)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I hmn (x n) = x m) :
    adicQuotientInverseLimit I :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I).symm
    ⟨x, compatible⟩

/-- Coordinate evaluation from the explicit projective limit. -/
def adicQuotientInverseLimit_eval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicQuotientInverseLimit I →+* R ⧸ I ^ n where
  toFun x := (adicQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

/-- Evaluation of an adic inverse-limit family returns its component at the selected level. -/
@[simp]
theorem adicQuotientInverseLimit_eval_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ n)
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I hmn (x n) = x m)
    (n : ℕ) :
    adicQuotientInverseLimit_eval I n
        (adicQuotientInverseLimit_mk I x compatible) = x n := by
  rfl

/-- Adic inverse-limit elements are equal when all coordinate evaluations agree. -/
@[ext]
theorem adicQuotientInverseLimit_ext
    {R : Type*} [CommRing R] (I : Ideal R)
    {x y : adicQuotientInverseLimit I}
    (h : ∀ n : ℕ, adicQuotientInverseLimit_eval I n x =
      adicQuotientInverseLimit_eval I n y) :
    x = y := by
  apply (adicQuotientInverseLimitCompatibleFamiliesEquiv I).injective
  apply Subtype.ext
  funext n
  exact h n

/-- The explicit projective-limit coordinates are compatible with quotient
transition maps. -/
theorem adicQuotientInverseLimit_eval_factorPow
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n)
    (x : adicQuotientInverseLimit I) :
    Ideal.Quotient.factorPow I hmn
        (adicQuotientInverseLimit_eval I n x) =
      adicQuotientInverseLimit_eval I m x :=
  (adicQuotientInverseLimitCompatibleFamiliesEquiv I x).2 hmn

/-- The canonical prodiscrete topology on the all-level inverse limit.  The
finite quotient stages are discrete inside this one representation boundary;
their raw topology instances do not escape into public theorem statements. -/
noncomputable instance adicQuotientInverseLimit.instTopologicalSpace
    {R : Type*} [CommRing R] (I : Ideal R) :
    TopologicalSpace (adicQuotientInverseLimit I) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  exact (adicQuotientInverseLimitCompatibleFamiliesEquiv I).topologicalSpace

 noncomputable def adicQuotientInverseLimitRepresentationHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) :
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
    adicQuotientInverseLimit I ≃ₜ
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
        (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  exact (adicQuotientInverseLimitCompatibleFamiliesEquiv I).homeomorph

/-- Coordinate evaluation into a type whose discreteness is recorded in the
type itself. -/
def adicQuotientInverseLimit_discreteEval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicQuotientInverseLimit I → DiscreteAdicQuotient I n :=
  fun x => DiscreteAdicQuotient.of I n
    (adicQuotientInverseLimit_eval I n x)

/-- Evaluation from the adic inverse limit to each discrete quotient is continuous. -/
theorem adicQuotientInverseLimit_discreteEval_continuous
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Continuous (adicQuotientInverseLimit_discreteEval I n) := by
  let : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  let representation := adicQuotientInverseLimitRepresentationHomeomorph I
  have hraw : Continuous fun x : adicQuotientInverseLimit I =>
      (adicQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n :=
    (continuous_apply n).comp
      (continuous_subtype_val.comp representation.continuous)
  have hmodel :=
    (DiscreteAdicQuotient.homeomorph I n).symm.continuous.comp hraw
  change Continuous (fun x : adicQuotientInverseLimit I =>
    DiscreteAdicQuotient.of I n
      ((adicQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n))
  exact hmodel

/-- The quotient algebra equivalence induced by equal ideals sends inverse
representatives as expected. -/
theorem quotientEquivAlgOfEq_apply_symm
    {R : Type*} [CommRing R] {I J : Ideal R}
    (h₁ h₂ : I = J) (y : R ⧸ J) :
    (Ideal.quotientEquivAlgOfEq R h₁)
      ((Ideal.quotientEquivAlgOfEq R h₂).symm y) = y := by
  refine Quotient.inductionOn' y ?_
  intro r
  rw [Ideal.quotientEquivAlgOfEq_symm]
  change (Ideal.quotientEquivAlgOfEq R h₁)
      ((Ideal.quotientEquivAlgOfEq R h₂.symm) (Ideal.Quotient.mk J r)) =
    Ideal.Quotient.mk J r
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rw [Ideal.quotientEquivAlgOfEq_mk]

/-- Adic transition maps commute with quotient equivalences arising from equal powers. -/
theorem transitionMap_quotientEquivAlgOfEq
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n)
    (hm : (I ^ m • ⊤ : Ideal R) = I ^ m)
    (hn : (I ^ n • ⊤ : Ideal R) = I ^ n)
    (y : R ⧸ I ^ n) :
    (Ideal.quotientEquivAlgOfEq R hm)
      (AdicCompletion.transitionMap I R hmn
        ((Ideal.quotientEquivAlgOfEq R hn).symm y)) =
      Ideal.Quotient.factorPow I hmn y := by
  refine Quotient.inductionOn' y ?_
  intro r
  rw [Ideal.quotientEquivAlgOfEq_symm]
  change (Ideal.quotientEquivAlgOfEq R hm)
      (AdicCompletion.transitionMap I R hmn
        ((Ideal.quotientEquivAlgOfEq R hn.symm)
          (Ideal.Quotient.mk (I ^ n) r))) =
    Ideal.Quotient.factorPow I hmn (Ideal.Quotient.mk (I ^ n) r)
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rw [AdicCompletion.transitionMap_ideal_mk]
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

/-- The finite quotient coordinates of an adic-completion point are compatible
under the transition maps. -/
theorem adicCompletion_eval_factorPow
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) (z : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n z) =
      AdicCompletion.evalₐ I m z := by
  rcases AdicCompletion.mk_surjective I R z with ⟨seq, rfl⟩
  simpa [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow] using
    (AdicCompletion.Ideal.mk_eq_mk I hmn seq)

/-- The map from the adic completion to the explicit projective limit
`lim_n R/I^n`. -/
def adicCompletion_toQuotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) :
    AdicCompletion I R → adicQuotientInverseLimit I :=
  fun z =>
    adicQuotientInverseLimit_mk I
      (fun n => AdicCompletion.evalₐ I n z)
      (fun hmn => adicCompletion_eval_factorPow I hmn z)

/-- The inverse map from the explicit projective limit `lim_n R/I^n` to the
adic completion. -/
def adicQuotientInverseLimit_toCompletion
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I → AdicCompletion I R :=
  fun x =>
    ⟨fun n =>
      let h : (I ^ n • ⊤ : Ideal R) = I ^ n := by ext r; simp
      (Ideal.quotientEquivAlgOfEq R h).symm
        (adicQuotientInverseLimit_eval I n x),
    by
      intro m n hmn
      let hm : (I ^ m • ⊤ : Ideal R) = I ^ m := by ext r; simp
      let hn : (I ^ n • ⊤ : Ideal R) = I ^ n := by ext r; simp
      apply (Ideal.quotientEquivAlgOfEq R hm).injective
      rw [transitionMap_quotientEquivAlgOfEq I hmn hm hn]
      rw [quotientEquivAlgOfEq_apply_symm]
      exact adicQuotientInverseLimit_eval_factorPow I hmn x⟩

/-- The map from the adic inverse limit to the completion has the prescribed
residue at every level. -/
theorem adicQuotientInverseLimit_toCompletion_eval
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicQuotientInverseLimit I) (n : ℕ) :
    AdicCompletion.evalₐ I n
        (adicQuotientInverseLimit_toCompletion I x) =
      adicQuotientInverseLimit_eval I n x := by
  change (Ideal.quotientEquivAlgOfEq R (by ext r; simp))
      ((adicQuotientInverseLimit_toCompletion I x).val n) =
    adicQuotientInverseLimit_eval I n x
  dsimp [adicQuotientInverseLimit_toCompletion]
  rw [quotientEquivAlgOfEq_apply_symm]

/-- Mapping an inverse-limit family to the completion and back recovers the family. -/
theorem adicQuotientInverseLimit_left_inverse
    {R : Type*} [CommRing R] (I : Ideal R) (z : AdicCompletion I R) :
    adicQuotientInverseLimit_toCompletion I
        (adicCompletion_toQuotientInverseLimit I z) = z := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [adicQuotientInverseLimit_toCompletion_eval]
  rfl

/-- Mapping a completion element to its residue family and back recovers the element. -/
theorem adicQuotientInverseLimit_right_inverse
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicQuotientInverseLimit I) :
    adicCompletion_toQuotientInverseLimit I
        (adicQuotientInverseLimit_toCompletion I x) = x := by
  ext n
  change AdicCompletion.evalₐ I n
      (adicQuotientInverseLimit_toCompletion I x) =
    adicQuotientInverseLimit_eval I n x
  rw [adicQuotientInverseLimit_toCompletion_eval]

/-- The adic inverse-limit equivalence, algebraic projective-limit form:
the adic completion is canonically isomorphic to `lim_n R/I^n`. -/
def adicCompletion_equiv_quotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) :
    AdicCompletion I R ≃+* adicQuotientInverseLimit I where
  toFun := adicCompletion_toQuotientInverseLimit I
  invFun := adicQuotientInverseLimit_toCompletion I
  left_inv := adicQuotientInverseLimit_left_inverse I
  right_inv := adicQuotientInverseLimit_right_inverse I
  map_mul' x y := by
    ext n
    change AdicCompletion.evalₐ I n (x * y) =
      AdicCompletion.evalₐ I n x * AdicCompletion.evalₐ I n y
    simp
  map_add' x y := by
    ext n
    change AdicCompletion.evalₐ I n (x + y) =
      AdicCompletion.evalₐ I n x + AdicCompletion.evalₐ I n y
    simp

/-- The adic inverse-limit equivalence, canonical map from a ring to the explicit projective
limit of its quotients. -/
def adicQuotientInverseLimit_canonicalMap
    {R : Type*} [CommRing R] (I : Ideal R) :
    R →+* adicQuotientInverseLimit I where
  toFun x := adicQuotientInverseLimit_mk I
    (fun n => Ideal.Quotient.mk (I ^ n) x)
    (fun _ => rfl)
  map_one' := by ext n; rfl
  map_mul' x y := by ext n; rfl
  map_zero' := by ext n; rfl
  map_add' x y := by ext n; rfl

/-- The adic inverse-limit equivalence, if `R` is complete for the `I`-adic topology, the
canonical map `R → lim_n R/I^n` is a ring isomorphism. -/
def adicQuotientInverseLimitEquiv
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    R ≃+* adicQuotientInverseLimit I :=
  (adicCompletionAlgEquiv I).toRingEquiv.trans
    (adicCompletion_equiv_quotientInverseLimit I)

/-- The complete-ring projective-limit isomorphism is induced by reduction
modulo `I^n` in each coordinate. -/
theorem adicQuotientInverseLimitEquiv_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (x : R) (n : ℕ) :
    adicQuotientInverseLimit_eval I n
        (adicQuotientInverseLimitEquiv I x) =
      Ideal.Quotient.mk (I ^ n) x := by
  change AdicCompletion.evalₐ I n
      (adicCompletionAlgEquiv I x) =
    Ideal.Quotient.mk (I ^ n) x
  rw [adicCompletion_eval_apply]

/-- Reduction modulo `I^n` is continuous from the `I`-adic topology to the
discrete finite quotient topology. -/
 theorem quotient_mk_continuous_adic_raw
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    @Continuous R (R ⧸ I ^ n) I.adicTopology
      (⊥ : TopologicalSpace (R ⧸ I ^ n))
      (Ideal.Quotient.mk (I ^ n)) := by
  let : TopologicalSpace R := I.adicTopology
  let : TopologicalSpace (R ⧸ I ^ n) := ⊥
  let : DiscreteTopology (R ⧸ I ^ n) := ⟨rfl⟩
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto (Ideal.Quotient.mk (I ^ n)) (𝓝 x)
    (𝓝 (Ideal.Quotient.mk (I ^ n) x))
  rw [@nhds_discrete (R ⧸ I ^ n) _ _]
  rw [Filter.tendsto_def]
  intro s hs
  rw [mem_pure] at hs
  exact (Ideal.hasBasis_nhds_adic I x).mem_iff.mpr ⟨n, trivial, by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hq : Ideal.Quotient.mk (I ^ n) (x + z) =
        Ideal.Quotient.mk (I ^ n) x := by
      apply Ideal.Quotient.eq.mpr
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hz
    simpa [hq] using hs⟩

/-- Reduction from the type-level adic ring to the named discrete quotient
model is continuous. -/
theorem quotient_mk_continuous_adic
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Continuous fun x :
        WithTopology R I.adicTopology =>
      DiscreteAdicQuotient.of I n
        (Ideal.Quotient.mk (I ^ n) x.ofTopology) := by
  let : TopologicalSpace R := I.adicTopology
  let : TopologicalSpace (R ⧸ I ^ n) := ⊥
  let : DiscreteTopology (R ⧸ I ^ n) := ⟨rfl⟩
  have hraw := quotient_mk_continuous_adic_raw I n
  have hunderlying :
      Continuous fun x :
          WithTopology R I.adicTopology =>
        Ideal.Quotient.mk (I ^ n) x.ofTopology :=
    hraw.comp (WithTopology.continuous_ofTopology I.adicTopology)
  have hmodel :=
    (DiscreteAdicQuotient.homeomorph I n).symm.continuous.comp hunderlying
  convert hmodel using 1
  rfl

 noncomputable def adicQuotientCompatibleFamiliesHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    letI : TopologicalSpace R := I.adicTopology
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
    R ≃ₜ compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
      (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  letI : (n : ℕ) → DiscreteTopology (R ⧸ I ^ n) := fun _ => ⟨rfl⟩
  let e := (adicQuotientInverseLimitEquiv I).trans
    (adicQuotientInverseLimitRepresentation I)
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact Continuous.subtype_mk
      (continuous_pi fun n => by
        convert quotient_mk_continuous_adic_raw I n using 1
        funext x
        exact adicCompletion_eval_apply I n x)
      (fun x => by
        intro m n hmn
        exact adicCompletion_eval_factorPow I hmn
          ((adicCompletionAlgEquiv I) x))
  · rw [continuous_iff_continuousAt]
    intro q
    rw [ContinuousAt]
    rw [Filter.tendsto_def]
    intro s hs
    rcases (Ideal.hasBasis_nhds_adic I (e.symm q)).mem_iff.mp hs with
      ⟨n, _hn, hns⟩
    let cylinder : Set
        (compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
          (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn)) :=
      {q' | q'.1 n = q.1 n}
    have hcont_coord :
        Continuous fun q' :
            compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ n)
              (fun {_ _} hmn => Ideal.Quotient.factorPow I hmn) =>
          q'.1 n := by
      exact (continuous_apply n).comp continuous_subtype_val
    have hcyl_open : IsOpen cylinder := by
      exact (isOpen_discrete ({q.1 n} : Set (R ⧸ I ^ n))).preimage hcont_coord
    have hqmem : q ∈ cylinder := rfl
    exact mem_of_superset (hcyl_open.mem_nhds hqmem) (by
      intro q' hq'
      apply hns
      have hred' : Ideal.Quotient.mk (I ^ n) (e.symm q') = q'.1 n := by
        calc
          Ideal.Quotient.mk (I ^ n) (e.symm q') = (e (e.symm q')).1 n :=
            (adicQuotientInverseLimitEquiv_apply I (e.symm q') n).symm
          _ = q'.1 n := by
            simp [e.apply_symm_apply q']
      have hred : Ideal.Quotient.mk (I ^ n) (e.symm q) = q.1 n := by
        calc
          Ideal.Quotient.mk (I ^ n) (e.symm q) = (e (e.symm q)).1 n :=
            (adicQuotientInverseLimitEquiv_apply I (e.symm q) n).symm
          _ = q.1 n := by
            simp [e.apply_symm_apply q]
      have hmk : Ideal.Quotient.mk (I ^ n) (e.symm q') =
          Ideal.Quotient.mk (I ^ n) (e.symm q) := by
        rw [hred', hred, hq']
      have hmem : e.symm q' - e.symm q ∈ I ^ n := by
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem
          (I := I ^ n) (x := e.symm q') (y := e.symm q)).1 hmk
      refine ⟨e.symm q' - e.symm q, hmem, ?_⟩
      ring)

/-- The canonical equivalence from an adically complete ring, represented by
an adic type-level source and the opaque prodiscrete inverse-limit target. -/
noncomputable def adicQuotientInverseLimitHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    WithTopology R I.adicTopology ≃ₜ
      adicQuotientInverseLimit I := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ n) := fun _ => ⊥
  let source := WithTopology.homeomorph
    (α := R) (topology := I.adicTopology)
  let algebraic := adicQuotientCompatibleFamiliesHomeomorph I
  let target := adicQuotientInverseLimitRepresentationHomeomorph I
  exact source.trans (algebraic.trans target.symm)

/-- The opaque positive-indexed projective-limit object
`lim_n R/I^(n+1)`. -/
def adicPositiveQuotientInverseLimit
    {R : Type*} [CommRing R] (I : Ideal R) : Type _ :=
  compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
    (fun {_ _} hmn =>
      Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn))

/-- The implementation representation of the positive-indexed ring limit. -/
def adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveQuotientInverseLimit I ≃
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
        (fun {_ _} hmn =>
          Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) := by
  unfold adicPositiveQuotientInverseLimit
  exact Equiv.refl _

/-- Positive-level compatible adic quotient families form a commutative ring. -/
instance adicPositiveQuotientInverseLimit.instCommRing
    {R : Type*} [CommRing R] (I : Ideal R) :
    CommRing (adicPositiveQuotientInverseLimit I) :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).commRing

/-- Defines `adicPositiveQuotientInverseLimitRepresentation`. -/
def adicPositiveQuotientInverseLimitRepresentation
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveQuotientInverseLimit I ≃+*
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
        (fun {_ _} hmn =>
          Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).ringEquiv

/-- Defines `adicPositiveQuotientInverseLimit_mk`. -/
def adicPositiveQuotientInverseLimit_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ (n + 1))
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn) (x n) = x m) :
    adicPositiveQuotientInverseLimit I :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).symm
    ⟨x, compatible⟩

/-- Defines `adicPositiveQuotientInverseLimit_eval`. -/
def adicPositiveQuotientInverseLimit_eval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicPositiveQuotientInverseLimit I →+* R ⧸ I ^ (n + 1) where
  toFun x :=
    (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

/-- Positive-level evaluation returns the selected adic quotient component. -/
@[simp]
theorem adicPositiveQuotientInverseLimit_eval_mk
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : ∀ n : ℕ, R ⧸ I ^ (n + 1))
    (compatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn) (x n) = x m)
    (n : ℕ) :
    adicPositiveQuotientInverseLimit_eval I n
        (adicPositiveQuotientInverseLimit_mk I x compatible) = x n := by
  rfl

/-- Positive adic inverse-limit elements are determined by all of their components. -/
@[ext]
theorem adicPositiveQuotientInverseLimit_ext
    {R : Type*} [CommRing R] (I : Ideal R)
    {x y : adicPositiveQuotientInverseLimit I}
    (h : ∀ n : ℕ, adicPositiveQuotientInverseLimit_eval I n x =
      adicPositiveQuotientInverseLimit_eval I n y) :
    x = y := by
  apply (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).injective
  apply Subtype.ext
  funext n
  exact h n

/-- Positive-level evaluation is compatible with the factor map between ideal powers. -/
theorem adicPositiveQuotientInverseLimit_eval_factorPow
    {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hmn : m ≤ n)
    (x : adicPositiveQuotientInverseLimit I) :
    Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)
        (adicPositiveQuotientInverseLimit_eval I n x) =
      adicPositiveQuotientInverseLimit_eval I m x :=
  (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).2 hmn

/-- The positive adic inverse limit carries the topology induced by its discrete coordinates. -/
noncomputable instance adicPositiveQuotientInverseLimit.instTopologicalSpace
    {R : Type*} [CommRing R] (I : Ideal R) :
    TopologicalSpace (adicPositiveQuotientInverseLimit I) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  exact
    (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).topologicalSpace

 noncomputable def
    adicPositiveQuotientInverseLimitRepresentationHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) :
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
    adicPositiveQuotientInverseLimit I ≃ₜ
      compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
        (fun {_ _} hmn =>
          Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) := by
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  exact
    (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I).homeomorph

/-- Defines `adicPositiveQuotientInverseLimit_discreteEval`. -/
def adicPositiveQuotientInverseLimit_discreteEval
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    adicPositiveQuotientInverseLimit I → DiscreteAdicQuotient I (n + 1) :=
  fun x => DiscreteAdicQuotient.of I (n + 1)
    (adicPositiveQuotientInverseLimit_eval I n x)

/-- Every positive-level coordinate evaluation into a discrete adic quotient is continuous. -/
theorem adicPositiveQuotientInverseLimit_discreteEval_continuous
    {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Continuous (adicPositiveQuotientInverseLimit_discreteEval I n) := by
  let : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  let representation :=
    adicPositiveQuotientInverseLimitRepresentationHomeomorph I
  have hraw : Continuous fun x : adicPositiveQuotientInverseLimit I =>
      (adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n :=
    (continuous_apply n).comp
      (continuous_subtype_val.comp representation.continuous)
  have hmodel :=
    (DiscreteAdicQuotient.homeomorph I (n + 1)).symm.continuous.comp hraw
  change Continuous (fun x : adicPositiveQuotientInverseLimit I =>
    DiscreteAdicQuotient.of I (n + 1)
      ((adicPositiveQuotientInverseLimitCompatibleFamiliesEquiv I x).1 n))
  exact hmodel

/-- Defines `adicQuotientInverseLimit_toPositive`. -/
def adicQuotientInverseLimit_toPositive
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I →
      adicPositiveQuotientInverseLimit I :=
  fun x =>
    adicPositiveQuotientInverseLimit_mk I
      (fun n => adicQuotientInverseLimit_eval I (n + 1) x)
      (fun hmn =>
        adicQuotientInverseLimit_eval_factorPow I
          (Nat.succ_le_succ hmn) x)

/-- Defines `adicPositiveQuotientInverseLimit_toAll`. -/
def adicPositiveQuotientInverseLimit_toAll
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicPositiveQuotientInverseLimit I →
      adicQuotientInverseLimit I :=
  fun x =>
    adicQuotientInverseLimit_mk I (fun n => match n with
      | 0 => 0
      | k + 1 => adicPositiveQuotientInverseLimit_eval I k x)
    (by
      intro m n hmn
      cases m with
      | zero =>
          have : Subsingleton (R ⧸ I ^ 0) := by
            simpa only [pow_zero, Ideal.one_eq_top] using
              (inferInstance : Subsingleton (R ⧸ (⊤ : Ideal R)))
          exact Subsingleton.elim _ _
      | succ m =>
          cases n with
          | zero => cases hmn
          | succ n =>
              exact adicPositiveQuotientInverseLimit_eval_factorPow I
                (Nat.succ_le_succ_iff.mp hmn) x)

/-- Restricting an all-level adic family to positive levels and extending back is the identity. -/
theorem adicPositiveQuotientInverseLimit_toPositive_toAll
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicPositiveQuotientInverseLimit I) :
    adicQuotientInverseLimit_toPositive I
        (adicPositiveQuotientInverseLimit_toAll I x) = x := by
  ext n
  rfl

/-- Extending a positive-level adic family and restricting again is the identity. -/
theorem adicQuotientInverseLimit_toAll_toPositive
    {R : Type*} [CommRing R] (I : Ideal R)
    (x : adicQuotientInverseLimit I) :
    adicPositiveQuotientInverseLimit_toAll I
        (adicQuotientInverseLimit_toPositive I x) = x := by
  ext n
  cases n with
  | zero =>
      have : Subsingleton (R ⧸ I ^ 0) := by
        simpa only [pow_zero, Ideal.one_eq_top] using
          (inferInstance : Subsingleton (R ⧸ (⊤ : Ideal R)))
      exact Subsingleton.elim _ _
  | succ n =>
      rfl

/-- The all-level quotient inverse limit is equivalent to the canonical
positive-indexed one. -/
def adicQuotientInverseLimitEquivPositive
    {R : Type*} [CommRing R] (I : Ideal R) :
    adicQuotientInverseLimit I ≃+*
      adicPositiveQuotientInverseLimit I where
  toFun := adicQuotientInverseLimit_toPositive I
  invFun := adicPositiveQuotientInverseLimit_toAll I
  left_inv := adicQuotientInverseLimit_toAll_toPositive I
  right_inv := adicPositiveQuotientInverseLimit_toPositive_toAll I
  map_mul' x y := by
    ext n
    rfl
  map_add' x y := by
    ext n
    rfl

/-- The adic inverse-limit equivalence, canonical map from a ring to the positive-indexed
projective limit of its quotients. -/
def adicPositiveQuotientInverseLimit_canonicalMap
    {R : Type*} [CommRing R] (I : Ideal R) :
    R →+* adicPositiveQuotientInverseLimit I where
  toFun x := adicPositiveQuotientInverseLimit_mk I
    (fun n => Ideal.Quotient.mk (I ^ (n + 1)) x)
    (fun _ => rfl)
  map_one' := by ext n; rfl
  map_mul' x y := by ext n; rfl
  map_zero' := by ext n; rfl
  map_add' x y := by ext n; rfl

/-- The adic inverse-limit equivalence, if `R` is complete for the `I`-adic topology, the
canonical map `R → lim_n R/I^(n+1)` is a ring isomorphism. -/
def adicPositiveQuotientInverseLimitEquiv
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    R ≃+* adicPositiveQuotientInverseLimit I :=
  (adicQuotientInverseLimitEquiv I).trans
    (adicQuotientInverseLimitEquivPositive I)

/-- The positive-indexed projective-limit isomorphism is induced by reduction
modulo `I^(n+1)` in each coordinate. -/
theorem adicPositiveQuotientInverseLimitEquiv_apply
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (x : R) (n : ℕ) :
    adicPositiveQuotientInverseLimit_eval I n
        (adicPositiveQuotientInverseLimitEquiv I x) =
      Ideal.Quotient.mk (I ^ (n + 1)) x :=
  adicQuotientInverseLimitEquiv_apply I x (n + 1)

 noncomputable def adicPositiveQuotientCompatibleFamiliesHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    letI : TopologicalSpace R := I.adicTopology
    letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
    R ≃ₜ compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
      (fun {_ _} hmn =>
        Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  letI : (n : ℕ) → DiscreteTopology (R ⧸ I ^ (n + 1)) := fun _ => ⟨rfl⟩
  let e := (adicPositiveQuotientInverseLimitEquiv I).trans
    (adicPositiveQuotientInverseLimitRepresentation I)
  let c := (adicPositiveQuotientInverseLimitRepresentation I).toRingHom.comp
    (adicPositiveQuotientInverseLimit_canonicalMap I)
  refine
    { toFun := fun x => c x
      invFun := fun q => e.symm q
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    have hc : c x = e x := by
      ext n
      exact (adicPositiveQuotientInverseLimitEquiv_apply I x n).symm
    change e.symm (c x) = x
    rw [hc]
    exact e.left_inv x
  · intro q
    ext n
    change Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = q.1 n
    calc
      Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = (e (e.symm q)).1 n :=
        (adicPositiveQuotientInverseLimitEquiv_apply I (e.symm q) n).symm
      _ = q.1 n := by simp [e.apply_symm_apply q]
  · change Continuous fun x : R => c x
    exact Continuous.subtype_mk
      (continuous_pi fun n => by
        simpa [c, adicPositiveQuotientInverseLimit_canonicalMap] using
          (quotient_mk_continuous_adic_raw I (n + 1)))
      (by
        intro x m n hmn
        rfl)
  · rw [continuous_iff_continuousAt]
    intro q
    rw [ContinuousAt, Filter.tendsto_def]
    intro s hs
    rcases (Ideal.hasBasis_nhds_adic I (e.symm q)).mem_iff.mp hs with
      ⟨n, _hn, hns⟩
    let cylinder : Set
        (compatibleRingFamilies (fun n : ℕ => R ⧸ I ^ (n + 1))
          (fun {_ _} hmn =>
            Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn))) :=
      {q' | q'.1 n = q.1 n}
    have hcont_coord :
        Continuous fun q' : compatibleRingFamilies
            (fun n : ℕ => R ⧸ I ^ (n + 1))
            (fun {_ _} hmn =>
              Ideal.Quotient.factorPow I (Nat.succ_le_succ hmn)) =>
          q'.1 n := by
      exact (continuous_apply n).comp continuous_subtype_val
    have hcyl_open : IsOpen cylinder := by
      exact
        (isOpen_discrete ({q.1 n} : Set (R ⧸ I ^ (n + 1)))).preimage
          hcont_coord
    have hqmem : q ∈ cylinder := rfl
    exact mem_of_superset (hcyl_open.mem_nhds hqmem) (by
      intro q' hq'
      apply hns
      have hred' : Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q') = q'.1 n := by
        calc
          Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q') = (e (e.symm q')).1 n :=
            (adicPositiveQuotientInverseLimitEquiv_apply
              I (e.symm q') n).symm
          _ = q'.1 n := by simp [e.apply_symm_apply q']
      have hred : Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = q.1 n := by
        calc
          Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) = (e (e.symm q)).1 n :=
            (adicPositiveQuotientInverseLimitEquiv_apply
              I (e.symm q) n).symm
          _ = q.1 n := by simp [e.apply_symm_apply q]
      have hmk : Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q') =
          Ideal.Quotient.mk (I ^ (n + 1)) (e.symm q) := by
        rw [hred', hred, hq']
      have hmem_succ : e.symm q' - e.symm q ∈ I ^ (n + 1) := by
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem
          (I := I ^ (n + 1)) (x := e.symm q') (y := e.symm q)).1 hmk
      have hmem : e.symm q' - e.symm q ∈ I ^ n :=
        Ideal.pow_le_pow_right (Nat.le_succ n) hmem_succ
      refine ⟨e.symm q' - e.symm q, hmem, ?_⟩
      ring)

/-- The positive-indexed topological inverse-limit equivalence with both
topologies fixed by their types. -/
noncomputable def adicPositiveQuotientInverseLimitHomeomorph
    {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    WithTopology R I.adicTopology ≃ₜ
      adicPositiveQuotientInverseLimit I := by
  letI : TopologicalSpace R := I.adicTopology
  letI : (n : ℕ) → TopologicalSpace (R ⧸ I ^ (n + 1)) := fun _ => ⊥
  let source := WithTopology.homeomorph
    (α := R) (topology := I.adicTopology)
  let algebraic := adicPositiveQuotientCompatibleFamiliesHomeomorph I
  let target := adicPositiveQuotientInverseLimitRepresentationHomeomorph I
  exact source.trans (algebraic.trans target.symm)

end Valuations
end LubinTate

end

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.CompleteDVRExpansion
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Coefficients for a complete DVR expansion

This file formalizes the recursive coefficient construction in the recursive coefficient proof.  Given a section of the residue map and a uniformizer `π`, every element
of the valuation ring has uniquely determined successive representative
coefficients and remainders satisfying

`u = a 0 + a 1 * π + ... + a (n - 1) * π ^ (n - 1) + π ^ n * b n`.
-/

noncomputable section

namespace LubinTate
namespace Valuations

universe u v

open ValuationTheory.DiscreteValuationField

/-- A normalized system of representatives for the residue field of a local
ring.  This common structure is used both for the original valuation ring and
for the valuation ring in its completion. -/
structure residueRepresentativeSystemOf
    (O : Type u) [CommRing O] [IsLocalRing O] where
  /-- The chosen representative of each residue class. -/
  repr : IsLocalRing.ResidueField O → O
  /-- Reducing a chosen representative recovers its residue class. -/
  residue_repr : ∀ a : IsLocalRing.ResidueField O,
    IsLocalRing.residue O (repr a) = a
  /-- The zero residue class is represented by zero. -/
  repr_zero : repr 0 = 0

namespace residueRepresentativeSystemOf

variable (O : Type u) [CommRing O] [IsLocalRing O]

/-- A normalized representative system exists by surjectivity of the residue
map. -/
noncomputable def ofChoice : residueRepresentativeSystemOf O := by
  classical
  refine
    { repr := fun a =>
        if ha : a = 0 then 0 else Classical.choose (IsLocalRing.residue_surjective a)
      residue_repr := ?_
      repr_zero := ?_ }
  · intro a
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha, Classical.choose_spec (IsLocalRing.residue_surjective a)]
  · simp

end residueRepresentativeSystemOf

/-- A system of representatives for the residue field of a complete DVF
valuation ring, encoded as a section of the residue map and normalized at
zero. -/
abbrev residueRepresentativeSystem
    {K : Type u} [Field K]
    (F : CompleteDVF.{u, v} K) :=
  residueRepresentativeSystemOf F.valuationSubring

namespace residueRepresentativeSystem

variable {K : Type u} [Field K]
variable (F : CompleteDVF.{u, v} K)

/-- A representative system exists by surjectivity of the residue map. -/
noncomputable def ofChoice : residueRepresentativeSystem F := by
  exact residueRepresentativeSystemOf.ofChoice F.valuationSubring

end residueRepresentativeSystem

variable {K : Type u} [Field K]
variable (F : CompleteDVF.{u, v} K)

/-- One step of the digit expansion: subtract the chosen residue
representative, then divide by the uniformizer. -/
theorem exists_remainder_step
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (r : F.valuationSubring) :
    ∃ b : F.valuationSubring,
      r = R.repr (F.residueMap r) + π * b := by
  have hres :
      F.residueMap (r - R.repr (F.residueMap r)) = 0 := by
    simp [map_sub, R.residue_repr]
  have hmem :
      r - R.repr (F.residueMap r) ∈ F.maximalIdeal :=
    (F.residue_eq_zero_iff _).1 hres
  have hspan :
      r - R.repr (F.residueMap r) ∈
        Ideal.span ({π} : Set F.valuationSubring) := by
    simpa [F.maximalIdeal_eq_span_uniformizer hπ] using hmem
  rcases (Ideal.mem_span_singleton.mp hspan) with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  rw [sub_eq_iff_eq_add] at hb
  simpa [add_comm] using hb

/-- The recursively defined remainders in the expansion of `u`. -/
noncomputable def remainder
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) :
    ℕ → F.valuationSubring
  | 0 => u
  | n + 1 =>
      Classical.choose
        (exists_remainder_step F R π hπ
          (remainder R π hπ u n))

/-- The recursively defined representative coefficients in the expansion of
`u`. -/
noncomputable def coeff
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    F.valuationSubring :=
  R.repr (F.residueMap (remainder F R π hπ u n))

/-- The defining recursion for the remainders and coefficients. -/
theorem remainder_step
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    remainder F R π hπ u n =
      coeff F R π hπ u n +
        π * remainder F R π hπ u (n + 1) := by
  exact
    Classical.choose_spec
      (exists_remainder_step F R π hπ
        (remainder F R π hπ u n))

/-- Adding a multiple of the uniformizer does not change the residue class. -/
theorem residueMap_add_uniformizer_mul
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (a b : F.valuationSubring) :
    F.residueMap (a + π * b) = F.residueMap a := by
  have hπ_res : F.residueMap π = 0 :=
    (F.residue_eq_zero_iff π).2 (F.uniformizer_mem_maximalIdeal hπ)
  rw [map_add, map_mul, hπ_res, zero_mul, add_zero]

/-- Recursive uniqueness of the coefficient and remainder sequences in the
valuation-ring part of the complete-DVR expansion. -/
theorem coeff_remainder_unique
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring)
    (c b : ℕ → F.valuationSubring)
    (hb0 : b 0 = u)
    (hstep : ∀ n : ℕ, b n = c n + π * b (n + 1))
    (hcoeff_repr : ∀ n : ℕ, ∃ a : F.residueField, c n = R.repr a) :
    ∀ n : ℕ,
      b n = remainder F R π hπ u n ∧
        c n = coeff F R π hπ u n := by
  classical
  have hπ_ne : π ≠ 0 := by
    intro hzero
    exact hπ.ne_zero (by simpa using congrArg (fun x : F.valuationSubring => (x : K)) hzero)
  have coeff_eq_of_remainder_eq :
      ∀ n : ℕ,
        b n = remainder F R π hπ u n →
          c n = coeff F R π hπ u n := by
    intro n hb
    rcases hcoeff_repr n with ⟨a, ha⟩
    have hres_eq : F.residueMap (b n) = F.residueMap (c n) := by
      rw [hstep n]
      exact residueMap_add_uniformizer_mul F π hπ
        (c n) (b (n + 1))
    calc
      c n = R.repr a := ha
      _ = R.repr (F.residueMap (c n)) := by rw [ha, R.residue_repr]
      _ = R.repr (F.residueMap (b n)) := by rw [hres_eq]
      _ = coeff F R π hπ u n := by
          simp [coeff, hb]
  have next_remainder_eq_of :
      ∀ n : ℕ,
        b n = remainder F R π hπ u n →
          c n = coeff F R π hπ u n →
            b (n + 1) = remainder F R π hπ u (n + 1) := by
    intro n hb hc
    have hmul : π * b (n + 1) =
        π * remainder F R π hπ u (n + 1) := by
      apply add_left_cancel (a := coeff F R π hπ u n)
      calc
        coeff F R π hπ u n + π * b (n + 1)
            = c n + π * b (n + 1) := by rw [hc]
        _ = b n := (hstep n).symm
        _ = remainder F R π hπ u n := hb
        _ = coeff F R π hπ u n +
              π * remainder F R π hπ u (n + 1) :=
            remainder_step F R π hπ u n
    exact mul_left_cancel₀ hπ_ne hmul
  intro n
  induction n with
  | zero =>
      have hb : b 0 = remainder F R π hπ u 0 := by
        simp [remainder, hb0]
      exact ⟨hb, coeff_eq_of_remainder_eq 0 hb⟩
  | succ n ih =>
      have hb_succ : b (n + 1) = remainder F R π hπ u (n + 1) :=
        next_remainder_eq_of n ih.1 ih.2
      exact ⟨hb_succ, coeff_eq_of_remainder_eq (n + 1) hb_succ⟩

/-- Laurent-unit decomposition in a complete DVF: every nonzero field element
is a power of the chosen uniformizer times a valuation-ring unit. -/
theorem exists_laurent_unit
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : F.valuationSubring,
      IsUnit u ∧ x = (π : K) ^ m * (u : K) := by
  classical
  rcases F.valuation.valuationSubring.mem_or_inv_mem x with hxmem | hxinvmem
  · let r : F.valuationSubring := ⟨x, hxmem⟩
    have hr : r ≠ 0 := by
      intro hr0
      exact hx (by simpa [r] using congrArg (fun y : F.valuationSubring => (y : K)) hr0)
    rcases Valuation.exists_pow_Uniformizer (v := F.valuation) hr
        (Valuation.Uniformizer.mk π hπ) with ⟨n, u, hu⟩
    let u0 : F.valuationSubring := u.val
    have hu0 : IsUnit u0 := by
      simp [u0]
    have hcoe_pow :
        ((π ^ n : F.valuationSubring) : K) = (π : K) ^ n := by
      exact map_pow F.valuation.integer.subtype π n
    refine ⟨(n : ℤ), u0, hu0, ?_⟩
    calc
      x = ((π ^ n : F.valuationSubring) : K) * (u0 : K) := by
        change x = ((π ^ n : F.valuationSubring) : K) * (u0 : K) at hu
        exact hu
      _ = (π : K) ^ (n : ℤ) * (u0 : K) := by
        rw [hcoe_pow, zpow_natCast]
  · let r : F.valuationSubring := ⟨x⁻¹, hxinvmem⟩
    have hr : r ≠ 0 := by
      intro hr0
      have hxinv0 : x⁻¹ = 0 := by
        simpa [r] using congrArg (fun y : F.valuationSubring => (y : K)) hr0
      exact inv_ne_zero hx hxinv0
    rcases Valuation.exists_pow_Uniformizer (v := F.valuation) hr
        (Valuation.Uniformizer.mk π hπ) with ⟨n, u, hu⟩
    let u0 : F.valuationSubring := (u⁻¹).val
    have hu0 : IsUnit u0 := by
      simp [u0]
    have hcoe_pow :
        ((π ^ n : F.valuationSubring) : K) = (π : K) ^ n := by
      exact map_pow F.valuation.integer.subtype π n
    have huK : x⁻¹ = (π : K) ^ n * ((u.val : F.valuationSubring) : K) := by
      calc
        x⁻¹ = ((π ^ n : F.valuationSubring) : K) *
            ((u.val : F.valuationSubring) : K) := by
          change x⁻¹ = ((π ^ n : F.valuationSubring) : K) *
            ((u.val : F.valuationSubring) : K) at hu
          exact hu
        _ = (π : K) ^ n * ((u.val : F.valuationSubring) : K) := by
          rw [hcoe_pow]
    have huinv : (((u.val : F.valuationSubring) : K))⁻¹ = (u0 : K) := by
      have hmulO :
          (u.val : F.valuationSubring) * ((u⁻¹).val : F.valuationSubring) = 1 :=
        Units.mul_inv u
      have hmulK : ((u.val : F.valuationSubring) : K) * (u0 : K) = 1 := by
        change
          (((u.val : F.valuationSubring) * ((u⁻¹).val : F.valuationSubring) :
              F.valuationSubring) : K) = (1 : K)
        rw [hmulO]
        rfl
      exact inv_eq_of_mul_eq_one_right hmulK
    refine ⟨-((n : ℤ)), u0, hu0, ?_⟩
    calc
      x = (x⁻¹)⁻¹ := by rw [inv_inv]
      _ = ((π : K) ^ n * ((u.val : F.valuationSubring) : K))⁻¹ := by rw [huK]
      _ = (((u.val : F.valuationSubring) : K))⁻¹ * ((π : K) ^ n)⁻¹ := by
        rw [mul_inv_rev]
      _ = ((π : K) ^ n)⁻¹ * (((u.val : F.valuationSubring) : K))⁻¹ := by
        rw [mul_comm]
      _ = (π : K) ^ (-((n : ℤ))) * (u0 : K) := by
        rw [huinv]
        rw [zpow_neg, zpow_natCast]

/-- The uniformizer exponent in a Laurent-unit decomposition is unique. -/
theorem laurent_exponent_unique
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {m n : ℤ} {u w : F.valuationSubring}
    (hu : IsUnit u) (hw : IsUnit w)
    (h : (π : K) ^ m * (u : K) = (π : K) ^ n * (w : K)) :
    m = n := by
  have huval : F.valuation (u : K) = 1 := by
    change F.valuation ((algebraMap F.valuationSubring K) u) = 1
    exact
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers F.valuation) (x := u)).mp hu
  have hwval : F.valuation (w : K) = 1 := by
    change F.valuation ((algebraMap F.valuationSubring K) w) = 1
    exact
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers F.valuation) (x := w)).mp hw
  have hval :
      F.valuation ((π : K) ^ m * (u : K)) =
        F.valuation ((π : K) ^ n * (w : K)) :=
    congrArg F.valuation h
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, huval, hwval, mul_one, mul_one] at hval
  exact zpow_right_injective₀ hπ.val_pos (ne_of_lt hπ.val_lt_one) hval

/-- The Laurent-unit part of the complete-DVR expansion is unique: if two unit
decompositions with powers of the same uniformizer represent the same field
element, then both the exponent and the unit agree. -/
theorem laurent_unit_unique
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {m n : ℤ} {u w : F.valuationSubring}
    (hu : IsUnit u) (hw : IsUnit w)
    (h : (π : K) ^ m * (u : K) = (π : K) ^ n * (w : K)) :
    m = n ∧ u = w := by
  have hm : m = n := laurent_exponent_unique F π hπ hu hw h
  subst n
  have hπ_ne : (π : K) ≠ 0 := hπ.ne_zero
  have hpow_ne : (π : K) ^ m ≠ 0 := zpow_ne_zero m hπ_ne
  have hu_eq : (u : K) = (w : K) := mul_left_cancel₀ hpow_ne h
  exact ⟨rfl, Subtype.ext hu_eq⟩

/-- Finite partial sums of the `π`-adic representative expansion. -/
noncomputable def partialSum
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) :
    ℕ → F.valuationSubring
  | 0 => 0
  | n + 1 =>
      partialSum R π hπ u n +
        coeff F R π hπ u n * π ^ n

/-- Finite-stage expansion with a remainder term. -/
theorem partialSum_add_remainder
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    u =
      partialSum F R π hπ u n +
        π ^ n * remainder F R π hπ u n := by
  induction n with
  | zero =>
      simp [partialSum, remainder]
  | succ n ih =>
      calc
        u =
            partialSum F R π hπ u n +
              π ^ n * remainder F R π hπ u n := ih
        _ =
            partialSum F R π hπ u n +
              π ^ n *
                (coeff F R π hπ u n +
                  π * remainder F R π hπ u (n + 1)) := by
          rw [remainder_step F R π hπ u n]
        _ =
            partialSum F R π hπ u (n + 1) +
              π ^ (n + 1) * remainder F R π hπ u (n + 1) := by
          change
            partialSum F R π hπ u n +
                π ^ n *
                  (coeff F R π hπ u n +
                    π * remainder F R π hπ u (n + 1)) =
              (partialSum F R π hπ u n +
                  coeff F R π hπ u n * π ^ n) +
                π ^ (n + 1) * remainder F R π hπ u (n + 1)
          rw [pow_succ]
          ring

/-- The finite expansion gives the correct residue modulo `π ^ n`. -/
theorem partialSum_congr
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    u - partialSum F R π hπ u n ∈ F.maximalIdeal ^ n := by
  let ps := partialSum F R π hπ u n
  let rem := remainder F R π hπ u n
  have hsum :
      u = ps + π ^ n * rem := by
    simpa [ps, rem] using
      partialSum_add_remainder F R π hπ u n
  have hdiff :
      u - ps = π ^ n * rem := by
    nth_rewrite 1 [hsum]
    ring
  have hpow :
      π ^ n * rem ∈
        Ideal.span ({π ^ n} : Set F.valuationSubring) := by
    rw [Ideal.mem_span_singleton]
    exact ⟨rem, by rw [mul_comm]⟩
  have hspan_eq := F.maximalIdeal_pow_eq_span_uniformizer_pow hπ n
  simpa [ps, rem, hdiff, hspan_eq] using hpow

/-- Convergence of the finite partial sums in the maximal-ideal adic
topology, represented on a type-level topological copy of the valuation
ring. -/
def PartialSumsConvergeAdically
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) : Prop :=
  Filter.Tendsto
    (fun n =>
      WithTopology.toTopology F.maximalIdeal.adicTopology
        (partialSum F R π hπ u n))
    Filter.atTop
    (nhds
      (WithTopology.toTopology F.maximalIdeal.adicTopology u))

/-- The finite partial sums converge to `u` in the type-level model of the
maximal-ideal adic topology. -/
theorem partialSum_tendsto_adic
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) :
    PartialSumsConvergeAdically F R π hπ u := by
  classical
  unfold PartialSumsConvergeAdically
  apply WithTopology.tendsto_nhds_iff.mpr
  let : TopologicalSpace F.valuationSubring := F.maximalIdeal.adicTopology
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_atTop_sets]
  rcases (Ideal.hasBasis_nhds_adic F.maximalIdeal u).mem_iff.mp hs with
    ⟨m, _hm, hms⟩
  refine ⟨m, ?_⟩
  intro n hn
  apply hms
  let ps := partialSum F R π hπ u n
  refine ⟨ps - u, ?_, ?_⟩
  · have hcongr : u - ps ∈ F.maximalIdeal ^ n := by
      simpa [ps] using partialSum_congr F R π hπ u n
    have hneg : ps - u ∈ F.maximalIdeal ^ n := by
      simpa [ps, sub_eq_add_neg] using
        (F.maximalIdeal ^ n).neg_mem hcongr
    exact Ideal.pow_le_pow_right hn hneg
  · simp [ps, sub_eq_add_neg]

/-- The residue of each coefficient is the residue of the corresponding
remainder. -/
theorem residue_coeff
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
      F.residueMap (coeff F R π hπ u n) =
      F.residueMap (remainder F R π hπ u n) := by
  simp [coeff, R.residue_repr]

/-- The first digit of a unit is nonzero. -/
theorem coeff_zero_ne_zero_of_isUnit
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {u : F.valuationSubring} (hu : IsUnit u) :
    coeff F R π hπ u 0 ≠ 0 := by
  intro hzero
  have hres_coeff :
      F.residueMap (coeff F R π hπ u 0) = 0 := by
    simp [hzero]
  have hres_u : F.residueMap u = 0 := by
    have hcoeff :=
      residue_coeff F R π hπ u 0
    rw [hres_coeff] at hcoeff
    simpa [remainder] using hcoeff.symm
  have hne : F.residueMap u ≠ 0 :=
    (F.residue_ne_zero_iff_isUnit u).2 hu
  exact hne hres_u

/-- The complete-DVR expansion, existence-side Laurent expansion data for a nonzero field
element: after extracting the uniformizer power, the unit part has a
convergent representative expansion with nonzero first digit. -/
theorem exists_laurent_expansion_data
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : F.valuationSubring,
      IsUnit u ∧
        x = (π : K) ^ m * (u : K) ∧
        coeff F R π hπ u 0 ≠ 0 ∧
        PartialSumsConvergeAdically F R π hπ u ∧
        ∀ n : ℕ,
          x =
            (π : K) ^ m *
              (((partialSum F R π hπ u n +
                π ^ n * remainder F R π hπ u n) :
                  F.valuationSubring) : K) := by
  rcases exists_laurent_unit F π hπ hx with ⟨m, u, hu, hx_eq⟩
  refine
    ⟨m, u, hu, hx_eq, coeff_zero_ne_zero_of_isUnit F R π hπ hu,
      partialSum_tendsto_adic F R π hπ u, ?_⟩
  intro n
  have hstage : (u : K) =
      (((partialSum F R π hπ u n +
        π ^ n * remainder F R π hπ u n) :
          F.valuationSubring) : K) := by
    simpa using
      congrArg (fun y : F.valuationSubring => (y : K))
        (partialSum_add_remainder F R π hπ u n)
  rw [hx_eq, hstage]

/-- The complete-DVR expansion, the canonical Laurent-series representation predicate.
The element `x` is represented as
`π^m * (a₀ + a₁π + a₂π² + ⋯)`, where the coefficients are the canonical
representatives attached to the unit part `u`. -/
def isLaurentExpansion
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (x : K) (m : ℤ) (u : F.valuationSubring) : Prop :=
  IsUnit u ∧
    x = (π : K) ^ m * (u : K) ∧
      coeff F R π hπ u 0 ≠ 0 ∧
        PartialSumsConvergeAdically F R π hπ u ∧
        ∀ n : ℕ,
          x =
            (π : K) ^ m *
              (((partialSum F R π hπ u n +
                π ^ n * remainder F R π hπ u n) :
                  F.valuationSubring) : K)

/-- The complete-DVR expansion, public form: every nonzero element of a complete
discretely valued field has a unique convergent Laurent expansion with respect
to the chosen uniformizer and residue representative system. -/
theorem exists_unique_laurent_expansion
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {x : K} (hx : x ≠ 0) :
    ∃! p : ℤ × F.valuationSubring,
      isLaurentExpansion F R π hπ x p.1 p.2 := by
  rcases exists_laurent_expansion_data F R π hπ hx with
    ⟨m, u, hu, hx_eq, hcoeff0, htendsto, hstage⟩
  refine ⟨(m, u), ?_, ?_⟩
  · exact ⟨hu, hx_eq, hcoeff0, htendsto, hstage⟩
  · intro p hp
    rcases p with ⟨n, w⟩
    rcases hp with ⟨hw, hx_eq_w, _hcoeff0_w, _htendsto_w, _hstage_w⟩
    have hsame :
        (π : K) ^ m * (u : K) = (π : K) ^ n * (w : K) := by
      rw [← hx_eq, ← hx_eq_w]
    rcases laurent_unit_unique F π hπ hu hw hsame with
      ⟨hm, huw⟩
    exact Prod.ext hm.symm huw.symm

end Valuations
end LubinTate

end

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.AddVal
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Normalized additive valuations on discrete valuation rings

This file supplies general-purpose facts about Mathlib's normalized additive
valuation on a discrete valuation ring which are independent of any chosen
valued-field presentation.
-/

noncomputable section

universe u

namespace IsDiscreteValuationRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Membership in a power of the maximal ideal is detected by the normalized
additive valuation. -/
theorem mem_maximalIdeal_pow_iff_addVal_ge (a : R) (n : ℕ) :
    a ∈ IsLocalRing.maximalIdeal R ^ n ↔ (n : ℕ∞) ≤ addVal R a := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← addVal_le_iff_dvd, hϖ.addVal_pow]

/-- A ring automorphism of a discrete valuation ring preserves its normalized
additive valuation. -/
@[simp] theorem addVal_ringEquiv (e : R ≃+* R) (a : R) :
    addVal R (e a) = addVal R a := by
  by_cases ha : a = 0
  · subst a
    simp
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, u, ha_decomp⟩ := eq_unit_mul_pow_irreducible ha hϖ
  have hmapϖ : Irreducible (e ϖ) := hϖ.map e
  have hmap_decomp :
      e a = (Units.map e.toMonoidHom u : R) * (e ϖ) ^ n := by
    rw [ha_decomp, map_mul, map_pow]
    rfl
  rw [addVal_def (e a) (Units.map e.toMonoidHom u) hmapϖ n hmap_decomp,
    addVal_def a u hϖ n ha_decomp]

end IsDiscreteValuationRing

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationAddVal
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Additive valuations in finite complete-DVF extensions

The normalized additive valuation on the target valuation ring restricts to
the ramification index times the normalized additive valuation on the base
valuation ring.  The proof is characteristic-independent and follows from the
ideal identity
`m_K · O_L = m_L ^ e`.
-/

noncomputable section

universe u v w x

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace ValuedExtension
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- The target normalized additive valuation of an element from the base
valuation ring is its base additive valuation multiplied by the ramification
index.  This includes the zero element, whose additive valuation is `⊤`. -/
theorem addVal_integerMap_eq_ramificationIndex_nsmul
    (a : base.valuationSubring) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap base.toDVF target.toDVF a) =
      ramificationIndex base.toDVF target.toDVF •
        IsDiscreteValuationRing.addVal base.valuationSubring a := by
  let e := ramificationIndex base.toDVF target.toDVF
  have he_ne : e ≠ 0 := by
    intro he
    have hle :=
      maximalIdeal_map_integerMap_le base.toDVF target.toDVF
    have hmap :=
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
        base target
    rw [show ramificationIndex base.toDVF target.toDVF = e from rfl,
      he, pow_zero] at hmap
    rw [hmap] at hle
    have hle_top :
        (⊤ : Ideal target.valuationSubring) ≤
          IsLocalRing.maximalIdeal target.valuationSubring := by
      simpa only [Ideal.one_eq_top] using hle
    exact
      (IsLocalRing.maximalIdeal.isMaximal
        target.valuationSubring).ne_top (top_unique hle_top)
  by_cases ha : a = 0
  · subst a
    have he_coe_ne : (e : ℕ∞) ≠ 0 := by
      exact_mod_cast he_ne
    rw [map_zero, IsDiscreteValuationRing.addVal_zero,
      IsDiscreteValuationRing.addVal_zero, nsmul_eq_mul,
      ENat.mul_top he_coe_ne]
  obtain ⟨pi, hpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible base.valuationSubring
  obtain ⟨varpi, hvarpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  obtain ⟨m, unit, ha_decomp⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hpi
  have hspan :
      Ideal.span
          ({integerMap base.toDVF target.toDVF pi} :
            Set target.valuationSubring) =
        Ideal.span ({varpi ^ e} : Set target.valuationSubring) := by
    calc
      Ideal.span
          ({integerMap base.toDVF target.toDVF pi} :
            Set target.valuationSubring) =
          Ideal.map (integerMap base.toDVF target.toDVF)
            (Ideal.span ({pi} : Set base.valuationSubring)) := by
              rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.map (integerMap base.toDVF target.toDVF)
          base.maximalIdeal := by
            rw [show base.maximalIdeal =
                IsLocalRing.maximalIdeal base.valuationSubring from rfl,
              hpi.maximalIdeal_eq]
      _ = target.maximalIdeal ^ e := by
            exact
              maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
                base target
      _ = Ideal.span ({varpi ^ e} : Set target.valuationSubring) := by
            rw [show target.maximalIdeal =
                IsLocalRing.maximalIdeal target.valuationSubring from rfl,
              hvarpi.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hmap_uniformizer :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (integerMap base.toDVF target.toDVF pi) =
        (e : ℕ∞) := by
    calc
      IsDiscreteValuationRing.addVal target.valuationSubring
          (integerMap base.toDVF target.toDVF pi) =
          IsDiscreteValuationRing.addVal target.valuationSubring
            (varpi ^ e) :=
        (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2
          (Ideal.span_singleton_eq_span_singleton.mp hspan)
      _ = (e : ℕ∞) := hvarpi.addVal_pow e
  rw [ha_decomp, map_mul, map_pow,
    IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_pow, hmap_uniformizer,
    IsDiscreteValuationRing.addVal_def
      ((unit : base.valuationSubring) * pi ^ m)
      unit hpi m rfl]
  have hmap_unit :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (integerMap base.toDVF target.toDVF
            (unit : base.valuationSubring)) = 0 := by
    exact
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
        ((unit.isUnit : IsUnit (unit : base.valuationSubring)).map
          (integerMap base.toDVF target.toDVF))
  rw [hmap_unit, zero_add]
  simp [e, nsmul_eq_mul, mul_comm]

/-- The target additive valuation of the image of a base uniformizer is the
ramification index. -/
theorem addVal_integerMap_eq_ramificationIndex_of_irreducible
    {a : base.valuationSubring} (ha : Irreducible a) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap base.toDVF target.toDVF a) =
      (ramificationIndex base.toDVF target.toDVF : ℕ∞) := by
  rw [addVal_integerMap_eq_ramificationIndex_nsmul base target a,
    IsDiscreteValuationRing.addVal_uniformizer ha, nsmul_eq_mul, mul_one]

/-- If a base uniformizer remains a uniformizer after applying the
valuation-ring map, then the relative ramification index is one. -/
theorem ramificationIndex_eq_one_of_integerMap_uniformizer
    (a : base.valuationSubring)
    (ha : base.valuation.IsUniformizer (a : K))
    (hmap :
      target.valuation.IsUniformizer
        ((integerMap base.toDVF target.toDVF a :
          target.valuationSubring) : L)) :
    ramificationIndex base.toDVF target.toDVF = 1 := by
  have haIrreducible : Irreducible a :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer a).2
      (base.maximalIdeal_eq_span_uniformizer ha)
  have hmapIrreducible :
      Irreducible (integerMap base.toDVF target.toDVF a) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer
      (integerMap base.toDVF target.toDVF a)).2
      (target.maximalIdeal_eq_span_uniformizer hmap)
  have hadd :=
    addVal_integerMap_eq_ramificationIndex_nsmul base target a
  rw [IsDiscreteValuationRing.addVal_uniformizer hmapIrreducible,
    IsDiscreteValuationRing.addVal_uniformizer haIrreducible,
    nsmul_eq_mul, mul_one] at hadd
  have hcoe :
      (ramificationIndex base.toDVF target.toDVF : ℕ∞) = 1 :=
    hadd.symm
  exact_mod_cast hcoe

end ValuedExtension
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.Valuation.Topology.AdicContractingFixedPoint
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Fixed points of adically contracting additive maps

An additive endomorphism which sends `I ^ n` into `I ^ (n + 1)` is
topologically nilpotent for the `I`-adic topology.  Completeness therefore
solves the affine fixed-point equation

`x = b + T x`

uniquely.  The proof uses the successive approximations
`x₀ = 0`, `xₙ₊₁ = b + T xₙ` and mathlib's `IsPrecomplete.prec`.
-/

namespace IsAdicComplete

variable {R : Type*} [CommRing R]

 def contractingApproximation
    (T : R →+ R) (b : R) : ℕ → R
  | 0 => 0
  | n + 1 => b + T (contractingApproximation T b n)

private theorem contractingApproximation_succ
    (T : R →+ R) (b : R) (n : ℕ) :
    contractingApproximation T b (n + 1) =
      b + T (contractingApproximation T b n) :=
  rfl

private theorem ideal_smul_top_eq_self (J : Ideal R) :
    J • (⊤ : Submodule R R) = (J : Submodule R R) := by
  rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
    Submodule.restrictScalars_self]

private theorem map_smodEq_pow_succ
    (I : Ideal R) (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (n : ℕ) {x y : R}
    (hxy : x ≡ y [SMOD (I ^ n : Ideal R)]) :
    T x ≡ T y [SMOD (I ^ (n + 1) : Ideal R)] := by
  rw [SModEq.sub_mem, ← T.map_sub]
  exact hT n ((SModEq.sub_mem).1 hxy)

private theorem contractingApproximation_sub_mem_pow
    (I : Ideal R) (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b : R) :
    ∀ n, contractingApproximation T b n -
      contractingApproximation T b (n + 1) ∈ I ^ n := by
  intro n
  induction n with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact (Submodule.mem_top :
        contractingApproximation T b 0 -
          contractingApproximation T b (0 + 1) ∈ (⊤ : Ideal R))
  | succ n ih =>
      simpa only [contractingApproximation_succ,
        add_sub_add_left_eq_sub, ← T.map_sub] using hT n ih

private theorem contractingApproximation_limit_is_fixed
    (I : Ideal R) [IsHausdorff I R]
    (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b a : R)
    (ha : ∀ n, contractingApproximation T b n ≡
      a [SMOD (I ^ n : Ideal R)]) :
    a = b + T a := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  rw [ideal_smul_top_eq_self]
  have hpow :
      (I ^ (n + 1) : Ideal R) ≤ I ^ n :=
    Ideal.pow_le_pow_right (Nat.le_succ n)
  have haleft :
      a ≡ contractingApproximation T b (n + 1)
        [SMOD (I ^ n : Ideal R)] :=
    SModEq.mono hpow (ha (n + 1)).symm
  have hTcongr :
      T (contractingApproximation T b n) ≡ T a
        [SMOD (I ^ (n + 1) : Ideal R)] :=
    map_smodEq_pow_succ I T hT n (ha n)
  have haright :
      contractingApproximation T b (n + 1) ≡ b + T a
        [SMOD (I ^ n : Ideal R)] := by
    apply SModEq.mono hpow
    simpa only [contractingApproximation_succ] using
      SModEq.add
        (SModEq.rfl :
          b ≡ b [SMOD (I ^ (n + 1) : Ideal R)])
        hTcongr
  exact haleft.trans haright

private theorem eq_of_eq_add_of_maps_pow_succ
    (I : Ideal R) [IsHausdorff I R]
    (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b : R) {x y : R}
    (hx : x = b + T x) (hy : y = b + T y) :
    x = y := by
  have hsub : ∀ n, x - y ∈ I ^ n := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        exact (Submodule.mem_top : x - y ∈ (⊤ : Ideal R))
    | succ n ih =>
        rw [hx, hy, add_sub_add_left_eq_sub, ← T.map_sub]
        exact hT n ih
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  rw [ideal_smul_top_eq_self, SModEq.sub_mem]
  exact hsub n

/-- An additive endomorphism which raises the `I`-adic filtration by one
has a unique affine fixed point on an `I`-adically complete ring. -/
theorem existsUnique_eq_add_of_maps_pow_succ
    (I : Ideal R) [IsAdicComplete I R]
    (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b : R) :
    ∃! x : R, x = b + T x := by
  let x : ℕ → R := contractingApproximation T b
  have hcauchy : AdicCompletion.IsAdicCauchy I R x :=
    (AdicCompletion.isAdicCauchy_iff I R x).2 (by
      intro n
      rw [ideal_smul_top_eq_self, SModEq.sub_mem]
      simpa only [x] using contractingApproximation_sub_mem_pow I T hT b n)
  obtain ⟨a, ha⟩ :=
    (inferInstance : IsPrecomplete I R).prec hcauchy
  have ha' :
      ∀ n, x n ≡ a [SMOD (I ^ n : Ideal R)] := by
    intro n
    simpa only [ideal_smul_top_eq_self] using ha n
  have hfix : a = b + T a :=
    contractingApproximation_limit_is_fixed I T hT b a (by
      simpa only [x] using ha')
  refine ⟨a, hfix, ?_⟩
  intro y hy
  exact eq_of_eq_add_of_maps_pow_succ I T hT b hy hfix

end IsAdicComplete

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.AmbientUniformizer
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Uniformizers detected in an ambient complete discrete valuation field

An embedding into an ambient complete DVF can make a uniformizer easier to
recognize.  For a finite separable extension, uniqueness of the extended
valuation transports that recognition back to the chosen valuation.
-/

namespace ValuationTheory

noncomputable section

universe u v w x y z

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- An embedding into an ambient valued field restricts to valuation rings
whenever the chosen source valuation is equivalent to the pulled-back
ambient valuation. -/
noncomputable def valuationSubringMapOfIsEquivComap
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : _root_.Valuation L GammaL)
    (vM : _root_.Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι)) :
    vL.valuationSubring →+* vM.valuationSubring where
  toFun a :=
    ⟨ι (a : L), by
      have ha :
          vL (a : L) ≤ vL 1 :=
        by
          rw [map_one]
          exact a.property
      have hcomap :=
        (hEquiv.le_iff_le
          (x := (a : L)) (y := (1 : L))).1 ha
      change vM (ι (a : L)) ≤ 1
      simpa only [_root_.Valuation.comap_apply, map_one] using hcomap⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    simp
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' a b := by
    apply Subtype.ext
    simp

/-- The valuation-ring map induced by an equivalent ambient pullback acts
through the original field embedding. -/
@[simp]
theorem valuationSubringMapOfIsEquivComap_apply
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : _root_.Valuation L GammaL)
    (vM : _root_.Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι))
    (a : vL.valuationSubring) :
    ((valuationSubringMapOfIsEquivComap vL vM ι hEquiv a :
      vM.valuationSubring) : M) =
      ι (a : L) :=
  rfl

/-- The valuation-ring map induced by an equivalent ambient pullback is a
local homomorphism. -/
theorem valuationSubringMapOfIsEquivComap_isLocalHom
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : _root_.Valuation L GammaL)
    (vM : _root_.Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι)) :
    IsLocalHom
      (valuationSubringMapOfIsEquivComap vL vM ι hEquiv) := by
  let f := valuationSubringMapOfIsEquivComap vL vM ι hEquiv
  apply ((IsLocalRing.local_hom_TFAE f).out 2 1).mp
  rintro _ ⟨a, ha, rfl⟩
  have haVal : vL (a : L) < 1 :=
    (_root_.Valuation.mem_maximalIdeal_iff (v := vL)).1 ha
  have hlt :=
    (hEquiv.lt_iff_lt
      (x := (a : L)) (y := (1 : L))).1
      (by
        rw [map_one]
        exact haVal)
  exact (_root_.Valuation.mem_maximalIdeal_iff (v := vM)).2 <| by
    simpa only [f, valuationSubringMapOfIsEquivComap_apply,
      _root_.Valuation.comap_apply, map_one] using hlt

/-- The induced injection from the chosen residue field into the ambient
residue field. -/
noncomputable def residueFieldMapOfIsEquivComap
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : _root_.Valuation L GammaL)
    (vM : _root_.Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι)) :
    IsLocalRing.ResidueField vL.valuationSubring →+*
      IsLocalRing.ResidueField vM.valuationSubring := by
  letI :
      IsLocalHom
        (valuationSubringMapOfIsEquivComap vL vM ι hEquiv) :=
    valuationSubringMapOfIsEquivComap_isLocalHom vL vM ι hEquiv
  exact
    IsLocalRing.ResidueField.map
      (valuationSubringMapOfIsEquivComap vL vM ι hEquiv)

/-- Reduction modulo the maximal ideal commutes with compatible
automorphisms of the source and ambient valuation rings.  This is the
residue-field naturality needed when a finite valued subfield is realized
inside a larger complete discrete valuation field. -/
theorem residueFieldMapOfIsEquivComap_mapEquiv
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : _root_.Valuation L GammaL)
    (vM : _root_.Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι))
    (σL : vL.valuationSubring ≃+* vL.valuationSubring)
    (σM : vM.valuationSubring ≃+* vM.valuationSubring)
    (hcompat :
      ∀ a : vL.valuationSubring,
        valuationSubringMapOfIsEquivComap vL vM ι hEquiv (σL a) =
          σM
            (valuationSubringMapOfIsEquivComap
              vL vM ι hEquiv a))
    (a : IsLocalRing.ResidueField vL.valuationSubring) :
    residueFieldMapOfIsEquivComap vL vM ι hEquiv
        (IsLocalRing.ResidueField.mapEquiv σL a) =
      IsLocalRing.ResidueField.mapEquiv σM
        (residueFieldMapOfIsEquivComap vL vM ι hEquiv a) := by
  let :
      IsLocalHom
        (valuationSubringMapOfIsEquivComap vL vM ι hEquiv) :=
    valuationSubringMapOfIsEquivComap_isLocalHom vL vM ι hEquiv
  let : IsLocalHom σL.toRingHom :=
    IsLocalHom.of_surjective σL.toRingHom σL.surjective
  let : IsLocalHom σM.toRingHom :=
    IsLocalHom.of_surjective σM.toRingHom σM.surjective
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  change
    IsLocalRing.ResidueField.map
        (valuationSubringMapOfIsEquivComap vL vM ι hEquiv)
        (IsLocalRing.ResidueField.map σL.toRingHom
          (IsLocalRing.residue vL.valuationSubring b)) =
      IsLocalRing.ResidueField.map σM.toRingHom
        (IsLocalRing.ResidueField.map
          (valuationSubringMapOfIsEquivComap vL vM ι hEquiv)
          (IsLocalRing.residue vL.valuationSubring b))
  simp only [IsLocalRing.ResidueField.map_residue]
  exact congrArg
    (IsLocalRing.residue vM.valuationSubring)
    (hcompat b)

/-- Let `L / K` be finite separable with a chosen complete discrete valuation
extending the one on `K`.  If a field embedding of `L` into another complete
DVF sends `π` to an ambient uniformizer, and the pulled-back ambient valuation
also extends the base valuation, then `π` is a uniformizer for the chosen
valuation on `L`.

The proof first uses uniqueness of valuation extension to compare the chosen
valuation with the ambient comap valuation.  It then pulls divisibility by the
ambient uniformizer back through the field embedding, proving that `π`
generates the chosen maximal ideal. -/
theorem isUniformizer_of_ambient_image_isUniformizer
    {M : Type y} [Field M]
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    (ambient : CompleteDVF.{y, z} M)
    [base.valuation.HasExtension target.valuation]
    (ι : L →+* M)
    [base.valuation.HasExtension (ambient.valuation.comap ι)]
    {π : L} (hπ : ambient.valuation.IsUniformizer (ι π)) :
    target.valuation.IsUniformizer π := by
  have hEquiv :
      target.valuation.IsEquiv (ambient.valuation.comap ι) :=
    valuation_isEquiv_of_finite_separable base target
      (ambient.valuation.comap ι)
  have hπ_target_lt : target.valuation π < 1 := by
    have hπ_comap_lt :
        (ambient.valuation.comap ι) π <
          (ambient.valuation.comap ι) 1 := by
      simpa using hπ.val_lt_one
    simpa using
      (hEquiv.lt_iff_lt (x := π) (y := (1 : L))).2 hπ_comap_lt
  let πtarget : target.valuationSubring :=
    ⟨π, hπ_target_lt.le⟩
  have hmaximal :
      target.maximalIdeal =
        Ideal.span ({πtarget} : Set target.valuationSubring) := by
    apply le_antisymm
    · intro a ha
      have ha_target_lt : target.valuation (a : L) < 1 :=
        (_root_.Valuation.mem_maximalIdeal_iff
          (v := target.valuation)).1 ha
      have ha_ambient_lt : ambient.valuation (ι (a : L)) < 1 := by
        have ha_comap_lt :
            (ambient.valuation.comap ι) (a : L) <
              (ambient.valuation.comap ι) 1 :=
          (hEquiv.lt_iff_lt (x := (a : L)) (y := (1 : L))).1
            (by simpa using ha_target_lt)
        simpa using ha_comap_lt
      let aambient : ambient.valuationSubring :=
        ⟨ι (a : L), ha_ambient_lt.le⟩
      let πambient : ambient.valuationSubring :=
        ⟨ι π, hπ.val_lt_one.le⟩
      have ha_ambient_maximal :
          aambient ∈ ambient.maximalIdeal :=
        (_root_.Valuation.mem_maximalIdeal_iff
          (v := ambient.valuation)).2 ha_ambient_lt
      have hπambient :
          ambient.valuation.IsUniformizer (πambient : M) := by
        simpa [πambient] using hπ
      rw [ambient.maximalIdeal_eq_span_uniformizer hπambient,
        Ideal.mem_span_singleton] at ha_ambient_maximal
      obtain ⟨c, hc⟩ := ha_ambient_maximal
      have hc_field :
          ι (a : L) = ι π * (c : M) := by
        simpa [aambient, πambient] using
          congrArg
            (fun t : ambient.valuationSubring => (t : M)) hc
      have hπ_ne : π ≠ 0 := by
        intro hzero
        apply hπ.ne_zero
        simp [hzero]
      have hc_eq :
          (c : M) = ι (π⁻¹ * (a : L)) := by
        apply mul_left_cancel₀ hπ.ne_zero
        calc
          ι π * (c : M) = ι (a : L) := hc_field.symm
          _ = ι (π * (π⁻¹ * (a : L))) := by
            congr 1
            rw [← mul_assoc, mul_inv_cancel₀ hπ_ne, one_mul]
          _ = ι π * ι (π⁻¹ * (a : L)) := by
            rw [map_mul]
      have hquotient_comap :
          (ambient.valuation.comap ι) (π⁻¹ * (a : L)) ≤
            (ambient.valuation.comap ι) 1 := by
        have hquotient_ambient :
            ambient.valuation (ι (π⁻¹ * (a : L))) ≤ 1 := by
          rw [← hc_eq]
          exact c.property
        simpa using hquotient_ambient
      have hquotient_target :
          target.valuation (π⁻¹ * (a : L)) ≤ 1 := by
        have hle :=
          (hEquiv.le_iff_le
            (x := π⁻¹ * (a : L)) (y := (1 : L))).2
            hquotient_comap
        simpa using hle
      let quotient : target.valuationSubring :=
        ⟨π⁻¹ * (a : L), hquotient_target⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨quotient, ?_⟩
      apply Subtype.ext
      change (a : L) = π * (π⁻¹ * (a : L))
      rw [← mul_assoc, mul_inv_cancel₀ hπ_ne, one_mul]
    · rw [Ideal.span_le]
      intro a ha
      have ha_eq : a = πtarget := by
        simpa using ha
      subst a
      exact
        (_root_.Valuation.mem_maximalIdeal_iff
          (v := target.valuation)).2
          (by simpa [πtarget] using hπ_target_lt)
  have hπtarget :
      target.valuation.IsUniformizer (πtarget : L) :=
    target.valuation.isUniformizer_of_maximalIdeal_eq_span hmaximal
  simpa [πtarget] using hπtarget

end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory

end
