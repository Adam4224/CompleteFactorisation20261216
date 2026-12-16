-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0027
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import DZ436.P0030

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.Unramified.Definitions
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite and algebraic unramified valued extensions

Finite unramified valued extensions are expressed directly by the
degree equality and residue separability condition.
-/

noncomputable section

universe u v w x

open ValuationTheory.DiscreteValuationField

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]

/-- A finite valued extension is unramified
when its residue extension is separable and its field degree equals its
residue degree. -/
def IsFiniteUnramified (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation] : Prop :=
  Algebra.IsSeparable base.residueField target.residueField ∧
    degree base target = residueDegree base target

end ValuationTheory.DiscreteValuationField.ValuedExtension

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

section AlgebraicUnramified

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (ambient : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension ambient.valuation]

/-- A finite unramified subextension of an
ambient valued extension. -/
def IsFiniteUnramifiedSubextension (E : IntermediateField K L) : Prop :=
  ∃ hfin : FiniteDimensional K E,
    ∃ hsep : Algebra.IsSeparable K E,
      ∃ target : CompleteDVF.{w, x} E,
        ∃ hBase : base.valuation.HasExtension target.valuation,
          ∃ hAmbient : target.valuation.HasExtension ambient.valuation,
            letI : FiniteDimensional K E := hfin
            letI : Algebra.IsSeparable K E := hsep
            letI : base.valuation.HasExtension target.valuation := hBase
            letI : target.valuation.HasExtension ambient.valuation := hAmbient
            IsFiniteUnramified base.toDVF target.toDVF

/-- An algebraic unramified ambient extension.

The ambient extension is unramified when every finite set of elements lies in
one finite unramified intermediate extension.  This is the finite-support form
of the phrase "a union of finite unramified subextensions" and is the
form used in finite-support reductions for algebraic unramified extensions. -/
def IsAlgebraicUnramifiedExtension : Prop :=
  ∀ S : Finset L, ∃ E : IntermediateField K L,
    (∀ x ∈ S, (x : L) ∈ E) ∧ IsFiniteUnramifiedSubextension base ambient E

/- the finite unramified-extension definition finite-support eliminator.

In an algebraic unramified ambient extension, every finitely generated
intermediate field is contained in a finite unramified subextension. -/
omit [base.valuation.HasExtension ambient.valuation] in
theorem exists_isFiniteUnramifiedSubextension_of_fg
    (h : IsAlgebraicUnramifiedExtension base ambient)
    {E : IntermediateField K L} (hE : E.FG) :
    ∃ U : IntermediateField K L,
      E ≤ U ∧ IsFiniteUnramifiedSubextension base ambient U := by
  obtain ⟨S, hS⟩ := hE
  obtain ⟨U, hUS, hU⟩ := h S
  refine ⟨U, ?_, hU⟩
  rw [← hS]
  exact IntermediateField.adjoin_le_iff.2 fun x hx =>
    hUS x (by simpa using hx)

end AlgebraicUnramified

end ValuationTheory.DiscreteValuationField.ValuedExtension

namespace AlgebraicNumberTheory
namespace Valuations

section UnramifiedExtensions

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

/-- Restriction of an exponential valuation to an intermediate field.
This is the valuation carried by each finite subextension in the union clause
of the finite unramified-extension definition. -/
def exponentialValuationRestrict
    (w : LubinTate.Valuations.ExponentialValuation L) (E : IntermediateField K L) :
    LubinTate.Valuations.ExponentialValuation E where
  toFun x := w (x : L)
  eq_top_iff x := by
    rw [w.eq_top_iff]
    simp
  map_mul x y := by
    exact w.map_mul (x : L) (y : L)
  add_le_min x y := by
    exact w.add_le_min (x : L) (y : L)

@[simp]
theorem exponentialValuationRestrict_apply
    (w : LubinTate.Valuations.ExponentialValuation L) (E : IntermediateField K L) (x : E) :
    exponentialValuationRestrict w E x = w (x : L) :=
  rfl

/-- Exact extension is preserved when the target valuation is restricted to
an intermediate field. -/
theorem exponentialValuationRestrict_extends
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (E : IntermediateField K L) (a : K) :
    exponentialValuationRestrict w E (algebraMap K E a) = v a := by
  change w (algebraMap K L a) = v a
  exact hExt a

/-- The valuation-ring map associated with an exact extension of exponential
exponential valuations.  the fundamental inequality uses the same map internally; it is
exposed here because the finite unramified-extension definition also asks for separability of the actual
residue-field extension. -/
def unramifiedValuationRingValuationRingMap
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    LubinTate.Valuations.exponentialValuationSubring v →+*
      LubinTate.Valuations.exponentialValuationSubring w :=
  (algebraMap K L).restrict _ _ fun a ha ↦ by
    change (0 : WithTop ℝ) ≤ w (algebraMap K L a)
    rw [hExt]
    exact ha

@[simp]
theorem unramifiedValuationRingValuationRingMap_apply
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (a : LubinTate.Valuations.exponentialValuationSubring v) :
    ((unramifiedValuationRingValuationRingMap v w hExt a :
      LubinTate.Valuations.exponentialValuationSubring w) : L) =
        algebraMap K L (a : K) :=
  rfl

/-- Exact extension makes the finite unramified-extension valuation-ring map local, hence
it induces the actual map of residue fields used below. -/
theorem unramifiedValuationRingValuationRingMap_isLocalHom
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    IsLocalHom (unramifiedValuationRingValuationRingMap v w hExt) := by
  constructor
  intro a ha
  have hwzero :
      w (((unramifiedValuationRingValuationRingMap v w hExt) a :
        LubinTate.Valuations.exponentialValuationSubring w) : L) = 0 :=
    LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit w ha
  have hvzero : v (a : K) = 0 := by
    rw [unramifiedValuationRingValuationRingMap_apply, hExt] at hwzero
    exact hwzero
  exact LubinTate.Valuations.isUnit_of_exponentialValuation_eq_zero v hvzero

/-- Separability of the actual residue-field extension induced by an exact
extension of exponential valuations. -/
def ResidueExtensionIsSeparable
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  letI : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  letI : Algebra V W := i.toAlgebra
  letI : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  Algebra.IsSeparable (IsLocalRing.ResidueField V)
    (IsLocalRing.ResidueField W)

/-- Literal finite-extension form for the
general exponential valuations.

The first conjunct is separability of the *actual residue-field extension*.
The second is exactly `[L : K] = [lambda : kappa]`, with the right-hand side
given by the actual residue finrank from the fundamental inequality.  In particular no
separability assumption on the field extension `L/K` is inserted. -/
def FiniteUnramifiedExtension
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  ResidueExtensionIsSeparable v w hExt ∧
    Module.finrank K L = exponentialResidueDegree v w hExt

/-- Projection of residue separability in the literal finite the finite unramified-extension definition
predicate. -/
theorem finiteUnramifiedExtension_residue_isSeparable
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (h : FiniteUnramifiedExtension v w hExt) :
    ResidueExtensionIsSeparable v w hExt :=
  h.1

/-- Projection of the degree equality in the literal finite the finite unramified-extension definition
predicate. -/
theorem finiteUnramifiedExtension_degree_eq_residueDegree
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (h : FiniteUnramifiedExtension v w hExt) :
    Module.finrank K L = exponentialResidueDegree v w hExt := by
  exact h.2

/-- A finite intermediate extension is unramified when its restricted
valuation satisfies the literal finite condition of the finite unramified-extension definition. -/
def FiniteUnramifiedSubextension
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (E : IntermediateField K L) : Prop :=
  ∃ hfin : FiniteDimensional K E,
    letI : FiniteDimensional K E := hfin
    FiniteUnramifiedExtension v
      (exponentialValuationRestrict w E)
      (exponentialValuationRestrict_extends v w hExt E)

/-- A finite unramified intermediate extension is finite-dimensional over the
base field; this extracts the genuine finiteness datum from the finite unramified-extension definition. -/
theorem finiteDimensional_of_finiteUnramifiedSubextension
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {E : IntermediateField K L}
    (h : FiniteUnramifiedSubextension v w hExt E) :
    FiniteDimensional K E := by
  rcases h with ⟨hfin, _⟩
  exact hfin

/-- The literal set-theoretic union of all finite unramified intermediate
extensions. -/
def finiteUnramifiedSubextensionUnion
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Set L :=
  {x | ∃ E : IntermediateField K L,
    x ∈ E ∧ FiniteUnramifiedSubextension v w hExt E}

/-- Arbitrary algebraic-extension form:
the ambient field is the union of its finite unramified subextensions. -/
def AlgebraicUnramifiedExtension
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  finiteUnramifiedSubextensionUnion v w hExt = Set.univ

/-- Elementwise form of the finite-subextension union clause. -/
theorem algebraicUnramifiedExtension_iff
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    AlgebraicUnramifiedExtension v w hExt ↔
      ∀ x : L, ∃ E : IntermediateField K L,
        x ∈ E ∧ FiniteUnramifiedSubextension v w hExt E := by
  rw [AlgebraicUnramifiedExtension, Set.eq_univ_iff_forall]
  rfl

/-- Finite-support form used by the later base-change proof.  It is kept
separate from the literal union definition, so the finite unramified-extension definition itself does not
silently assume closure of finite unramified extensions under compositum. -/
def AlgebraicUnramifiedExtensionFiniteSupport
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  ∀ S : Finset L, ∃ E : IntermediateField K L,
    (∀ x ∈ S, x ∈ E) ∧ FiniteUnramifiedSubextension v w hExt E

/-- A finite-support presentation is, in particular, the literal union from
the finite unramified-extension definition.  The converse belongs after the compositum theorem rather than
being built into the definition. -/
theorem algebraicUnramifiedExtension_of_finiteSupport
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (h : AlgebraicUnramifiedExtensionFiniteSupport v w hExt) :
    AlgebraicUnramifiedExtension v w hExt := by
  rw [algebraicUnramifiedExtension_iff]
  intro x
  obtain ⟨E, hmem, hE⟩ := h {x}
  exact ⟨E, hmem x (by simp), hE⟩

end UnramifiedExtensions

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.HenselianAlgebraicExtension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Henselianity along algebraic valued extensions

The proof of the unramified base-change theorem applies Hensel's lemma after
base change from `K` to an algebraic extension `K'`.  This file supplies the
source used there: the unique extension of a Henselian valuation to an
algebraic field is again Henselian.  The result is derived from the unique
extension criterion of the unique-extension criterion, rather than added as an assumption to
the unramified base-change theorem.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

universe u


/-- The exponential presentation of a Henselian valuation has a unique
valuation-subring extension to every algebraic field in the same universe.
This is the unique-extension criterion transported through the associated nonarchimedean
absolute value. -/
theorem exponentialValuation_hasUniqueAlgebraicValuationSubringExtensions
    {K : Type u} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    HasUniqueAlgebraicValuationSubringExtensions
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v) := by
  let av := exponentialAssociatedAbsoluteValue v
  have hav : LubinTate.Valuations.AssociatedAbsoluteValue v (Real.exp 1) av :=
    exponentialAssociatedAbsoluteValue_associated v
  have havNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue av :=
    associatedAbsoluteValue_nonarchimedean v (Real.exp 1) av hav
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Va := absoluteValueValuationSubring av havNonarch
  have hV : Vv = Va :=
    associatedAbsoluteValue_valuationSubring_eq
      v (Real.exp 1) av havNonarch hav
  have hhensA : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization Va.valuation := by
    rw [← hV]
    exact hhens
  change HasUniqueAlgebraicValuationSubringExtensions Vv
  rw [hV]
  exact henselianUniqueExtension_unique_algebraic_valuationSubring_extensions_of_henselian
    av havNonarch hhensA


/-- An algebraic extension of a Henselian valued field is Henselian for its
unique extended valuation.

Only the actual exact extension of the two exponential valuations is an
input.  For a further algebraic extension `M/L`, uniqueness over `K` first
forces the restriction of its unique valuation ring to be the chosen ring on
`L`; transitivity then gives uniqueness over `L`, and the unique-extension criterion supplies
Hensel factorization on the target valuation ring. -/
theorem henselianValuation_of_algebraic_extension
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w).valuation := by
  let av := exponentialAssociatedAbsoluteValue v
  let aw := exponentialAssociatedAbsoluteValue w
  have hav : LubinTate.Valuations.AssociatedAbsoluteValue v (Real.exp 1) av :=
    exponentialAssociatedAbsoluteValue_associated v
  have haw : LubinTate.Valuations.AssociatedAbsoluteValue w (Real.exp 1) aw :=
    exponentialAssociatedAbsoluteValue_associated w
  have havNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue av :=
    associatedAbsoluteValue_nonarchimedean v (Real.exp 1) av hav
  have hawNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue aw :=
    associatedAbsoluteValue_nonarchimedean w (Real.exp 1) aw haw
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Wv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w
  let Va := absoluteValueValuationSubring av havNonarch
  let Wa := absoluteValueValuationSubring aw hawNonarch
  have hV : Vv = Va :=
    associatedAbsoluteValue_valuationSubring_eq
      v (Real.exp 1) av havNonarch hav
  have hW : Wv = Wa :=
    associatedAbsoluteValue_valuationSubring_eq
      w (Real.exp 1) aw hawNonarch haw
  have habsExt : ∀ a : K, aw (algebraMap K L a) = av a :=
    associatedAbsoluteValue_extends
      v w hExt (Real.exp 1) av aw hav haw
  have hVaWa : Va.valuation.HasExtension Wa.valuation :=
    absoluteValueValuation_hasExtension_of_extends
      av aw havNonarch hawNonarch habsExt
  have hVvWv : Vv.valuation.HasExtension Wv.valuation := by
    rw [hV, hW]
    exact hVaWa
  let : Vv.valuation.HasExtension Wv.valuation := hVvWv
  have hUniqueV : HasUniqueAlgebraicValuationSubringExtensions Vv :=
    exponentialValuation_hasUniqueAlgebraicValuationSubringExtensions
      v hhens
  have hUniqueVW : HasUniqueValuationSubringExtension (L := L) Vv :=
    hUniqueV L
  have hUniqueW : HasUniqueAlgebraicValuationSubringExtensions Wv := by
    intro M _fieldM _algLM _algM
    let : Algebra K M :=
      ((algebraMap L M).comp (algebraMap K L)).toAlgebra
    let : IsScalarTower K L M :=
      IsScalarTower.of_algebraMap_eq (by intro; rfl)
    let : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K L M
    obtain ⟨B, hVB, hBunique⟩ := hUniqueV M
    let : Vv.valuation.HasExtension B.valuation := hVB
    let vBL := B.valuation.comap (algebraMap L M)
    have hVvBL : Vv.valuation.HasExtension vBL :=
      DiscreteValuationField.Valuation.comap_to_middle_hasExtension_of_top_hasExtension
        Vv.valuation B.valuation
    let : Vv.valuation.HasExtension vBL := hVvBL
    have hVvRestrict :
        Vv.valuation.HasExtension vBL.valuationSubring.valuation := by
      apply _root_.Valuation.HasExtension.ofComapInteger
      ext a
      simp only [Subring.mem_comap, Valuation.mem_integer_iff,
        ValuationSubring.valuation_le_one_iff]
      rw [vBL.mem_valuationSubring_iff]
      rw [← Vv.valuationSubring_valuation]
      rw [Vv.valuation.mem_valuationSubring_iff]
      exact _root_.Valuation.HasExtension.val_map_le_one_iff
        (vR := Vv.valuation) (vA := vBL) a
    let : Vv.valuation.HasExtension vBL.valuationSubring.valuation :=
      hVvRestrict
    have hrestrict : vBL.valuationSubring = Wv := by
      obtain ⟨W0, hVW0, hW0unique⟩ := hUniqueVW
      exact (hW0unique vBL.valuationSubring inferInstance).trans
        (hW0unique Wv inferInstance).symm
    have hWB : Wv.valuation.HasExtension B.valuation := by
      apply _root_.Valuation.HasExtension.ofComapInteger
      change vBL.valuationSubring.toSubring =
        Wv.valuation.valuationSubring.toSubring
      rw [ValuationSubring.valuationSubring_valuation]
      exact congrArg ValuationSubring.toSubring hrestrict
    refine ⟨B, hWB, ?_⟩
    intro C hWC
    let : Wv.valuation.HasExtension C.valuation := hWC
    let : Vv.valuation.HasExtension C.valuation :=
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
        Vv.valuation Wv.valuation C.valuation
    exact hBunique C inferInstance
  change ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
    Wv.valuation.valuationSubring
  rw [ValuationSubring.valuationSubring_valuation]
  exact henselFactorization_of_unique_algebraic_valuationSubring_extensions
    Wv hUniqueW

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.BasicInvariants
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Value-group invariants of finite unramified extensions

The first finite step in the unramified base-change theorem is forced already by the finite unramified-extension definition
and the fundamental inequality of the fundamental inequality.  The actual quotient of
value groups is finite; degree equality then forces its cardinality to be one,
and hence the source and target value subgroups coincide.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Module

section FiniteValuedExtensionInvariants

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]

omit [Algebra K L] in
/-- Every class of the actual value-group quotient has a representative in
`Lˣ`.  This is the public representative source needed to apply the arbitrary
linear-independence theorem from the fundamental inequality. -/
theorem exponentialValueCoset_units_surjective
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L) :
    Function.Surjective
      (fun x : Lˣ ↦ exponentialValueCoset v w (x : L) x.ne_zero) := by
  intro q
  obtain ⟨gamma, hgamma⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨x, hx, hvalue⟩ := gamma.property
  refine ⟨Units.mk0 x hx, ?_⟩
  rw [← hgamma]
  unfold exponentialValueCoset
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  simp [hvalue]

/-- For a finite-dimensional valued extension, the actual quotient
`w(Lˣ) / v(Kˣ)` is finite.

The proof is the one-element residue-lift specialization of the fundamental inequality:
representatives of distinct value cosets form a linearly independent family
over `K`, so their indexing type is finite in the finite-dimensional space
`L`. -/
theorem exponentialValueGroupQuotient_finite_of_finiteDimensional
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    Finite (ExponentialValueGroupQuotient v w) := by
  classical
  let Q := ExponentialValueGroupQuotient v w
  have hsur : Function.Surjective
      (fun x : Lˣ ↦ exponentialValueCoset v w (x : L) x.ne_zero) :=
    exponentialValueCoset_units_surjective v w
  let sigma : Q → Lˣ := fun q ↦ Classical.choose (hsur q)
  let pi : Q → L := fun q ↦ (sigma q : L)
  have hpi0 : ∀ q, pi q ≠ 0 := fun q ↦ (sigma q).ne_zero
  have hpiClass : ∀ q,
      exponentialValueCoset v w (pi q) (hpi0 q) = q := by
    intro q
    exact Classical.choose_spec (hsur q)
  have hpiInjective : Function.Injective
      (fun q ↦ exponentialValueCoset v w (pi q) (hpi0 q)) := by
    intro q r hqr
    simpa only [hpiClass] using hqr
  have hpiDistinct : DistinctExponentialValueCosetRepresentatives v w pi :=
    distinctExponentialValueCosetRepresentatives_of_injective
      v w hExt pi hpi0 hpiInjective
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  have honeLI : LinearIndependent (IsLocalRing.ResidueField V)
      (fun _ : Unit ↦ IsLocalRing.residue W (1 : W)) := by
    rw [linearIndependent_unique_iff]
    simp
  have hprodQ : LinearIndependent K
      (fun p : Q × Unit ↦
        (((1 : LubinTate.Valuations.exponentialValuationSubring w) : L) * pi p.1)) :=
    ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent_arbitrary
      v w hExt pi hpiDistinct
        (fun _ : Unit ↦ (1 : LubinTate.Valuations.exponentialValuationSubring w)) honeLI
  exact
    (hprodQ.comp (fun q ↦ (q, ())) (by
      intro q r hqr
      exact congrArg Prod.fst hqr)).finite

/-- The value-group ramification index of a finite-dimensional exact valued
extension is positive. -/
theorem exponentialRamificationIndex_pos_of_finiteDimensional
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    0 < exponentialRamificationIndex v w := by
  let : Finite (ExponentialValueGroupQuotient v w) :=
    exponentialValueGroupQuotient_finite_of_finiteDimensional v w hExt
  let : Nonempty (ExponentialValueGroupQuotient v w) :=
    ⟨QuotientAddGroup.mk (0 : exponentialValueSubgroup w)⟩
  unfold exponentialRamificationIndex
  exact Nat.card_pos

/-- Lifts to the target valuation ring of an arbitrary residue-field basis
are linearly independent over the base field.

This is the one-value-coset specialization of the public arbitrary-index
linear-independence theorem in the fundamental inequality.  No finiteness or
separability hypothesis on `L/K` is used. -/
theorem residueBasisLifts_linearIndependent
    {J : Type*}
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (beta :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := unramifiedValuationRingValuationRingMap v w hExt
      letI : IsLocalHom i :=
        unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      Basis J (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W))
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let W := LubinTate.Valuations.exponentialValuationSubring w
      ∀ j, IsLocalRing.residue W (omega j) = beta j) :
    LinearIndependent K (fun j ↦ (omega j : L)) := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  have homegaLI : LinearIndependent (IsLocalRing.ResidueField V)
      (fun j ↦ IsLocalRing.residue W (omega j)) := by
    rw [show (fun j ↦ IsLocalRing.residue W (omega j)) = beta from
      funext homega]
    exact beta.linearIndependent
  let piOne : Unit → L := fun _ ↦ 1
  have hpiOne : DistinctExponentialValueCosetRepresentatives v w piOne := by
    refine ⟨by intro; simp [piOne], ?_⟩
    intro a b hab
    exact (hab (Subsingleton.elim a b)).elim
  have hprod : LinearIndependent K
      (fun p : Unit × J ↦ (omega p.2 : L) * piOne p.1) :=
    ramificationInvariants_valueCosets_mul_residueLifts_linearIndependent_arbitrary
      v w hExt piOne hpiOne omega homegaLI
  have hcomp := hprod.comp (fun j ↦ ((), j)) (by
    intro a b hab
    exact congrArg Prod.snd hab)
  simpa only [Function.comp_def, piOne, mul_one] using hcomp

/-- In every finite-dimensional valued field extension, the actual residue
extension is finite-dimensional.  Its finiteness is produced by lifting a
chosen residue basis and applying the preceding linear-independence theorem. -/
theorem residueExtension_finiteDimensional_of_finiteDimensional
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    letI : Algebra V W := i.toAlgebra
    letI : Algebra (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W) :=
      (IsLocalRing.ResidueField.map i).toAlgebra
    FiniteDimensional (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) := by
  classical
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  let J := Module.Free.ChooseBasisIndex k ell
  let beta : Basis J k ell := Module.Free.chooseBasis k ell
  let omega : J → W := fun j ↦
    Classical.choose (IsLocalRing.residue_surjective (beta j))
  have homega : ∀ j, IsLocalRing.residue W (omega j) = beta j := by
    intro j
    exact Classical.choose_spec (IsLocalRing.residue_surjective (beta j))
  have hli : LinearIndependent K (fun j ↦ (omega j : L)) :=
    residueBasisLifts_linearIndependent v w hExt beta omega homega
  have hfiniteJ : Finite J := hli.finite
  let : Finite J := hfiniteJ
  exact beta.finiteDimensional_of_finite

/-- The residue degree of a finite-dimensional exact valued extension is
positive. -/
theorem exponentialResidueDegree_pos_of_finiteDimensional
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    0 < exponentialResidueDegree v w hExt := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  let : FiniteDimensional (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    residueExtension_finiteDimensional_of_finiteDimensional v w hExt
  change 0 < Module.finrank (IsLocalRing.ResidueField V)
    (IsLocalRing.ResidueField W)
  exact Module.finrank_pos

/-- The value-group ramification index of a finite-dimensional exact valued
extension is at most its field degree. -/
theorem exponentialRamificationIndex_le_finrank
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    exponentialRamificationIndex v w ≤ Module.finrank K L := by
  exact (Nat.le_mul_of_pos_right _
    (exponentialResidueDegree_pos_of_finiteDimensional v w hExt)).trans
      (ramificationInvariants_fundamental_inequality v w hExt)

/-- Under the finite unramified-extension definition, every residue basis has the same cardinality as the
field degree.  The statement uses `Nat.card`, so no finiteness assumption on
the chosen index type is added to the theorem boundary. -/
theorem finiteUnramifiedExtension_residueBasis_card_eq_finrank
    [FiniteDimensional K L] {J : Type*}
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hUnramified : FiniteUnramifiedExtension v w hExt)
    (beta :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := unramifiedValuationRingValuationRingMap v w hExt
      letI : IsLocalHom i :=
        unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      Basis J (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W))
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let W := LubinTate.Valuations.exponentialValuationSubring w
      ∀ j, IsLocalRing.residue W (omega j) = beta j) :
    Nat.card J = Module.finrank K L := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  have hli : LinearIndependent K (fun j ↦ (omega j : L)) :=
    residueBasisLifts_linearIndependent v w hExt beta omega homega
  have hfiniteJ : Finite J := hli.finite
  let : Finite J := hfiniteJ
  let : Fintype J := Fintype.ofFinite J
  have hresfinite : FiniteDimensional k ell :=
    beta.finiteDimensional_of_finite
  let : FiniteDimensional k ell := hresfinite
  have hdegree :=
    finiteUnramifiedExtension_degree_eq_residueDegree
      v w hExt hUnramified
  change Module.finrank K L = Module.finrank k ell at hdegree
  calc
    Nat.card J = Fintype.card J := Nat.card_eq_fintype_card
    _ = Module.finrank k ell := (Module.finrank_eq_card_basis beta).symm
    _ = Module.finrank K L := hdegree.symm

/-- Valuation-ring lifts of any chosen residue basis form a basis of `L/K`
for a finite unramified extension.  Finiteness and nonemptiness of the index
type are derived internally rather than assumed. -/
theorem exists_basis_eq_residueBasisLifts_of_finiteUnramifiedExtension
    [FiniteDimensional K L] {J : Type*}
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hUnramified : FiniteUnramifiedExtension v w hExt)
    (beta :
      let V := LubinTate.Valuations.exponentialValuationSubring v
      let W := LubinTate.Valuations.exponentialValuationSubring w
      let i := unramifiedValuationRingValuationRingMap v w hExt
      letI : IsLocalHom i :=
        unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
      letI : Algebra V W := i.toAlgebra
      letI : Algebra (IsLocalRing.ResidueField V)
          (IsLocalRing.ResidueField W) :=
        (IsLocalRing.ResidueField.map i).toAlgebra
      Basis J (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W))
    (omega : J → LubinTate.Valuations.exponentialValuationSubring w)
    (homega :
      let W := LubinTate.Valuations.exponentialValuationSubring w
      ∀ j, IsLocalRing.residue W (omega j) = beta j) :
    ∃ b : Basis J K L, ∀ j, b j = (omega j : L) := by
  have hli : LinearIndependent K (fun j ↦ (omega j : L)) :=
    residueBasisLifts_linearIndependent v w hExt beta omega homega
  have hfiniteJ : Finite J := hli.finite
  let : Finite J := hfiniteJ
  let : Fintype J := Fintype.ofFinite J
  have hcardNat : Nat.card J = Module.finrank K L :=
    finiteUnramifiedExtension_residueBasis_card_eq_finrank
      v w hExt hUnramified beta omega homega
  have hcard : Fintype.card J = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardNat
  have hcardpos : 0 < Fintype.card J := by
    rw [hcard]
    exact Module.finrank_pos
  let : Nonempty J := Fintype.card_pos_iff.mp hcardpos
  let b : Basis J K L :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨b, ?_⟩
  intro j
  exact congrFun
    (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) j

/-- the finite unramified-extension definition and the fundamental inequality force the actual ramification index of
a finite unramified extension to be one. -/
theorem exponentialRamificationIndex_eq_one_of_finiteUnramifiedExtension
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hUnramified : FiniteUnramifiedExtension v w hExt) :
    exponentialRamificationIndex v w = 1 := by
  let : Finite (ExponentialValueGroupQuotient v w) :=
    exponentialValueGroupQuotient_finite_of_finiteDimensional v w hExt
  have hfpos : 0 < exponentialResidueDegree v w hExt := by
    rw [← finiteUnramifiedExtension_degree_eq_residueDegree
      v w hExt hUnramified]
    exact Module.finrank_pos
  have hfundamental :
      exponentialRamificationIndex v w * exponentialResidueDegree v w hExt ≤
        Module.finrank K L :=
    ramificationInvariants_fundamental_inequality v w hExt
  have hmul :
      exponentialRamificationIndex v w * exponentialResidueDegree v w hExt ≤
        1 * exponentialResidueDegree v w hExt := by
    simpa [finiteUnramifiedExtension_degree_eq_residueDegree
      v w hExt hUnramified] using hfundamental
  have he_le_one : exponentialRamificationIndex v w ≤ 1 := by
    exact Nat.le_of_mul_le_mul_right hmul hfpos
  have hepos : 0 < exponentialRamificationIndex v w := by
    let : Nonempty (ExponentialValueGroupQuotient v w) :=
      ⟨QuotientAddGroup.mk (0 : exponentialValueSubgroup w)⟩
    rw [exponentialRamificationIndex]
    exact Nat.card_pos
  exact Nat.le_antisymm he_le_one (Nat.succ_le_of_lt hepos)

/-- The value subgroup does not change in a finite unramified extension. -/
theorem exponentialValueSubgroup_eq_of_finiteUnramifiedExtension
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hUnramified : FiniteUnramifiedExtension v w hExt) :
    exponentialValueSubgroup w = exponentialValueSubgroup v := by
  let Gamma := exponentialValueSubgroup w
  let H : AddSubgroup Gamma :=
    (exponentialValueSubgroup v).comap Gamma.subtype
  have hindex : H.index = 1 := by
    have he :=
      exponentialRamificationIndex_eq_one_of_finiteUnramifiedExtension
        v w hExt hUnramified
    rw [AddSubgroup.index_eq_card]
    simpa only [exponentialRamificationIndex, ExponentialValueGroupQuotient, Gamma, H]
      using he
  have hH : H = ⊤ := AddSubgroup.index_eq_one.mp hindex
  apply le_antisymm
  · intro r hr
    let gamma : Gamma := ⟨r, hr⟩
    have hgamma : gamma ∈ H := by
      rw [hH]
      exact Set.mem_univ gamma
    change r ∈ exponentialValueSubgroup v at hgamma
    exact hgamma
  · exact exponentialValueSubgroup_le_of_extends v w hExt

end FiniteValuedExtensionInvariants

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.Separable
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Separability sources for finite unramified extensions

A finite unramified extension of a Henselian valued field is separable.  The
proof follows the primitive-residue-element argument on p. 153: lift a
primitive generator of the separable residue extension, use the fundamental inequality
to show that its powers are a basis of the field extension, and compare its
minimal polynomial with its separable reduction.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

section ResiduePolynomial

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]

/-- Reducing a base valuation-ring polynomial after mapping it to the target
valuation ring agrees with first reducing it over the base residue field. -/
theorem unramifiedValuationRing_polynomial_target_reduction_eq
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (P : Polynomial (LubinTate.Valuations.exponentialValuationSubring v)) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
    (P.map i).map (IsLocalRing.residue W) =
      (P.map (IsLocalRing.residue V)).map (algebraMap k ell) := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  ext n
  simp only [Polynomial.coeff_map]
  change IsLocalRing.residue W (i (P.coeff n)) =
    IsLocalRing.ResidueField.map i
      (IsLocalRing.residue V (P.coeff n))
  rfl

/-- Evaluation of a valuation-ring polynomial commutes with passage to the
actual residue fields. -/
theorem unramifiedValuationRing_polynomial_aeval_residue_eq
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (P : Polynomial (LubinTate.Valuations.exponentialValuationSubring v))
    (x : LubinTate.Valuations.exponentialValuationSubring w) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    letI : Algebra V W := i.toAlgebra
    let k := IsLocalRing.ResidueField V
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
    IsLocalRing.residue W (Polynomial.aeval x P) =
      ((P.map (IsLocalRing.residue V)).map (algebraMap k ell)).eval
        (IsLocalRing.residue W x) := by
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  calc
    IsLocalRing.residue W (Polynomial.aeval x P) =
        ((P.map i).map (IsLocalRing.residue W)).eval
          (IsLocalRing.residue W x) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact
        (Polynomial.eval_map_apply
          (f := IsLocalRing.residue W) (p := P.map i) x).symm
    _ = ((P.map (IsLocalRing.residue V)).map
          (algebraMap k ell)).eval (IsLocalRing.residue W x) := by
      rw [unramifiedValuationRing_polynomial_target_reduction_eq v w hExt P]

end ResiduePolynomial

section FiniteUnramifiedExtensionSeparability

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]
variable [FiniteDimensional K L]

/-- Primitive-lift source for a finite unramified extension.

For a finite unramified extension, this constructs the lifted primitive
residue element used on p. 153 and its integral minimal polynomial.  The
element generates `L/K`; the polynomial becomes its field minimal polynomial
over `K`, and its residue is the separable minimal polynomial of the residue
class. -/
theorem exists_primitive_lift_minpoly_of_finiteUnramifiedExtension
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (hUnramified : FiniteUnramifiedExtension v w hExt) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
    ∃ a : W, ∃ F : Polynomial V,
      IntermediateField.adjoin K ({(a : L)} : Set L) = ⊤ ∧
        F.map V.subtype = minpoly K (a : L) ∧
          F.map (IsLocalRing.residue V) =
            minpoly k (IsLocalRing.residue W a) ∧
          (F.map (IsLocalRing.residue V)).Separable ∧
            IsSeparable K (a : L) := by
  classical
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Wv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let : Algebra V W := i.toAlgebra
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  have hresfin : FiniteDimensional k ell :=
    residueExtension_finiteDimensional_of_finiteDimensional v w hExt
  let : FiniteDimensional k ell := hresfin
  let residueModule : Module k ell := inferInstance
  let algebraModule : Module k ell :=
    (inferInstance : Algebra k ell).toModule
  have hresidueModule : residueModule = algebraModule := by
    apply Module.ext
    funext r x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  have hresfinAlgebra :
      @FiniteDimensional k ell _ _
        algebraModule := by
    rw [← hresidueModule]
    exact hresfin
  have hressep : Algebra.IsSeparable k ell :=
    finiteUnramifiedExtension_residue_isSeparable
      v w hExt hUnramified
  let : Algebra.IsSeparable k ell := hressep

  obtain ⟨abar, habarPrimitive⟩ :=
    @Field.exists_primitive_element k ell _ _ _ hresfinAlgebra hressep
  have habarIntegral : IsIntegral k abar :=
    Algebra.IsIntegral.isIntegral abar
  have habarAlgebraAdjoin :
      Algebra.adjoin k ({abar} : Set ell) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element
      habarIntegral.isAlgebraic habarPrimitive
  let pb : PowerBasis k ell :=
    PowerBasis.ofAdjoinEqTop habarIntegral habarAlgebraAdjoin
  let betaFamily : Fin pb.dim → ell := fun j => pb.basis j
  have hbetaLinearIndependent :
      @LinearIndependent (Fin pb.dim) k ell betaFamily _ _
        residueModule := by
    rw [hresidueModule]
    exact pb.basis.linearIndependent
  have hbetaSpan :
      (⊤ : @Submodule k ell _ _ residueModule) ≤
        @Submodule.span k ell _ _ residueModule
          (Set.range betaFamily) := by
    rw [hresidueModule]
    exact le_of_eq pb.basis.span_eq.symm
  let beta :
      @Module.Basis (Fin pb.dim) k ell _ _ residueModule :=
    @Module.Basis.mk (Fin pb.dim) k ell _ _ residueModule
      betaFamily hbetaLinearIndependent hbetaSpan
  have hbeta_apply (j : Fin pb.dim) : beta j = pb.basis j := by
    calc
      beta j = betaFamily j :=
        @Module.Basis.mk_apply (Fin pb.dim) k ell _ _ residueModule
          betaFamily hbetaLinearIndependent hbetaSpan j
      _ = pb.basis j := rfl
  obtain ⟨a, hares⟩ := IsLocalRing.residue_surjective abar
  have homega : ∀ j : Fin pb.dim,
      IsLocalRing.residue W (a ^ (j : ℕ)) = beta j := by
    intro j
    calc
      IsLocalRing.residue W (a ^ (j : ℕ)) =
          abar ^ (j : ℕ) := by rw [map_pow, hares]
      _ = pb.gen ^ (j : ℕ) := by
        rw [PowerBasis.ofAdjoinEqTop_gen]
      _ = pb.basis j := (pb.basis_eq_pow j).symm
      _ = beta j := (hbeta_apply j).symm
  obtain ⟨bL, hbL⟩ :=
    exists_basis_eq_residueBasisLifts_of_finiteUnramifiedExtension
      v w hExt hUnramified beta
        (fun j : Fin pb.dim ↦ a ^ (j : ℕ)) homega
  let pbL : PowerBasis K L :=
    { gen := (a : L)
      dim := pb.dim
      basis := bL
      basis_eq_pow := by
        intro j
        rw [hbL j]
        rfl }

  let algVL : Algebra V L :=
    ((algebraMap K L).comp V.subtype).toAlgebra
  let : Algebra V L := algVL
  let : SMul V L := algVL.toSMul
  let : SMul V K := (inferInstance : Algebra V K).toSMul
  let : IsScalarTower V K L :=
    IsScalarTower.of_algebraMap_eq
      (R := V) (S := K) (A := L) (by intro x; rfl)
  let : IsFractionRing V K := by
    change IsFractionRing Vv K
    have hfr : IsFractionRing Vv.valuation.valuationSubring K :=
      (Valuation.valuationSubring.integers
        (v := Vv.valuation)).isFractionRing
    rw [Vv.valuationSubring_valuation] at hfr
    exact hfr
  let : IsIntegrallyClosed V := by
    change IsIntegrallyClosed Vv
    infer_instance
  have hclosureVv :
      Wv.toSubring = (integralClosure Vv L).toSubring :=
    exponentialValuationSubring_eq_integralClosure_of_henselian
      v w hExt hhens
  let eV : V ≃+* Vv :=
    { toFun := fun x => ⟨x, x.property⟩
      invFun := fun x => ⟨x, x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have heV :
      (algebraMap Vv L).comp eV.toRingHom = algebraMap V L := by
    ext x
    rfl
  have haIntegralVv : IsIntegral Vv (a : L) := by
    change (a : L) ∈ (integralClosure Vv L).toSubring
    rw [← hclosureVv]
    exact a.property
  have haIntegralV : IsIntegral V (a : L) :=
    (eV.isIntegral_iff heV (a : L)).mpr haIntegralVv

  let pV : Polynomial V := minpoly V (a : L)
  let pK : Polynomial K := minpoly K (a : L)
  let pbar : Polynomial k := pV.map (IsLocalRing.residue V)
  let q : Polynomial k := minpoly k abar
  have hpW : Polynomial.aeval a pV = 0 := by
    change pV.eval₂ i a = 0
    apply W.subtype_injective
    rw [map_zero, Polynomial.hom_eval₂]
    change pV.eval₂ (algebraMap V L) (a : L) = 0
    exact minpoly.aeval V (a : L)
  have hpbarRoot : Polynomial.aeval abar pbar = 0 := by
    have hred :=
      unramifiedValuationRing_polynomial_aeval_residue_eq v w hExt pV a
    simp only at hred
    rw [hpW, map_zero] at hred
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [← hares]
    exact hred.symm
  have hqdvd : q ∣ pbar := by
    exact minpoly.dvd k abar hpbarRoot
  have hpVmonic : pV.Monic := minpoly.monic haIntegralV
  have hpbarMonic : pbar.Monic := hpVmonic.map _
  have hqMonic : q.Monic := minpoly.monic habarIntegral
  have hpKmap : pK = pV.map (algebraMap V K) := by
    exact minpoly.isIntegrallyClosed_eq_field_fractions' K haIntegralV
  have hdegree : pbar.natDegree ≤ q.natDegree := by
    apply le_of_eq
    calc
      pbar.natDegree = pV.natDegree := hpVmonic.natDegree_map _
      _ = pK.natDegree := by
        rw [hpKmap, hpVmonic.natDegree_map]
      _ = pbL.dim := pbL.natDegree_minpoly
      _ = pb.dim := rfl
      _ = q.natDegree := pb.natDegree_minpoly.symm
  have hpbarEq : pbar = q := by
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hqMonic hpbarMonic hqdvd hdegree
  have hqSeparable : q.Separable :=
    Algebra.IsSeparable.isSeparable k abar
  have hqDerivative : q.derivative ≠ 0 :=
    (Polynomial.separable_iff_derivative_ne_zero
      (minpoly.irreducible habarIntegral)).1 hqSeparable
  have hpKDerivative : pK.derivative ≠ 0 := by
    intro hpKzero
    have hpVmapDerivative :
        pV.derivative.map (algebraMap V K) = 0 := by
      rw [← Polynomial.derivative_map, ← hpKmap, hpKzero]
    have hVKinj : Function.Injective (algebraMap V K) := by
      exact V.subtype_injective
    have hpVDerivative : pV.derivative = 0 :=
      (Polynomial.map_eq_zero_iff hVKinj).1 hpVmapDerivative
    have hpbarDerivative : pbar.derivative = 0 := by
      simp [pbar, Polynomial.derivative_map, hpVDerivative]
    apply hqDerivative
    rw [← hpbarEq]
    exact hpbarDerivative
  have haSeparable : IsSeparable K (a : L) := by
    change pK.Separable
    exact (Polynomial.separable_iff_derivative_ne_zero
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral (a : L)))).2
        hpKDerivative
  have hprimitiveK :
      IntermediateField.adjoin K ({(a : L)} : Set L) = ⊤ := by
    apply IntermediateField.adjoin_eq_top_iff.2
    exact pbL.adjoin_gen_eq_top
  have hresidueMinpoly :
      pV.map (IsLocalRing.residue V) =
        minpoly k (IsLocalRing.residue W a) := by
    change pbar = minpoly k (IsLocalRing.residue W a)
    rw [hares]
    exact hpbarEq
  have hpbarSeparable :
      (pV.map (IsLocalRing.residue V)).Separable := by
    change pbar.Separable
    rw [hpbarEq]
    exact hqSeparable
  refine ⟨a, pV, hprimitiveK, ?_, hresidueMinpoly,
    hpbarSeparable, haSeparable⟩
  change pV.map V.subtype = pK
  rw [hpKmap]
  ext n
  rfl

/-- Finite separability source for an unramified extension.

A finite extension satisfying the literal unramified condition is separable
when the base valuation is Henselian.  No separability of
`L/K` is assumed. -/
theorem finiteUnramifiedExtension_isSeparable_of_henselian
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (hUnramified : FiniteUnramifiedExtension v w hExt) :
    Algebra.IsSeparable K L := by
  obtain ⟨a, _F, hprimitiveK, _hfieldMinpoly, _hresidueMinpoly,
    _hresidueSeparable, haSeparable⟩ :=
    exists_primitive_lift_minpoly_of_finiteUnramifiedExtension
      v w hExt hhens hUnramified
  apply (separableClosure.eq_top_iff (F := K) (E := L)).1
  apply top_unique
  rw [← hprimitiveK]
  apply IntermediateField.adjoin_le_iff.2
  intro x hx
  have hxEq : x = (a : L) := by simpa using hx
  rw [hxEq]
  exact mem_separableClosure_iff.2 haSeparable

end FiniteUnramifiedExtensionSeparability

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.RamificationIndexTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Ramification index in valued-field towers

The generic tower and embedding-monotonicity lemmas extracted from the tame adapter.
-/

noncomputable section

universe u

namespace AlgebraicNumberTheory
namespace Valuations

section RamificationIndexTower

variable {K M L : Type u} [Field K] [Field M] [Field L]
variable [Algebra K M] [Algebra M L]

/-- The actual value-group ramification index is multiplicative in exact
valued-field towers. -/
theorem exponentialRamificationIndex_mul_in_tower
    (v : LubinTate.Valuations.ExponentialValuation K)
    (u : LubinTate.Valuations.ExponentialValuation M)
    (w : LubinTate.Valuations.ExponentialValuation L)
    (hKM : ∀ a : K, u (algebraMap K M a) = v a)
    (hML : ∀ a : M, w (algebraMap M L a) = u a) :
    exponentialRamificationIndex v u * exponentialRamificationIndex u w =
      exponentialRamificationIndex v w := by
  let GammaK := exponentialValueSubgroup v
  let GammaM := exponentialValueSubgroup u
  let GammaL := exponentialValueSubgroup w
  let H : AddSubgroup GammaL := GammaK.comap GammaL.subtype
  let J : AddSubgroup GammaL := GammaM.comap GammaL.subtype
  have hHJ : H ≤ J := by
    intro x hx
    change (x : ℝ) ∈ GammaM
    exact exponentialValueSubgroup_le_of_extends v u hKM hx
  let f : J →+ GammaM :=
    { toFun := fun x ↦ ⟨(x : ℝ), x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hf : Function.Surjective f := by
    intro y
    have hyL : (y : ℝ) ∈ GammaL :=
      exponentialValueSubgroup_le_of_extends u w hML y.property
    let x : J := ⟨⟨(y : ℝ), hyL⟩, y.property⟩
    refine ⟨x, ?_⟩
    exact Subtype.ext rfl
  let HKM : AddSubgroup GammaM := GammaK.comap GammaM.subtype
  have hcomap : HKM.comap f = H.addSubgroupOf J := by
    ext x
    rfl
  have hrelative : H.relIndex J = exponentialRamificationIndex v u := by
    have hi := AddSubgroup.index_comap_of_surjective HKM hf
    rw [hcomap] at hi
    simpa only [AddSubgroup.relIndex, exponentialRamificationIndex,
      ExponentialValueGroupQuotient, AddSubgroup.index_eq_card,
      GammaK, GammaM, HKM] using hi
  rw [← hrelative]
  simpa only [exponentialRamificationIndex, ExponentialValueGroupQuotient,
    AddSubgroup.index_eq_card, GammaK, GammaM, GammaL, H, J] using
      (AddSubgroup.relIndex_mul_index hHJ)

/-- In a finite relative extension, the ramification index of the lower
stage is at most that of the whole exact valued-field tower. -/
theorem exponentialRamificationIndex_le_in_tower
    [FiniteDimensional M L]
    (v : LubinTate.Valuations.ExponentialValuation K)
    (u : LubinTate.Valuations.ExponentialValuation M)
    (w : LubinTate.Valuations.ExponentialValuation L)
    (hKM : ∀ a : K, u (algebraMap K M a) = v a)
    (hML : ∀ a : M, w (algebraMap M L a) = u a) :
    exponentialRamificationIndex v u ≤ exponentialRamificationIndex v w := by
  calc
    exponentialRamificationIndex v u ≤
        exponentialRamificationIndex v u * exponentialRamificationIndex u w :=
      Nat.le_mul_of_pos_right _
        (exponentialRamificationIndex_pos_of_finiteDimensional u w hML)
    _ = exponentialRamificationIndex v w :=
      exponentialRamificationIndex_mul_in_tower v u w hKM hML

/-- Ramification index is monotone along an algebra embedding of finite
extensions.  The embedding supplies the relative algebra and scalar-tower
structures used by `exponentialRamificationIndex_le_in_tower`. -/
theorem exponentialRamificationIndex_le_of_algHom
    {K E D : Type} [Field K] [Field E] [Field D]
    [Algebra K E] [Algebra K D]
    [FiniteDimensional K E] [FiniteDimensional K D]
    (i : E →ₐ[K] D)
    (v : LubinTate.Valuations.ExponentialValuation K)
    (u : LubinTate.Valuations.ExponentialValuation E)
    (w : LubinTate.Valuations.ExponentialValuation D)
    (hKE : ∀ x : K, u (algebraMap K E x) = v x)
    (hED : ∀ x : E, w (i x) = u x) :
    exponentialRamificationIndex v u ≤ exponentialRamificationIndex v w := by
  let : Algebra E D := i.toRingHom.toAlgebra
  let : IsScalarTower K E D := IsScalarTower.of_algebraMap_eq fun x => by
    exact (i.commutes x).symm
  let : FiniteDimensional E D := FiniteDimensional.right K E D
  have hED' : ∀ x : E, w (algebraMap E D x) = u x := by
    intro x
    exact hED x
  exact exponentialRamificationIndex_le_in_tower v u w hKE hED'

end RamificationIndexTower


end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.MaximalSubextension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The maximal unramified subextension

Let `L/K` be an algebraic valued extension.  Its maximal unramified
subextension is the compositum, inside `L`, of all unramified subextensions.
Since the finite unramified-extension definition defines an arbitrary unramified extension as a union of
finite unramified subextensions, this compositum is the supremum of the finite
unramified intermediate fields.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

section MaximalUnramifiedSubextension

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]

/-- The finite unramified intermediate fields occurring in the finite unramified-extension definition. -/
def finiteUnramifiedSubextensions
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    Set (IntermediateField K L) :=
  {E | FiniteUnramifiedSubextension v w hExt E}

@[simp]
theorem mem_finiteUnramifiedSubextensions_iff
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {E : IntermediateField K L} :
    E ∈ finiteUnramifiedSubextensions v w hExt ↔
      FiniteUnramifiedSubextension v w hExt E :=
  Iff.rfl

/-- The maximal unramified
subextension `T/K` of `L/K`.

The supremum is the field compositum.  Indexing by finite unramified
subextensions is literal the finite unramified-extension definition: every arbitrary unramified
subextension is their union. -/
def maximalUnramifiedSubextension
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    IntermediateField K L :=
  sSup (finiteUnramifiedSubextensions v w hExt)

/-- Every finite unramified subextension is contained in `T`. -/
theorem finiteUnramifiedSubextension_le_maximal
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {E : IntermediateField K L}
    (hE : FiniteUnramifiedSubextension v w hExt E) :
    E ≤ maximalUnramifiedSubextension v w hExt := by
  apply le_sSup
  exact hE

/-- `T` is the least intermediate field containing every finite unramified
subextension. -/
theorem maximalUnramifiedSubextension_le
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {M : IntermediateField K L}
    (hM : ∀ E : IntermediateField K L,
      FiniteUnramifiedSubextension v w hExt E → E ≤ M) :
    maximalUnramifiedSubextension v w hExt ≤ M := by
  apply sSup_le
  intro E hE
  exact hM E hE

/-- The least-upper-bound characterization of the maximal-unramified-subextension definition. -/
theorem maximalUnramifiedSubextension_le_iff
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {M : IntermediateField K L} :
    maximalUnramifiedSubextension v w hExt ≤ M ↔
      ∀ E : IntermediateField K L,
        FiniteUnramifiedSubextension v w hExt E → E ≤ M := by
  constructor
  · intro h E hE
    exact (finiteUnramifiedSubextension_le_maximal v w hExt hE).trans h
  · exact maximalUnramifiedSubextension_le v w hExt

end MaximalUnramifiedSubextension

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.ResidueEmbedding
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite-subextension sources for residue embeddings

For the maximal unramified subextension `T`, the maximal-residue theorem identifies the
residue field with the separable closure of the base residue field and the
value group with that of the base.  This file proves the two corresponding
statements for every finite unramified subextension used to form `T`.

Passing these statements through the whole supremum requires closure under
finite composita (stability under finite composita); that missing step is not inserted here as an
extra hypothesis.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

section FiniteUnramifiedSubextensionInvariants

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]

/-- Inclusion of the valuation ring of a restricted valuation into the
ambient valuation ring. -/
def restrictedValuationRingMapToAmbient
    (w : LubinTate.Valuations.ExponentialValuation L) (E : IntermediateField K L) :
    LubinTate.Valuations.exponentialValuationSubring
        (exponentialValuationRestrict w E) →+*
      LubinTate.Valuations.exponentialValuationSubring w :=
  E.val.toRingHom.restrict _ _ fun x hx ↦ by
    change (0 : WithTop ℝ) ≤ w (x : L)
    exact hx

@[simp]
theorem restrictedValuationRingMapToAmbient_apply
    (w : LubinTate.Valuations.ExponentialValuation L) (E : IntermediateField K L)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (exponentialValuationRestrict w E)) :
    ((restrictedValuationRingMapToAmbient w E x :
      LubinTate.Valuations.exponentialValuationSubring w) : L) = (x : E) :=
  rfl

/-- The restricted-to-ambient valuation-ring map is local, hence induces an
injective map on the actual residue fields. -/
theorem restrictedValuationRingMapToAmbient_isLocalHom
    (w : LubinTate.Valuations.ExponentialValuation L) (E : IntermediateField K L) :
    IsLocalHom (restrictedValuationRingMapToAmbient w E) := by
  constructor
  intro x hx
  have hwzero :
      w (((restrictedValuationRingMapToAmbient w E) x :
        LubinTate.Valuations.exponentialValuationSubring w) : L) = 0 :=
    LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit w hx
  have hrestrict : exponentialValuationRestrict w E (x : E) = 0 := by
    exact hwzero
  exact LubinTate.Valuations.isUnit_of_exponentialValuation_eq_zero
    (exponentialValuationRestrict w E) hrestrict

/-- The residue-field embedding from a restricted intermediate field into
the ambient residue field, as an algebra homomorphism over the base residue
field. -/
def restrictedResidueAlgHomToAmbient
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (E : IntermediateField K L) :
    let vE := exponentialValuationRestrict w E
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let VE := LubinTate.Valuations.exponentialValuationSubring vE
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v vE
      (exponentialValuationRestrict_extends v w hExt E)
    let j := restrictedValuationRingMapToAmbient w E
    let b := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v vE
        (exponentialValuationRestrict_extends v w hExt E)
    letI : IsLocalHom j :=
      restrictedValuationRingMapToAmbient_isLocalHom w E
    letI : IsLocalHom b :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let kE := IsLocalRing.ResidueField VE
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k kE := (IsLocalRing.ResidueField.map i).toAlgebra
    letI : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
    kE →ₐ[k] ell := by
  let vE := exponentialValuationRestrict w E
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let VE := LubinTate.Valuations.exponentialValuationSubring vE
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v vE
    (exponentialValuationRestrict_extends v w hExt E)
  let j := restrictedValuationRingMapToAmbient w E
  let b := unramifiedValuationRingValuationRingMap v w hExt
  letI : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v vE
      (exponentialValuationRestrict_extends v w hExt E)
  letI : IsLocalHom j :=
    restrictedValuationRingMapToAmbient_isLocalHom w E
  letI : IsLocalHom b :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let k := IsLocalRing.ResidueField V
  let kE := IsLocalRing.ResidueField VE
  let ell := IsLocalRing.ResidueField W
  letI : Algebra k kE := (IsLocalRing.ResidueField.map i).toAlgebra
  letI : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
  refine
    { IsLocalRing.ResidueField.map j with
      commutes' := ?_ }
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rfl

/-- Value-group source for the finite unramified embedding.

Every finite unramified subextension occurring in the maximal-unramified-subextension definition has exactly
the value subgroup of the base field. -/
theorem finiteUnramifiedSubextension_valueSubgroup_eq
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {E : IntermediateField K L}
    (hE : FiniteUnramifiedSubextension v w hExt E) :
    exponentialValueSubgroup
        (exponentialValuationRestrict w E) =
      exponentialValueSubgroup v := by
  rcases hE with ⟨hfin, hUnramified⟩
  let : FiniteDimensional K E := hfin
  exact exponentialValueSubgroup_eq_of_finiteUnramifiedExtension
    v (exponentialValuationRestrict w E)
      (exponentialValuationRestrict_extends v w hExt E) hUnramified

/-- Residue-field source for the finite unramified embedding.

The image in the ambient residue field of every residue class from a finite
unramified subextension lies in the separable closure of the base residue
field. -/
theorem finiteUnramifiedSubextension_residue_image_mem_separableClosure
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {E : IntermediateField K L}
    (hE : FiniteUnramifiedSubextension v w hExt E)
    (x : IsLocalRing.ResidueField
      (LubinTate.Valuations.exponentialValuationSubring
        (exponentialValuationRestrict w E))) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let b := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom b :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
    restrictedResidueAlgHomToAmbient v w hExt E x ∈
      separableClosure k ell := by
  rcases hE with ⟨hfin, hUnramified⟩
  let : FiniteDimensional K E := hfin
  let vE := exponentialValuationRestrict w E
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let VE := LubinTate.Valuations.exponentialValuationSubring vE
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v vE
    (exponentialValuationRestrict_extends v w hExt E)
  let j := restrictedValuationRingMapToAmbient w E
  let b := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v vE
      (exponentialValuationRestrict_extends v w hExt E)
  let : IsLocalHom j :=
    restrictedValuationRingMapToAmbient_isLocalHom w E
  let : IsLocalHom b :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let k := IsLocalRing.ResidueField V
  let kE := IsLocalRing.ResidueField VE
  let ell := IsLocalRing.ResidueField W
  let : Algebra k kE := (IsLocalRing.ResidueField.map i).toAlgebra
  let : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
  have hsep : Algebra.IsSeparable k kE := hUnramified.1
  let : Algebra.IsSeparable k kE := hsep
  let f : kE →ₐ[k] ell :=
    restrictedResidueAlgHomToAmbient v w hExt E
  apply (map_mem_separableClosure_iff f).2
  exact mem_separableClosure_iff.2
    (Algebra.IsSeparable.isSeparable k x)

/-- Field-range form of the finite residue-field inclusion for an unramified
subextension. -/
theorem finiteUnramifiedSubextension_residue_fieldRange_le_separableClosure
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {E : IntermediateField K L}
    (hE : FiniteUnramifiedSubextension v w hExt E) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let vE := exponentialValuationRestrict w E
    let VE := LubinTate.Valuations.exponentialValuationSubring vE
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v vE
      (exponentialValuationRestrict_extends v w hExt E)
    let b := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v vE
        (exponentialValuationRestrict_extends v w hExt E)
    letI : IsLocalHom b :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    let k := IsLocalRing.ResidueField V
    let kE := IsLocalRing.ResidueField VE
    let ell := IsLocalRing.ResidueField W
    letI : Algebra k kE := (IsLocalRing.ResidueField.map i).toAlgebra
    letI : Algebra k ell := (IsLocalRing.ResidueField.map b).toAlgebra
    (restrictedResidueAlgHomToAmbient v w hExt E).fieldRange ≤
      separableClosure k ell := by
  simp only
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact finiteUnramifiedSubextension_residue_image_mem_separableClosure
    v w hExt hE x

end FiniteUnramifiedSubextensionInvariants

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.ExponentialValuation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Canonical exponential valuation attached to an absolute value

The localization arguments of the ramification-localization construction are naturally multiplicative, whereas the
unramified predicates of the unramified-extension construction use additive exponential valuations.  This file
supplies the canonical conversion `v(x) = -log |x|`.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

variable {K : Type*} [Field K]

/-- The additive exponential valuation `- log |x|`, with value `∞` at zero. -/
def absoluteValueExponentialValuation
    (abv : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue abv) :
    LubinTate.Valuations.ExponentialValuation K := by
  classical
  refine
    { toFun := fun x ↦
        if x = 0 then ⊤ else ((-Real.log (abv x) : ℝ) : WithTop ℝ)
      eq_top_iff := ?_
      map_mul := ?_
      add_le_min := ?_ }
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  · intro x y
    by_cases hx : x = 0
    · subst x
      simp
    by_cases hy : y = 0
    · subst y
      simp
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hx, hy, hxy, ite_false, map_mul]
    rw [Real.log_mul (abv.ne_zero hx) (abv.ne_zero hy)]
    simp only [neg_add, WithTop.coe_add]
  · intro x y
    by_cases hx : x = 0
    · subst x
      simp
    by_cases hy : y = 0
    · subst y
      simp
    by_cases hxy : x + y = 0
    · simp [hxy]
    simp only [hx, hy, hxy, ite_false]
    apply WithTop.coe_le_coe.mpr
    by_cases hle : abv x ≤ abv y
    · have hlogxy : Real.log (abv x) ≤ Real.log (abv y) :=
        Real.strictMonoOn_log.monotoneOn (abv.pos hx) (abv.pos hy) hle
      rw [min_eq_right (neg_le_neg hlogxy)]
      apply neg_le_neg
      exact Real.strictMonoOn_log.monotoneOn (abv.pos hxy) (abv.pos hy)
        (((LubinTate.Valuations.strong_triangle_of_nonarchimedean abv hnonarch)
          x y).trans (max_eq_right hle).le)
    · have hyx : abv y ≤ abv x := le_of_not_ge hle
      have hlogyx : Real.log (abv y) ≤ Real.log (abv x) :=
        Real.strictMonoOn_log.monotoneOn (abv.pos hy) (abv.pos hx) hyx
      rw [min_eq_left (neg_le_neg hlogyx)]
      apply neg_le_neg
      exact Real.strictMonoOn_log.monotoneOn (abv.pos hxy) (abv.pos hx)
        (((LubinTate.Valuations.strong_triangle_of_nonarchimedean abv hnonarch)
          x y).trans (max_eq_left hyx).le)

@[simp] theorem absoluteValueExponentialValuation_apply_ne_zero
    (abv : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue abv)
    {x : K} (hx : x ≠ 0) :
    absoluteValueExponentialValuation abv hnonarch x =
      ((-Real.log (abv x) : ℝ) : WithTop ℝ) := by
  simp [absoluteValueExponentialValuation, hx]

/-- The original absolute value is associated to its canonical exponential
valuation, with base `e`. -/
theorem absoluteValueExponentialValuation_associated
    (abv : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue abv) :
    LubinTate.Valuations.AssociatedAbsoluteValue
      (absoluteValueExponentialValuation abv hnonarch)
      (Real.exp 1) abv := by
  refine ⟨Real.one_lt_exp_iff.mpr zero_lt_one, ?_⟩
  intro x hx
  refine ⟨-Real.log (abv x), ?_, ?_⟩
  · simp [absoluteValueExponentialValuation, hx]
  · simp only [neg_neg]
    exact (Real.exp_log (abv.pos hx)).symm.trans
      (Real.exp_one_rpow (Real.log (abv x))).symm

/-- Extensionality for exponential valuations. -/
theorem exponentialValuation_ext
    (v w : LubinTate.Valuations.ExponentialValuation K) (h : ∀ x, v x = w x) : v = w := by
  cases v with
  | mk vf vtop vmul vadd =>
      cases w with
      | mk wf wtop wmul wadd =>
          have hvw : vf = wf := funext h
          subst wf
          rfl

/-- Converting the canonical associated absolute value back by `-log`
recovers the original exponential valuation literally. -/
theorem absoluteValueExponentialValuation_associated_eq
    (v : LubinTate.Valuations.ExponentialValuation K) :
    absoluteValueExponentialValuation
        (exponentialAssociatedAbsoluteValue v)
        (associatedAbsoluteValue_nonarchimedean v (Real.exp 1)
          (exponentialAssociatedAbsoluteValue v)
          (exponentialAssociatedAbsoluteValue_associated v)) = v := by
  apply exponentialValuation_ext
  intro x
  by_cases hx : x = 0
  · subst x
    simp [absoluteValueExponentialValuation,
      exponentialAssociatedAbsoluteValue, (v.eq_top_iff 0).mpr rfl]
  · rw [absoluteValueExponentialValuation_apply_ne_zero _ _ hx]
    simp [exponentialAssociatedAbsoluteValue, hx, Real.log_exp,
      WithTop.coe_untop₀_of_ne_top
        (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hx)]

/-- Exact extension of nonarchimedean absolute values gives exact extension
of their canonical exponential valuations. -/
theorem absoluteValueExponentialValuation_extends
    {L : Type*} [Field L] [Algebra K L]
    (av : AbsoluteValue K ℝ) (aw : AbsoluteValue L ℝ)
    (hav : LubinTate.Valuations.NonarchimedeanAbsoluteValue av)
    (haw : LubinTate.Valuations.NonarchimedeanAbsoluteValue aw)
    (hExt : ∀ x : K, aw (algebraMap K L x) = av x) :
    ∀ x : K,
      absoluteValueExponentialValuation aw haw (algebraMap K L x) =
        absoluteValueExponentialValuation av hav x := by
  intro x
  by_cases hx : x = 0
  · subst x
    simp [absoluteValueExponentialValuation]
  · have hmx : algebraMap K L x ≠ 0 := (map_ne_zero _).mpr hx
    simp [absoluteValueExponentialValuation, hx, hmx, hExt]

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PrincipalUnitActions
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


/-!
# Actions on principal-unit quotients

Transports valuation-ring automorphisms to maximal-ideal powers, principal
units, and their successive quotients, together with the resulting actions.
-/

set_option autoImplicit false

namespace LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel

/-- A ring equivalence of a valuation integer ring preserves the maximal ideal. -/
theorem integerRingEquiv_mem_maximalIdeal
    (K : Type u) [Field K] [ValuativeRel K]
    (e : 𝒪[K] ≃+* 𝒪[K]) (x : 𝒪[K]) :
    e x ∈ (𝓂[K] : Ideal 𝒪[K]) ↔ x ∈ (𝓂[K] : Ideal 𝒪[K]) := by
  rw [IsLocalRing.mem_maximalIdeal, map_mem_nonunits_iff e,
    ← IsLocalRing.mem_maximalIdeal]

/-- A ring equivalence of a valuation integer ring maps the maximal ideal to itself. -/
theorem integerRingEquiv_map_maximalIdeal
    (K : Type u) [Field K] [ValuativeRel K]
    (e : 𝒪[K] ≃+* 𝒪[K]) :
    Ideal.map e.toRingHom (𝓂[K] : Ideal 𝒪[K]) = (𝓂[K] : Ideal 𝒪[K]) := by
  ext y
  constructor
  · intro hy
    rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 hy with
      ⟨x, hx, rfl⟩
    exact (integerRingEquiv_mem_maximalIdeal K e x).2 hx
  · intro hy
    refine (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).2 ?_
    refine ⟨e.symm y, ?_, by simp⟩
    have hy' : e (e.symm y) ∈ (𝓂[K] : Ideal 𝒪[K]) := by
      simpa using hy
    exact (integerRingEquiv_mem_maximalIdeal K e (e.symm y)).1 hy'

/-- A ring equivalence of a valuation integer ring maps every maximal-ideal power to itself. -/
theorem integerRingEquiv_map_maximalIdeal_pow
    (K : Type u) [Field K] [ValuativeRel K]
    (e : 𝒪[K] ≃+* 𝒪[K]) (n : Nat) :
    Ideal.map e.toRingHom (𝓂[K] ^ n : Ideal 𝒪[K]) =
      (𝓂[K] ^ n : Ideal 𝒪[K]) := by
  rw [Ideal.map_pow, integerRingEquiv_map_maximalIdeal]

/-- Membership in every maximal-ideal power is invariant under an integer-ring equivalence. -/
theorem integerRingEquiv_mem_maximalIdeal_pow
    (K : Type u) [Field K] [ValuativeRel K]
    (e : 𝒪[K] ≃+* 𝒪[K]) (n : Nat) (x : 𝒪[K]) :
    e x ∈ (𝓂[K] ^ n : Ideal 𝒪[K]) ↔ x ∈ (𝓂[K] ^ n : Ideal 𝒪[K]) := by
  constructor
  · intro hx
    have hxmap :
        e.symm (e x) ∈ Ideal.map e.symm.toRingHom (𝓂[K] ^ n : Ideal 𝒪[K]) :=
      Ideal.mem_map_of_mem e.symm.toRingHom hx
    rw [integerRingEquiv_map_maximalIdeal_pow K e.symm n] at hxmap
    simpa using hxmap
  · intro hx
    have hxmap : e x ∈ Ideal.map e.toRingHom (𝓂[K] ^ n : Ideal 𝒪[K]) :=
      Ideal.mem_map_of_mem e.toRingHom hx
    rw [integerRingEquiv_map_maximalIdeal_pow K e n] at hxmap
    exact hxmap

/-- The induced additive equivalence on the ideal power `𝓂^n`. -/
def maximalIdealPowMapEquivOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    ((𝓂[K] ^ n : Ideal 𝒪[K]) : Type u) ≃+
      ((𝓂[K] ^ n : Ideal 𝒪[K]) : Type u) where
  toFun a := ⟨e (a : 𝒪[K]), (integerRingEquiv_mem_maximalIdeal_pow K e n a).2 a.2⟩
  invFun a :=
    ⟨e.symm (a : 𝒪[K]), (integerRingEquiv_mem_maximalIdeal_pow K e.symm n a).2 a.2⟩
  left_inv := by
    intro a
    ext
    simp
  right_inv := by
    intro a
    ext
    simp
  map_add' := by
    intro a b
    ext
    simp

/-- An integer-ring equivalence transports an element of a maximal-ideal power by applying the
underlying ring equivalence. -/
theorem maximalIdealPowMapEquivOfIntegerRingEquiv_apply
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K])
    (a : ((𝓂[K] ^ n : Ideal 𝒪[K]) : Type u)) :
    (maximalIdealPowMapEquivOfIntegerRingEquiv K n e a : 𝒪[K]) = e (a : 𝒪[K]) :=
  rfl

 theorem maximalIdealPowSuccQuotMapOfIntegerRingEquiv_respects
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K])
    (a b : ((𝓂[K] ^ n : Ideal 𝒪[K]) : Type u))
    (hab : a - b ∈ maximalIdealPowSuccSubmodule K n) :
    maximalIdealPowSuccQuotMk K n
        (maximalIdealPowMapEquivOfIntegerRingEquiv K n e a) =
      maximalIdealPowSuccQuotMk K n
        (maximalIdealPowMapEquivOfIntegerRingEquiv K n e b) := by
  apply (maximalIdealPowSuccQuotMk_eq_iff K n _ _).2
  rw [mem_maximalIdealPowSuccSubmodule_iff]
  change e (a : 𝒪[K]) - e (b : 𝒪[K]) ∈
    (𝓂[K] ^ (n + 1) : Ideal 𝒪[K])
  rw [← map_sub]
  exact (integerRingEquiv_mem_maximalIdeal_pow K e (n + 1)
    ((a - b : (𝓂[K] ^ n : Ideal 𝒪[K])) : 𝒪[K])).2
      ((mem_maximalIdealPowSuccSubmodule_iff K n (a - b)).1 hab)

/-- The induced additive homomorphism on `𝓂^n/𝓂^(n+1)`. -/
def maximalIdealPowSuccQuotMapOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    MaximalIdealPowSuccQuot K n →+ MaximalIdealPowSuccQuot K n := by
  let f : MaximalIdealPowSuccQuot K n → MaximalIdealPowSuccQuot K n :=
    maximalIdealPowSuccQuotLift n
      (fun a => maximalIdealPowSuccQuotMk K n
        (maximalIdealPowMapEquivOfIntegerRingEquiv K n e a))
      (maximalIdealPowSuccQuotMapOfIntegerRingEquiv_respects K n e)
  refine
    { toFun := f
      map_zero' := ?_
      map_add' := ?_ }
  · change f 0 = 0
    rw [← map_zero (maximalIdealPowSuccQuotMk K n)]
    dsimp only [f]
    rw [maximalIdealPowSuccQuotLift_mk, map_zero, map_zero]
  · intro x y
    change f (x + y) = f x + f y
    refine MaximalIdealPowSuccQuot.inductionOn₂ n
      (motive := fun x' y' => f (x' + y') = f x' + f y') x y ?_
    intro a b
    rw [← map_add (maximalIdealPowSuccQuotMk K n)]
    dsimp only [f]
    rw [maximalIdealPowSuccQuotLift_mk,
      maximalIdealPowSuccQuotLift_mk,
      maximalIdealPowSuccQuotLift_mk, map_add, map_add]

/-- The map on successive maximal-ideal quotients sends a representative to the class of its image
under the ring equivalence. -/
theorem maximalIdealPowSuccQuotMapOfIntegerRingEquiv_mk
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K])
    (a : ((𝓂[K] ^ n : Ideal 𝒪[K]) : Type u)) :
    maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e
        (maximalIdealPowSuccQuotMk K n a) =
      maximalIdealPowSuccQuotMk K n
        (maximalIdealPowMapEquivOfIntegerRingEquiv K n e a) := by
  change maximalIdealPowSuccQuotLift n
      (fun b => maximalIdealPowSuccQuotMk K n
        (maximalIdealPowMapEquivOfIntegerRingEquiv K n e b))
      (maximalIdealPowSuccQuotMapOfIntegerRingEquiv_respects K n e)
      (maximalIdealPowSuccQuotMk K n a) =
    maximalIdealPowSuccQuotMk K n
      (maximalIdealPowMapEquivOfIntegerRingEquiv K n e a)
  exact maximalIdealPowSuccQuotLift_mk n _ _ a

/-- The induced additive equivalence on `𝓂^n/𝓂^(n+1)`. -/
def maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    MaximalIdealPowSuccQuot K n ≃+ MaximalIdealPowSuccQuot K n where
  toFun := maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e
  invFun := maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e.symm
  left_inv := by
    intro x
    refine MaximalIdealPowSuccQuot.inductionOn n
      (motive := fun x' =>
        maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e.symm
            (maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e x') = x')
      x ?_
    intro a
    rw [maximalIdealPowSuccQuotMapOfIntegerRingEquiv_mk,
      maximalIdealPowSuccQuotMapOfIntegerRingEquiv_mk]
    have h := (maximalIdealPowMapEquivOfIntegerRingEquiv K n e).left_inv a
    exact congrArg (maximalIdealPowSuccQuotMk K n) h
  right_inv := by
    intro x
    refine MaximalIdealPowSuccQuot.inductionOn n
      (motive := fun x' =>
        maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e
            (maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e.symm x') = x')
      x ?_
    intro a
    rw [maximalIdealPowSuccQuotMapOfIntegerRingEquiv_mk,
      maximalIdealPowSuccQuotMapOfIntegerRingEquiv_mk]
    have h := (maximalIdealPowMapEquivOfIntegerRingEquiv K n e).right_inv a
    exact congrArg (maximalIdealPowSuccQuotMk K n) h
  map_add' := by
    intro x y
    exact map_add (maximalIdealPowSuccQuotMapOfIntegerRingEquiv K n e) x y

/-- The equivalence of successive maximal-ideal quotients acts on classes by applying the
integer-ring equivalence. -/
theorem maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv_mk
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K])
    (a : ((𝓂[K] ^ n : Ideal 𝒪[K]) : Type u)) :
    maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
        (maximalIdealPowSuccQuotMk K n a) =
      maximalIdealPowSuccQuotMk K n
        (maximalIdealPowMapEquivOfIntegerRingEquiv K n e a) :=
  maximalIdealPowSuccQuotMapOfIntegerRingEquiv_mk K n e a

/-- Principal units are preserved by every valuation-integer-ring equivalence. -/
theorem principalUnits_integerRingEquiv_mem_self
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) (u : 𝒪[K]ˣ)
    (hu : u ∈ principalUnits K n) :
    Units.mapEquiv e.toMulEquiv u ∈ principalUnits K n :=
  principalUnits_integerRingEquiv_mem K n e
    (fun x hx => (integerRingEquiv_mem_maximalIdeal_pow K e n x).2 hx) u hu

/-- The induced multiplicative equivalence on the `n`-th principal-unit group. -/
def principalUnitsMapEquivOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    principalUnits K n ≃* principalUnits K n where
  toFun u :=
    ⟨Units.mapEquiv e.toMulEquiv u.1,
      principalUnits_integerRingEquiv_mem_self K n e u.1 u.2⟩
  invFun u :=
    ⟨Units.mapEquiv e.symm.toMulEquiv u.1,
      principalUnits_integerRingEquiv_mem_self K n e.symm u.1 u.2⟩
  left_inv := by
    intro u
    ext
    simp
  right_inv := by
    intro u
    ext
    simp
  map_mul' := by
    intro a b
    ext
    simp

/-- An integer-ring equivalence transports principal units by applying it to their underlying units.
An integer-ring equivalence transports principal units by applying it to their underlying units. -/
theorem principalUnitsMapEquivOfIntegerRingEquiv_apply
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) (u : principalUnits K n) :
    principalUnitsMapEquivOfIntegerRingEquiv K n e u =
      ⟨Units.mapEquiv e.toMulEquiv u.1,
        principalUnits_integerRingEquiv_mem_self K n e u.1 u.2⟩ :=
  rfl

/-- Transport of a principal unit of the form `1 + x` is the principal unit formed from the
transported `x`. -/
theorem principalUnitsMapEquivOfIntegerRingEquiv_oneAdd
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (hn : 1 ≤ n) (e : 𝒪[K] ≃+* 𝒪[K])
    (a : (𝓂[K] ^ n : Ideal 𝒪[K])) :
    principalUnitsMapEquivOfIntegerRingEquiv K n e
        (principalUnitOneAddOfMemPowSubgroup K hn (a : 𝒪[K]) a.2) =
      principalUnitOneAddOfMemPowSubgroup K hn
        (e (a : 𝒪[K])) ((integerRingEquiv_mem_maximalIdeal_pow K e n a).2 a.2) := by
  ext
  simp [principalUnitsMapEquivOfIntegerRingEquiv,
    principalUnitOneAddOfMemPowSubgroup, principalUnitOneAddOfMemPow_val]

/-- The induced homomorphism on the successive principal-unit quotient. -/
def principalUnitsSuccQuotMapOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    PrincipalUnitsSuccQuot K n →* PrincipalUnitsSuccQuot K n :=
  principalUnitsSuccQuotLift n
    ((principalUnitsSuccQuotMk K n).comp
      (principalUnitsMapEquivOfIntegerRingEquiv K n e).toMonoidHom)
    (by
      intro u hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        principalUnitsSuccQuotMk_eq_one_iff]
      exact principalUnits_integerRingEquiv_mem_self K (n + 1) e u.1 hu)

/-- The map on successive principal-unit quotients sends each class to the class of its transported
representative. -/
theorem principalUnitsSuccQuotMapOfIntegerRingEquiv_apply
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) (u : principalUnits K n) :
    principalUnitsSuccQuotMapOfIntegerRingEquiv K n e
        (principalUnitsSuccQuotMk K n u) =
      principalUnitsSuccQuotMk K n
        (principalUnitsMapEquivOfIntegerRingEquiv K n e u) :=
  rfl

/-- The induced multiplicative equivalence on `U^n/U^(n+1)`. -/
def principalUnitsSuccQuotMapEquivOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    PrincipalUnitsSuccQuot K n ≃* PrincipalUnitsSuccQuot K n where
  toFun := principalUnitsSuccQuotMapOfIntegerRingEquiv K n e
  invFun := principalUnitsSuccQuotMapOfIntegerRingEquiv K n e.symm
  left_inv := by
    intro x
    refine PrincipalUnitsSuccQuot.inductionOn n
      (motive := fun x' =>
        principalUnitsSuccQuotMapOfIntegerRingEquiv K n e.symm
            (principalUnitsSuccQuotMapOfIntegerRingEquiv K n e x') = x')
      x ?_
    intro u
    rw [principalUnitsSuccQuotMapOfIntegerRingEquiv_apply,
      principalUnitsSuccQuotMapOfIntegerRingEquiv_apply]
    have h := (principalUnitsMapEquivOfIntegerRingEquiv K n e).left_inv u
    exact congrArg
      (fun z : principalUnits K n =>
        principalUnitsSuccQuotMk K n z) h
  right_inv := by
    intro x
    refine PrincipalUnitsSuccQuot.inductionOn n
      (motive := fun x' =>
        principalUnitsSuccQuotMapOfIntegerRingEquiv K n e
            (principalUnitsSuccQuotMapOfIntegerRingEquiv K n e.symm x') = x')
      x ?_
    intro u
    rw [principalUnitsSuccQuotMapOfIntegerRingEquiv_apply,
      principalUnitsSuccQuotMapOfIntegerRingEquiv_apply]
    have h := (principalUnitsMapEquivOfIntegerRingEquiv K n e).right_inv u
    exact congrArg
      (fun z : principalUnits K n =>
        principalUnitsSuccQuotMk K n z) h
  map_mul' := by
    intro x y
    exact map_mul (principalUnitsSuccQuotMapOfIntegerRingEquiv K n e) x y

/-- The equivalence of successive principal-unit quotients is induced by transport along the
integer-ring equivalence. -/
theorem principalUnitsSuccQuotMapEquivOfIntegerRingEquiv_apply
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) (u : principalUnits K n) :
    principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
        (principalUnitsSuccQuotMk K n u) =
      principalUnitsSuccQuotMk K n
        (principalUnitsMapEquivOfIntegerRingEquiv K n e u) :=
  rfl

/-- The induced additive equivalence on the additive form of
`U^n/U^(n+1)`. -/
def principalUnitsSuccQuotAddEquivOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    Additive (PrincipalUnitsSuccQuot K n) ≃+
      Additive (PrincipalUnitsSuccQuot K n) where
  toFun x :=
    Additive.ofMul
      (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e (Additive.toMul x))
  invFun x :=
    Additive.ofMul
      (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e.symm (Additive.toMul x))
  left_inv := by
    intro x
    change Additive.ofMul
        (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e.symm
          (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e (Additive.toMul x))) =
      Additive.ofMul (Additive.toMul x)
    exact congrArg Additive.ofMul
      ((principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e).left_inv
        (Additive.toMul x))
  right_inv := by
    intro x
    change Additive.ofMul
        (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
          (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e.symm
            (Additive.toMul x))) =
      Additive.ofMul (Additive.toMul x)
    exact congrArg Additive.ofMul
      ((principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e).right_inv
        (Additive.toMul x))
  map_add' := by
    intro x y
    change Additive.ofMul
        (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
          (Additive.toMul (x + y))) =
      Additive.ofMul
        (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e (Additive.toMul x) *
          principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e (Additive.toMul y))
    rw [show Additive.toMul (x + y) = Additive.toMul x * Additive.toMul y from rfl]
    rw [map_mul]

/-- The additive equivalence on successive principal-unit quotients agrees with transport of
quotient representatives. -/
@[simp]
theorem principalUnitsSuccQuotAddEquivOfIntegerRingEquiv_apply
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) (x : PrincipalUnitsSuccQuot K n) :
    principalUnitsSuccQuotAddEquivOfIntegerRingEquiv K n e (Additive.ofMul x) =
      Additive.ofMul (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e x) :=
  rfl

/-- Multiplicative form of the induced equivalence on
`𝓂^n/𝓂^(n+1)`. -/
def maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) :
    Multiplicative (MaximalIdealPowSuccQuot K n) ≃*
      Multiplicative (MaximalIdealPowSuccQuot K n) where
  toFun x :=
    Multiplicative.ofAdd
      (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
        (Multiplicative.toAdd x))
  invFun x :=
    Multiplicative.ofAdd
      (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e.symm
        (Multiplicative.toAdd x))
  left_inv := by
    intro x
    change Multiplicative.ofAdd
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e.symm
          (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
            (Multiplicative.toAdd x))) =
      Multiplicative.ofAdd (Multiplicative.toAdd x)
    exact congrArg Multiplicative.ofAdd
      ((maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e).left_inv
        (Multiplicative.toAdd x))
  right_inv := by
    intro x
    change Multiplicative.ofAdd
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
          (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e.symm
            (Multiplicative.toAdd x))) =
      Multiplicative.ofAdd (Multiplicative.toAdd x)
    exact congrArg Multiplicative.ofAdd
      ((maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e).right_inv
        (Multiplicative.toAdd x))
  map_mul' := by
    intro x y
    change Multiplicative.ofAdd
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
          (Multiplicative.toAdd (x * y))) =
      Multiplicative.ofAdd
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
          (Multiplicative.toAdd x) +
        maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
          (Multiplicative.toAdd y))
    rw [show Multiplicative.toAdd (x * y) =
        Multiplicative.toAdd x + Multiplicative.toAdd y from rfl]
    rw [map_add]

/-- The multiplicative encoding of a successive ideal-quotient equivalence applies the original
additive transport map. -/
@[simp]
theorem maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv_apply
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (e : 𝒪[K] ≃+* 𝒪[K]) (x : MaximalIdealPowSuccQuot K n) :
    maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv K n e
        (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e x) :=
  rfl

/-- The map `𝓂^n/𝓂^(n+1) → U^n/U^(n+1)` induced by `a ↦ 1+a` is equivariant
for every valuation-integer-ring automorphism. -/
theorem principalUnitsSuccQuotOfMaximalIdealPowSuccQuot_integerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (hn : 1 ≤ n) (e : 𝒪[K] ≃+* 𝒪[K])
    (x : MaximalIdealPowSuccQuot K n) :
    principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
        (principalUnitsSuccQuotOfMaximalIdealPowSuccQuot K n hn x) =
      principalUnitsSuccQuotOfMaximalIdealPowSuccQuot K n hn
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e x) := by
  refine MaximalIdealPowSuccQuot.inductionOn n
    (motive := fun x' =>
      principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
          (principalUnitsSuccQuotOfMaximalIdealPowSuccQuot K n hn x') =
        principalUnitsSuccQuotOfMaximalIdealPowSuccQuot K n hn
          (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e x'))
    x ?_
  intro a
  rw [maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv_mk]
  change principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
      (principalUnitsSuccQuotOfIdealPow K n hn a) =
    principalUnitsSuccQuotOfIdealPow K n hn
      (maximalIdealPowMapEquivOfIntegerRingEquiv K n e a)
  rw [principalUnitsSuccQuotOfIdealPow_apply, principalUnitsSuccQuotOfIdealPow_apply,
    principalUnitsSuccQuotMapEquivOfIntegerRingEquiv_apply]
  congr 1
  exact principalUnitsMapEquivOfIntegerRingEquiv_oneAdd K n hn e a

/-- Additive form of equivariance of `a ↦ 1+a` on successive quotients. -/
theorem principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd_integerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (hn : 1 ≤ n) (e : 𝒪[K] ≃+* 𝒪[K])
    (x : MaximalIdealPowSuccQuot K n) :
    Additive.ofMul
        (principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
          (principalUnitsSuccQuotOfMaximalIdealPowSuccQuot K n hn x)) =
    principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd K n hn
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e x) := by
  rw [principalUnitsSuccQuotOfMaximalIdealPowSuccQuot_integerRingEquiv]
  rfl

/-- The additive isomorphism `𝓂^n/𝓂^(n+1) ≃ U^n/U^(n+1)` is equivariant for
every valuation-integer-ring automorphism. -/
theorem maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot_integerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (hn : 1 ≤ n) (e : 𝒪[K] ≃+* 𝒪[K])
    (x : MaximalIdealPowSuccQuot K n) :
    principalUnitsSuccQuotAddEquivOfIntegerRingEquiv K n e
        (maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot K n hn x) =
      maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot K n hn
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e x) := by
  rw [maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot_apply,
    principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd_apply,
    principalUnitsSuccQuotAddEquivOfIntegerRingEquiv_apply,
    maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot_apply]
  exact principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd_integerRingEquiv K n hn e x

/-- Multiplicative equivariance of the associated-graded comparison
`Multiplicative (𝓂^n/𝓂^(n+1)) ≃* U^n/U^(n+1)` for every
valuation-integer-ring automorphism. -/
theorem maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot_integerRingEquiv
    (K : Type u) [Field K] [ValuativeRel K]
    (n : Nat) (hn : 1 ≤ n) (e : 𝒪[K] ≃+* 𝒪[K])
    (x : Multiplicative (MaximalIdealPowSuccQuot K n)) :
    principalUnitsSuccQuotMapEquivOfIntegerRingEquiv K n e
        (maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot K n hn x) =
      maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot K n hn
        (maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv K n e x) := by
  change Additive.toMul
      (principalUnitsSuccQuotAddEquivOfIntegerRingEquiv K n e
        (maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot K n hn
          (Multiplicative.toAdd x))) =
    Additive.toMul
      (maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot K n hn
        (maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv K n e
          (Multiplicative.toAdd x)))
  exact congrArg Additive.toMul
    (maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot_integerRingEquiv
      K n hn e (Multiplicative.toAdd x))

end
end LocalFieldTheory

end
