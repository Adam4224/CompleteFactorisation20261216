-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0100
public import DZ436.P0095
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0103
public import DZ436.P0086
public import DZ436.P0030
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.GroupTheory.Torsion
public import DZ436.P0052
public import DZ436.P0013
public import DZ436.P0036
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.OpenSubgroup
public import DZ436.P0092

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicStructure.Core
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# First principal units in mixed characteristic

This module combines the deep free `Z_p` lattice with the finite quotient
exact sequence and packages the algebraic and topological structure of
the first principal-unit group.
-/

noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

open scoped WithZero nonZeroDivisors
open Module

variable {K : Type u} [Field K]

/-! ### The finite-level exact sequence and the first principal units -/

/-- Proof-relevant output of the finite-kernel/finite-quotient PID argument. -/
structure FiniteRankTorsionProjectionData
    (R M Q : Type*) [CommRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (f : M →ₗ[R] Q) (d : ℕ) where
  /-- The middle module is finitely generated over `R`. -/
  moduleFinite : Module.Finite R M
  /-- The torsion submodule of the middle module is finite. -/
  finiteTorsion : Finite (Submodule.torsion R M)
  /-- The restriction of `f` to the torsion submodule is injective. -/
  torsionProjection_injective :
    Function.Injective (f.domRestrict (Submodule.torsion R M))
  /-- The middle module has `R`-finrank `d`. -/
  finrankMiddle : Module.finrank R M = d
  /-- The torsion-free quotient of the middle module has `R`-finrank `d`. -/
  finrankFree :
    Module.finrank R (M ⧸ Submodule.torsion R M) = d

/-- A finite quotient together with its free kernel data. -/
structure FiniteQuotientSetup
    (R M Q : Type*) [CommRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (d : ℕ) where
  /-- The linear projection from the middle module to the quotient. -/
  projection : M →ₗ[R] Q
  /-- The projection onto the quotient is surjective. -/
  projection_surjective : Function.Surjective projection
  /-- The kernel of the projection is finitely generated over `R`. -/
  kernelFinite : Module.Finite R (LinearMap.ker projection)
  /-- The kernel of the projection is free over `R`. -/
  kernelFree : Module.Free R (LinearMap.ker projection)
  /-- The kernel of the projection has `R`-finrank `d`. -/
  kernelFinrank : Module.finrank R (LinearMap.ker projection) = d
  /-- The quotient module is torsion over `R`. -/
  quotientTorsion : Module.IsTorsion R Q

/-- The projection-free form of the finite-rank/torsion output.  Keeping the
large concrete quotient map out of downstream result types substantially
reduces elaboration. -/
structure FiniteRankTorsionData
    (R M Q : Type*) [CommRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (d : ℕ) where
  /-- The middle module is finitely generated over `R`. -/
  moduleFinite : Module.Finite R M
  /-- The torsion submodule of the middle module is finite. -/
  finiteTorsion : Finite (Submodule.torsion R M)
  /-- A linear map from the torsion submodule into the quotient module. -/
  torsionProjection : Submodule.torsion R M →ₗ[R] Q
  /-- The torsion projection is injective. -/
  torsionProjection_injective : Function.Injective torsionProjection
  /-- The middle module has `R`-finrank `d`. -/
  finrankMiddle : Module.finrank R M = d
  /-- The torsion-free quotient of the middle module has `R`-finrank `d`. -/
  finrankFree :
    Module.finrank R (M ⧸ Submodule.torsion R M) = d

/-- Algebraic bookkeeping for a finite torsion quotient of a finite free
kernel.  This is the PID step used in the mixed-characteristic field-unit structure theorem: it proves finite
generation and rank of the middle term, and embeds its torsion into the
finite quotient. -/
theorem finite_rank_and_torsion_projection_of_surjective
    {R M Q : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    (f : M →ₗ[R] Q) (hf : Function.Surjective f)
    [Finite Q] [Module.Finite R Q]
    [Module.Finite R (LinearMap.ker f)] [Module.Free R (LinearMap.ker f)]
    (d : ℕ) (hrankKer : Module.finrank R (LinearMap.ker f) = d)
    (hQtorsion : Module.IsTorsion R Q) :
    FiniteRankTorsionProjectionData R M Q f d := by
  let N := LinearMap.ker f
  let eQuot : (M ⧸ N) ≃ₗ[R] Q :=
    LinearMap.quotKerEquivOfSurjective f hf
  let : Module.Finite R (M ⧸ N) := Module.Finite.equiv eQuot.symm
  let hM : Module.Finite R M := Module.Finite.of_submodule_quotient N
  have hquotTorsion : Module.IsTorsion R (M ⧸ N) := by
    intro x
    rcases @hQtorsion (eQuot x) with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply eQuot.injective
    calc
      eQuot (a • x) = a • eQuot x := eQuot.map_smul a x
      _ = 0 := ha
      _ = eQuot 0 := (eQuot.map_zero).symm
  have hrankQuot : Module.finrank R (M ⧸ N) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr hquotTorsion
  have hrankM : Module.finrank R M = d := by
    have hsum := N.finrank_quotient_add_finrank
    rw [hrankQuot, zero_add] at hsum
    exact hsum.symm.trans hrankKer
  let T := Submodule.torsion R M
  let tproj : T →ₗ[R] Q := f.domRestrict T
  have htproj : Function.Injective tproj := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hzero : tproj (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hzN : (((x - y : T) : M)) ∈ N := by
      change f (((x - y : T) : M)) = 0
      exact hzero
    let zN : N := ⟨(((x - y : T) : M)), hzN⟩
    rcases (x - y).property with ⟨a, ha⟩
    have haz : (a : R) • zN = 0 := by
      apply Subtype.ext
      exact ha
    have ha_ne : (a : R) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp a.property
    have hzN_zero : zN = 0 :=
      (smul_eq_zero.mp haz).resolve_left ha_ne
    exact congrArg Subtype.val hzN_zero
  let hT : Finite T := Finite.of_injective tproj htproj
  let : Module.Finite R T := inferInstance
  have hTtorsion : Module.IsTorsion R T := by
    intro x
    rcases x.property with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha
  have hrankT : Module.finrank R T = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr hTtorsion
  let : Module.Finite R (M ⧸ T) := Module.Finite.quotient R T
  have hrankFree : Module.finrank R (M ⧸ T) = d := by
    have hsum := T.finrank_quotient_add_finrank
    rw [hrankT, add_zero] at hsum
    exact hsum.trans hrankM
  exact
    { moduleFinite := hM
      finiteTorsion := hT
      torsionProjection_injective := htproj
      finrankMiddle := hrankM
      finrankFree := hrankFree }

/-- Consume a finite quotient setup and forget the concrete quotient map
from the result type. -/
noncomputable def finite_rank_torsion_data_of_setup
    {R M Q : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R]
    [AddCommGroup M] [AddCommGroup Q] [Module R M] [Module R Q]
    [Finite Q] [Module.Finite R Q]
    (d : ℕ) (setup : FiniteQuotientSetup R M Q d) :
    FiniteRankTorsionData R M Q d := by
  letI : Module.Finite R (LinearMap.ker setup.projection) :=
    setup.kernelFinite
  letI : Module.Free R (LinearMap.ker setup.projection) :=
    setup.kernelFree
  let core := finite_rank_and_torsion_projection_of_surjective
    setup.projection setup.projection_surjective d
      setup.kernelFinrank setup.quotientTorsion
  exact
    { moduleFinite := core.moduleFinite
      finiteTorsion := core.finiteTorsion
      torsionProjection :=
        setup.projection.domRestrict (Submodule.torsion R M)
      torsionProjection_injective := core.torsionProjection_injective
      finrankMiddle := core.finrankMiddle
      finrankFree := core.finrankFree }

/-- The proof-relevant algebraic package used to assemble the topological
classification of the first principal units. -/
structure FirstPrincipalUnitAlgebraicData
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (p d : ℕ) where
  /-- The exponent in the prime-power order `p ^ a` of the torsion subgroup. -/
  a : ℕ
  /-- The first principal-unit module is finitely generated over `R`. -/
  moduleFinite : Module.Finite R M
  /-- The torsion submodule is finite. -/
  finiteTorsion : Finite (Submodule.torsion R M)
  /-- The torsion submodule is cyclic as an additive group. -/
  cyclicTorsion : IsAddCyclic (Submodule.torsion R M)
  /-- The torsion submodule has cardinality `p ^ a`. -/
  cardTorsion :
    letI := finiteTorsion
    Nat.card (Submodule.torsion R M) = p ^ a
  /-- The torsion-free quotient has `R`-finrank `d`. -/
  finrankFree :
    Module.finrank R (M ⧸ Submodule.torsion R M) = d

/-- A finite additive group that embeds, after changing notation, into the
multiplicative group of a domain is cyclic.  Keeping the type-tag conversion at
this general boundary avoids repeating it for complicated submodule types. -/
theorem isAddCyclic_of_injective_multiplicative_map
    {A U D : Type*} [AddGroup A] [Group U]
    [CommRing D] [IsDomain D] [Finite A]
    (f : A →+ Additive U) (g : U →* D)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsAddCyclic A := by
  let fmul : Multiplicative A →* U :=
    AddMonoidHom.toMultiplicativeLeft f
  have hfmul : Function.Injective fmul := by
    intro x y hxy
    exact Multiplicative.toAdd.injective
      (hf (Additive.toMul.injective hxy))
  exact isCyclic_multiplicative_iff.mp
    (isCyclic_of_injective_ringHom (g.comp fmul) (hg.comp hfmul))

/-- Transfer the prime-power cardinality of a finite additive quotient across
an injective additive map. -/
theorem exists_card_eq_prime_power_of_injective_addMonoidHom
    {p : ℕ} {A B : Type*} [Fact p.Prime]
    [AddGroup A] [AddGroup B] [Finite A]
    (f : A →+ B) (hf : Function.Injective f)
    (hB : IsPGroup p (Multiplicative B)) :
    ∃ a : ℕ, Nat.card A = p ^ a := by
  let fmul : Multiplicative A →* Multiplicative B :=
    AddMonoidHom.toMultiplicative f
  have hfmul : Function.Injective fmul := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    apply hf
    simpa [fmul] using congrArg Multiplicative.toAdd hxy
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hB.of_injective fmul hfmul)
  exact ⟨a, (Nat.card_congr Multiplicative.ofAdd).trans ha⟩

/-- A finite free submodule together with its rank. -/
structure FiniteFreeSubmoduleData
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (d : ℕ) where
  /-- The submodule `N` is finitely generated over `R`. -/
  moduleFinite : Module.Finite R N
  /-- The submodule `N` is free over `R`. -/
  moduleFree : Module.Free R N
  /-- The submodule `N` has `R`-finrank `d`. -/
  finrank : Module.finrank R N = d

/-- The deep logarithmic lattice, viewed inside `U¹`, is finite free of the
field degree. -/
theorem mixed_principalUnitSuccKernelData
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let p := F.residueCharacteristic
    let R := ℤ_[p]
    let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
    letI : MixedQPadicContext F := mixedQPadicContext F
    letI : Module R M :=
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
    let d := Module.finrank ℚ_[p] K
    FiniteFreeSubmoduleData R M
      (F.principalUnitSuccPadicSubmodule n) d := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  let : MixedQPadicContext F := mixedQPadicContext F
  let : Module R M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
  let d : ℕ := Module.finrank ℚ_[p] K
  let : Algebra R F.toCompleteDVF.valuationSubring :=
    F.padicIntValuationSubringAlgebra
  have hlevelSucc :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          ((F.residueCharacteristic : ℚ) - 1) < ((n + 1 : ℕ) : ℚ) :=
    lt_trans hlevel (by exact_mod_cast Nat.lt_succ_self n)
  let hr : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  let deep := Additive
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) (n + 1))
  let : Module R deep := F.higherPrincipalUnitPadicModule hr
  let : Module.Finite R deep :=
    mixed_deepPrincipalUnit_moduleFinite
      v hv (n + 1) hlevelSucc
  let eDeep : deep ≃ₗ[R] (Fin d → R) :=
    mixed_deepPrincipalUnitLinearEquivPi
      v hv (n + 1) hlevelSucc
  let higher := F.principalUnitSuccPadicSubmodule n
  let eHigher : deep ≃ₗ[R] higher :=
    F.higherPrincipalUnitLinearEquivPadicSubmodule hr
  let hHigherFinite : Module.Finite R higher :=
    F.higherPrincipalUnitPadicSubmodule_moduleFinite hr inferInstance
  let : Module.Free R deep := Module.Free.of_equiv eDeep.symm
  let hHigherFree : Module.Free R higher := Module.Free.of_equiv eHigher
  have hrankDeep : Module.finrank R deep = d := by
    simpa [d] using eDeep.finrank_eq
  have hrankHigher : Module.finrank R higher = d := by
    calc
      Module.finrank R higher = Module.finrank R deep := eHigher.finrank_eq.symm
      _ = d := hrankDeep
  exact
    { moduleFinite := hHigherFinite
      moduleFree := hHigherFree
      finrank := hrankHigher }

/-- The finite quotient map in the mixed-characteristic field-unit structure theorem, with the deep logarithmic
lattice identified as its finite free kernel. -/
noncomputable def mixed_firstPrincipalUnitFiniteQuotientSetup
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let p := F.residueCharacteristic
    let R := ℤ_[p]
    let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
    letI : MixedQPadicContext F := mixedQPadicContext F
    letI : Module R M :=
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
    let d := Module.finrank ℚ_[p] K
    let q :=
      CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
        F.toCompleteDVF n
    letI : Module R q :=
      CompleteDVF.higherPrincipalUnitGroup.discretePrincipalUnitQuotientPadicModule F n
    FiniteQuotientSetup R M q d := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  letI : MixedQPadicContext F := mixedQPadicContext F
  letI : Module R M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
  let d : ℕ := Module.finrank ℚ_[p] K
  let higher := F.principalUnitSuccPadicSubmodule n
  let kernelData := mixed_principalUnitSuccKernelData
    v hv n hlevel
  let q :=
    CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
      F.toCompleteDVF n
  letI : Module R q :=
    CompleteDVF.higherPrincipalUnitGroup.discretePrincipalUnitQuotientPadicModule F n
  letI : Finite q := inferInstance
  letI : Module.Finite R q := Module.Finite.of_finite
  let projection : M →ₗ[R] q := F.principalUnitQuotientProjectionLinear n
  let U := LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration
    F.toCompleteDVF
  let quotientKernel := (U.principalUnitSubgroup (n + 1)).subgroupOf
    (U.principalUnitSubgroup 1)
  have hsur : Function.Surjective projection := by
    intro y
    obtain ⟨x, hx⟩ :=
      QuotientGroup.mk'_surjective quotientKernel (Additive.toMul y.val)
    refine ⟨Additive.ofMul x, ?_⟩
    apply (CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient.addEquiv
      F.toCompleteDVF n).injective
    apply Additive.toMul.injective
    exact hx
  let N := LinearMap.ker projection
  have hN : N = higher :=
    F.principalUnitQuotientProjectionLinear_ker n
  letI hNFinite : Module.Finite R N := by
    rw [hN]
    exact kernelData.moduleFinite
  letI hNFree : Module.Free R N := by
    rw [hN]
    exact kernelData.moduleFree
  have hrankN : Module.finrank R N = d := by
    rw [hN]
    exact kernelData.finrank
  have hqTorsion : Module.IsTorsion R q := by
    intro x
    exact F.discretePrincipalUnitQuotient_moduleIsTorsion n (x := x)
  exact
    { projection := projection
      projection_surjective := hsur
      kernelFinite := hNFinite
      kernelFree := hNFree
      kernelFinrank := hrankN
      quotientTorsion := hqTorsion }

/-- Algebraic data for the first principal units in the mixed-characteristic field-unit structure theorem.
The deep logarithmic lattice supplies the free kernel; the finite-level
principal-unit quotient detects all torsion. -/
noncomputable def chosenMixed_firstPrincipalUnitAlgebraicData
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let p := F.residueCharacteristic
    let R := ℤ_[p]
    let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
    letI : MixedQPadicContext F := mixedQPadicContext F
    letI : Module R M :=
      CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
    let d := Module.finrank ℚ_[p] K
    FirstPrincipalUnitAlgebraicData R M p d := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  letI : MixedQPadicContext F := mixedQPadicContext F
  letI : Module R M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicModule F
  let d : ℕ := Module.finrank ℚ_[p] K
  let q :=
    CompleteDVF.higherPrincipalUnitGroup.DiscretePrincipalUnitQuotient
      F.toCompleteDVF n
  letI : Module R q :=
    CompleteDVF.higherPrincipalUnitGroup.discretePrincipalUnitQuotientPadicModule F n
  letI : Finite q := inferInstance
  letI : Module.Finite R q := Module.Finite.of_finite
  let setup :=
    mixed_firstPrincipalUnitFiniteQuotientSetup
      v hv n hlevel
  let exactData : FiniteRankTorsionData R M q d :=
    finite_rank_torsion_data_of_setup d setup
  letI : Module.Finite R M := exactData.moduleFinite
  let T := Submodule.torsion R M
  letI hTAddCommGroup : AddCommGroup T := Submodule.addCommGroup T
  letI hTAddGroup : AddGroup T := hTAddCommGroup.toAddGroup
  letI hTModule : Module R T := Submodule.module T
  letI : Finite T := exactData.finiteTorsion
  letI hqAddGroup : AddGroup q := inferInstance
  let U1 := LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1
  let valuationUnitsToFieldUnits :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F.toCompleteDVF
  let principalToField : U1 →* K :=
    (Units.coeHom K).comp
      (valuationUnitsToFieldUnits.comp U1.subtype)
  have hvaluationUnitsToFieldUnits :
      Function.Injective valuationUnitsToFieldUnits := by
    intro x y hxy
    apply Units.ext
    apply Subtype.ext
    have hxy' := congrArg (fun z : Kˣ => (z : K)) hxy
    simpa [valuationUnitsToFieldUnits] using hxy'
  have hprincipalToField : Function.Injective principalToField := by
    exact Units.val_injective.comp
      (hvaluationUnitsToFieldUnits.comp Subtype.val_injective)
  have hcyclic : IsAddCyclic T :=
    isAddCyclic_of_injective_multiplicative_map
      T.subtype.toAddMonoidHom principalToField
      T.subtype_injective hprincipalToField
  let tproj : T →ₗ[R] q := exactData.torsionProjection
  have hqP : IsPGroup p (Multiplicative q) :=
    F.discretePrincipalUnitQuotient_isPGroup n
  let hcardExists :=
    exists_card_eq_prime_power_of_injective_addMonoidHom
      tproj.toAddMonoidHom exactData.torsionProjection_injective hqP
  let a : ℕ := Classical.choose hcardExists
  have hcard : Nat.card T = p ^ a :=
    Classical.choose_spec hcardExists
  refine
    { a := a
      moduleFinite := exactData.moduleFinite
      finiteTorsion := exactData.finiteTorsion
      cyclicTorsion := hcyclic
      cardTorsion := hcard
      finrankFree := exactData.finrankFree }

/-- The mixed-characteristic field-unit structure theorem, principal-unit factor in its literal algebraic and
topological form.  The finite torsion is a cyclic `p`-group and the free
factor has rank `[K : Q_p]`. -/
noncomputable def mixed_firstPrincipalUnitStructure
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let R := ℤ_[p]
  let M := Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d : ℕ := Module.finrank ℚ_[p] K
  let T := Submodule.torsion R M
  letI : AddCommGroup T := Submodule.addCommGroup T
  letI : Module R T := Submodule.module T
  let data :=
    chosenMixed_firstPrincipalUnitAlgebraicData
      v hv n hlevel
  letI : Module.Finite R M := data.moduleFinite
  letI : Finite T := data.finiteTorsion
  letI : ContinuousAdd M :=
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicContinuousAddOfWithZeroValuation v
  letI : ContinuousSMul R M :=
    continuousSMul_padicInt_firstPrincipalUnit_ofWithZeroValuation v
  letI : CompactSpace M := Module.Finite.compactSpace R M
  letI : T2Space M :=
    T2Space.of_injective_continuous Additive.toMul.injective continuous_toMul
  let eAdd :=
    CompleteDVF.higherPrincipalUnitGroup.chosenPadicModuleContinuousAddEquivZModProdFinPi
      p M data.a d data.cyclicTorsion data.cardTorsion data.finrankFree
  exact ⟨data.a, continuousMulEquivOfAdditiveTarget eAdd⟩

/-- The mixed-characteristic field-unit structure theorem, principal-unit factor with the logarithmic depth
chosen internally.  Thus the statement retains only the hypotheses attached
to the local field and a normalized valuation. -/
noncomputable def chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1 := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := exists_nat_gt
    ((ramificationIndexOfWithZeroValuation v : ℚ) /
      ((F.residueCharacteristic : ℚ) - 1))
  let n : ℕ := Classical.choose hex
  have hn := Classical.choose_spec hex
  exact mixed_firstPrincipalUnitStructure
    v hv n (by simpa [F] using hn)

end LocalField
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitStructure
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Topological structure of local-field units

This file assembles the valuation, Teichmuller, and principal-unit factors in
the canonical factor order.  All topologies are the ones carried directly by
the given `WithZero (Multiplicative ℤ)`-valued valuation.
-/

noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

variable {K : Type u} [Field K]

/-- The local-field structure theory, the mixed-characteristic field-unit structure theorem.  In mixed characteristic the
first principal units are a finite cyclic `p`-group times
`[K : ℚ_p]` copies of `ℤ_p`; adjoining the valuation and Teichmuller factors
gives the displayed topological decomposition of `Kˣ` in the canonical factor order. -/
noncomputable def chosenFieldUnitsStructure_mixedCharacteristic
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Σ a : ℕ,
      Multiplicative ℤ ×
          (Multiplicative (ZMod (Nat.card F.residueField - 1)) ×
            Multiplicative
      (ZMod (F.residueCharacteristic ^ a) ×
                (Fin d → ℤ_[F.residueCharacteristic]))) ≃ₜ* Kˣ := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  let hex :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π := Classical.choose hex
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hex
  have hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  exact ⟨a,
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitsContinuousMulEquivUniformizerRootsPrincipalUnitsOfWithZeroValuation
      v hπ
      (Multiplicative
        (ZMod (F.residueCharacteristic ^ a) ×
          (Fin d → ℤ_[F.residueCharacteristic]))) e⟩

/-- The exact principal-unit factor in the equal-characteristic field-unit structure theorem, reindexed from
the prime-to-`p` degrees and residue-basis coordinates by `ℕ`. -/
noncomputable def chosenFirstPrincipalUnitStructure_equalCharacteristic
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative (ℕ → ℤ_[F.residueCharacteristic]) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF 1 := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete
      (Valued.v : _root_.Valuation K
        (WithZero (Multiplicative ℤ))) := by
    change ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v
    infer_instance
  let E :=
    (CompleteDVF.higherPrincipalUnitGroup.iwasawaGlobalAdicPrincipalUnitsContinuousAddEquiv
      F hπ).trans
      (CompleteDVF.higherPrincipalUnitGroup.adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation
        v)
  let I := iwasawaPadicIntProductContinuousAddEquivNat
    F.residueCharacteristic
    (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F)
    F.residueCharacteristic_prime.pos
    Module.finrank_pos
  let eAdd : (ℕ → ℤ_[F.residueCharacteristic]) ≃ₜ+
      Additive
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF 1) :=
    I.symm.trans E
  exact LocalFieldTheory.DiscreteValuationField.continuousMulEquivOfAdditiveTarget eAdd

/-- The local-field structure theory, the equal-characteristic field-unit structure theorem.  In equal characteristic the
Iwasawa generators identify the first principal units with a countable
product of `ℤ_p`; adjoining the valuation and Teichmuller factors gives the
canonical topological decomposition of `Kˣ`. -/
noncomputable def chosenFieldUnitsStructure_equalCharacteristic
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative ℤ ×
        (Multiplicative (ZMod (Nat.card F.residueField - 1)) ×
          Multiplicative (ℕ → ℤ_[F.residueCharacteristic])) ≃ₜ* Kˣ := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let ePrincipal :=
    chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitsContinuousMulEquivUniformizerRootsPrincipalUnitsOfWithZeroValuation
      v hπ (Multiplicative (ℕ → ℤ_[F.residueCharacteristic])) ePrincipal

end LocalField
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.UnitDecomposition
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Unit decomposition of the p-adic integers

This file constructs the reusable topological decomposition of
`ℤ_[p]ˣ` into its finite factor and its principal `p`-adic factor.
-/

open scoped Topology

noncomputable section

namespace LocalFieldTheory
namespace Padic

open scoped WithZero
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

theorem padicDVRValuation_surjective
    (p : ℕ) [Fact p.Prime] :
    Function.Surjective (padicDVRValuation p) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  let π :=
    valuation_exists_uniformizer ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) |>.choose
  have hπ :
      padicDVRValuation p π =
        WithZero.exp (-1 : ℤ) :=
    valuation_exists_uniformizer ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) |>.choose_spec
  refine ⟨π ^ (- WithZero.log y), ?_⟩
  rw [map_zpow₀ (padicDVRValuation p) π (- WithZero.log y)]
  rw [hπ]
  rw [← WithZero.exp_zsmul]
  simpa using WithZero.exp_log hy

local instance padicDVRResidueFinite
    (p : ℕ) [Fact p.Prime] :
    Finite
      (IsLocalRing.ResidueField
        (padicDVRValuation p).valuationSubring) := by
  simpa [padicCompleteDVF] using
    padicCompleteDVF_residueField_finite p

/-- The residue field of the valuation-theoretic presentation of `ℚ_[p]`
is canonically `ZMod p`. -/
noncomputable def padicResidueEquivZMod
    (p : ℕ) [Fact p.Prime] :
    (LocalField.ofWithZeroValuation
      (padicDVRValuation p)).residueField ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv
      (padicIntEquivValuationSubring p)).symm.trans
    (padicIntResidueFieldEquivZMod p)

theorem padic_residueCharacteristic_eq
    (p : ℕ) [Fact p.Prime] :
    (LocalField.ofWithZeroValuation
      (padicDVRValuation p)).residueCharacteristic = p := by
  let F :=
    LocalField.ofWithZeroValuation
      (padicDVRValuation p)
  let e : F.residueField ≃+* ZMod p :=
    padicResidueEquivZMod p
  have : CharP F.residueField p := by
    constructor
    intro n
    rw [← e.injective.eq_iff, map_natCast, map_zero]
    exact CharP.cast_eq_zero_iff (ZMod p) p n
  exact ringChar.eq F.residueField p

theorem padicDVRValued_uniformSpace_eq_standard
    (p : ℕ) [Fact p.Prime] :
    (Valued.mk' (padicDVRValuation p)).toUniformSpace =
      (inferInstance : UniformSpace ℚ_[p]) := by
  let v := padicDVRValuation p
  let standard : Valued ℚ_[p] NNReal :=
    NormedField.toValued
  let w : Valuation ℚ_[p] NNReal := standard.v
  have hvw : v.IsEquiv w := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    change v x ≤ 1 ↔ ‖x‖₊ ≤ 1
    rw [LocalField.padicDVRValuation_le_one_iff_norm_le_one]
    change
      (↑‖x‖₊ : ℝ) ≤ (↑(1 : NNReal) : ℝ) ↔ ‖x‖₊ ≤ 1
    exact NNReal.coe_le_coe
  have hmk :
      (Valued.mk' v).toUniformSpace =
        (Valued.mk' w).toUniformSpace := by
    apply le_antisymm
    · rw [le_iff_uniformContinuous_id]
      simpa using hvw.symm.uniformContinuous
    · rw [le_iff_uniformContinuous_id]
      simpa using hvw.uniformContinuous
  have hstandard :
      standard.toUniformSpace =
        (Valued.mk' w).toUniformSpace :=
    (@Valued.toUniformSpace_eq ℚ_[p] _ NNReal _ standard).trans
      (@Valued.toUniformSpace_eq ℚ_[p] _ NNReal _
        (Valued.mk' w)).symm
  exact hmk.trans hstandard.symm

theorem padic_finrank_eq_one
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p] = 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  let : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  dsimp only
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨RingHom.injective _, ?_⟩
  let direct : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  let restricted : Valued ℚ_[p] F.mrangeValueGroup :=
    CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  have hrestricted :
      @IsUniformInducing
        ℚ_[F.residueCharacteristic] ℚ_[p]
        inferInstance restricted.toUniformSpace
        (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) := by
    let : Valued ℚ_[p] F.mrangeValueGroup := restricted
    change IsUniformInducing
      (fun x : ℚ_[F.residueCharacteristic] =>
        ((F.qpadicNumbersEquivQpadicClosureSubfield x :
          F.qpadicClosureSubfield) : ℚ_[p]))
    exact isUniformEmbedding_subtype_val.isUniformInducing.comp
      F.qpadicNumbersToQpadicClosureSubfield_isUniformInducing
  have huniform :
      direct.toUniformSpace = restricted.toUniformSpace := by
    change
      (Valued.mk' v).toUniformSpace =
        (CompleteDVF.mrangeRestrictValued
          (WithZeroValuationTopology.completeDVF v)).toUniformSpace
    exact WithZeroValuationTopology.valuedMk_uniformSpace_eq_mrangeRestrict v
  have hUR :
      (PseudoMetricSpace.toUniformSpace : UniformSpace ℚ_[p]) =
        restricted.toUniformSpace :=
    (padicDVRValued_uniformSpace_eq_standard p).symm.trans huniform
  have hclosed :
      @IsClosed ℚ_[p] restricted.toTopologicalSpace
        (Set.range
          (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p])) := by
    have hembedding :
        @IsUniformEmbedding
          ℚ_[F.residueCharacteristic] ℚ_[p]
          inferInstance restricted.toUniformSpace
          (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) :=
      ⟨hrestricted, RingHom.injective _⟩
    exact hembedding.isClosedEmbedding.isClosed_range
  have hratDense :
      @DenseRange ℚ_[p] restricted.toTopologicalSpace
        ℚ ((↑) : ℚ → ℚ_[p]) := by
    have htop :
        (PseudoMetricSpace.toUniformSpace :
          UniformSpace ℚ_[p]).toTopologicalSpace =
            restricted.toTopologicalSpace :=
      congrArg (fun U : UniformSpace ℚ_[p] => U.toTopologicalSpace) hUR
    let P := fun T : TopologicalSpace ℚ_[p] =>
      @DenseRange ℚ_[p] T ℚ ((↑) : ℚ → ℚ_[p])
    exact (congrArg P htop).mp (Padic.denseRange_ratCast p)
  have hdense :
      @DenseRange ℚ_[p] restricted.toTopologicalSpace
        ℚ_[F.residueCharacteristic]
        (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) := by
    apply DenseRange.of_comp
      (g := ((↑) : ℚ → ℚ_[F.residueCharacteristic]))
    have hcomp :
        (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) ∘
            ((↑) : ℚ → ℚ_[F.residueCharacteristic]) =
          ((↑) : ℚ → ℚ_[p]) := by
      funext q
      simpa only [Function.comp_apply] using
        (map_ratCast
          (algebraMap ℚ_[F.residueCharacteristic] ℚ_[p]) q)
    rw [hcomp]
    exact hratDense
  rw [← Set.range_eq_univ]
  exact hclosed.closure_eq.symm.trans hdense.closure_range

/-- After identifying the residue characteristic with `p` and the relative
degree with one, the free additive factor is canonically `ℤ_[p]`. -/
noncomputable def padicFreeContinuousAddEquivOfEq
    (p q d : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq : q = p) (hd : d = 1) :
    (Fin d → ℤ_[q]) ≃ₜ+ ℤ_[p] := by
  subst q
  subst d
  exact
    { AddEquiv.funUnique (Fin 1) ℤ_[p] with
      continuous_toFun := continuous_apply 0
      continuous_invFun := continuous_pi fun _ => continuous_id }

/-- The free additive factor in the mixed-characteristic structure theorem
for `ℚ_[p]` is continuously equivalent to `ℤ_[p]`. -/
noncomputable def padicFreeContinuousAddEquiv
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    (Fin d → ℤ_[F.residueCharacteristic]) ≃ₜ+ ℤ_[p] := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let q := F.residueCharacteristic
  let d := Module.finrank ℚ_[q] ℚ_[p]
  change (Fin d → ℤ_[q]) ≃ₜ+ ℤ_[p]
  have hq : q = p := by
    simpa [q, F, v] using padic_residueCharacteristic_eq p
  have hd : d = 1 := by
    simpa [d, F, v] using padic_finrank_eq_one p
  exact padicFreeContinuousAddEquivOfEq p q d hq hd

theorem padicIntEquivValuationSubring_coe
    (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    ((padicIntEquivValuationSubring p z :
      (padicDVRValuation p).valuationSubring) : ℚ_[p]) =
        (z : ℚ_[p]) := by
  rfl

theorem padicIntEquivValuationSubring_symm_coe
    (p : ℕ) [Fact p.Prime]
    (z : (padicDVRValuation p).valuationSubring) :
    (((padicIntEquivValuationSubring p).symm z : ℤ_[p]) : ℚ_[p]) =
      (z : ℚ_[p]) := by
  calc
    (((padicIntEquivValuationSubring p).symm z : ℤ_[p]) : ℚ_[p]) =
        ((padicIntEquivValuationSubring p
          ((padicIntEquivValuationSubring p).symm z) :
            (padicDVRValuation p).valuationSubring) : ℚ_[p]) := by
      symm
      exact padicIntEquivValuationSubring_coe p _
    _ = (z : ℚ_[p]) := by
      rw [RingEquiv.apply_symm_apply]

/-- The standard `p`-adic integers and the valuation subring of `ℚ_[p]`
are continuously multiplicatively equivalent. -/
noncomputable def padicIntValuationSubringContinuousMulEquiv
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    ℤ_[p] ≃ₜ* v.valuationSubring := by
  let v := padicDVRValuation p
  let e := padicIntEquivValuationSubring p
  exact
    { e.toMulEquiv with
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact isometry_subtype_coe.continuous.congr fun z =>
          padicIntEquivValuationSubring_coe p z
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact isometry_subtype_coe.continuous.congr fun z =>
          (padicIntEquivValuationSubring_symm_coe p z).symm }

/-- Multiplicative tagging turns a continuous additive equivalence into a
continuous multiplicative equivalence. -/
noncomputable def continuousMultiplicativeEquivOfAddEquiv
    {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ+ B) :
    Multiplicative A ≃ₜ* Multiplicative B :=
  { e.toAddEquiv.toMultiplicative with
    continuous_toFun := e.continuous_toFun
    continuous_invFun := e.continuous_invFun }

/-- Multiplicative tagging commutes continuously with binary products. -/
noncomputable def prodMultiplicativeContinuousMulEquiv
    (A B : Type*) [AddZeroClass A] [AddZeroClass B]
    [TopologicalSpace A] [TopologicalSpace B] :
    Multiplicative (A × B) ≃ₜ*
      Multiplicative A × Multiplicative B :=
  { MulEquiv.prodMultiplicative A B with
    continuous_toFun := continuous_fst.prodMk continuous_snd
    continuous_invFun := continuous_fst.prodMk continuous_snd }

/-- The product of two continuous multiplicative equivalences. -/
noncomputable def continuousMulEquivProdCongr
    {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    [MulOneClass A] [MulOneClass B] [MulOneClass C] [MulOneClass D]
    (e : A ≃ₜ* B) (f : C ≃ₜ* D) :
    A × C ≃ₜ* B × D :=
  { MulEquiv.prodCongr e.toMulEquiv f.toMulEquiv with
    continuous_toFun :=
      (e.continuous_toFun.comp continuous_fst).prodMk
        (f.continuous_toFun.comp continuous_snd)
    continuous_invFun :=
      (e.continuous_invFun.comp continuous_fst).prodMk
        (f.continuous_invFun.comp continuous_snd) }

/-- Continuous multiplicative reassociation of a triple product. -/
noncomputable def continuousMulEquivProdAssoc
    (A B C : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [MulOneClass A] [MulOneClass B] [MulOneClass C] :
    (A × B) × C ≃ₜ* A × (B × C) :=
  { MulEquiv.prodAssoc with
    continuous_toFun :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    continuous_invFun :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd) }

/-- The topology on the first principal-unit group induced directly from
the valuation topology on `ℚ_[p]`. -/
@[implicit_reducible]
noncomputable def padicPrincipalUnitDirectTopology
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    TopologicalSpace
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1) := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  exact inferInstance

/-- The standard topology on the first principal-unit group of `ℚ_[p]`. -/
@[implicit_reducible]
noncomputable def padicPrincipalUnitStandardTopology
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    TopologicalSpace
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1) := by
  exact inferInstance

/-- The directly induced valuation topology agrees with the standard topology
on the first principal-unit group of `ℚ_[p]`. -/
theorem padicPrincipalUnitDirectTopology_eq_standard
    (p : ℕ) [Fact p.Prime] :
    padicPrincipalUnitDirectTopology p =
      padicPrincipalUnitStandardTopology p := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  let U := CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let liftTopology := fun T : TopologicalSpace ℚ_[p] => by
    letI : TopologicalSpace ℚ_[p] := T
    exact (inferInstance : TopologicalSpace U)
  unfold padicPrincipalUnitDirectTopology
    padicPrincipalUnitStandardTopology
  change
    liftTopology (Valued.mk' v).toTopologicalSpace =
      liftTopology PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  exact congrArg liftTopology
    (congrArg (fun U : UniformSpace ℚ_[p] => U.toTopologicalSpace)
      (padicDVRValued_uniformSpace_eq_standard p))

/-- The mixed-characteristic structure data for the first principal units,
using the valuation-induced topology directly. -/
noncomputable def padicPrincipalDataDirect
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
      Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  exact LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
    v (padicDVRValuation_surjective p)

/-- The multiplicative equivalence underlying the first-principal-unit
structure data for `ℚ_[p]`. -/
noncomputable def padicPrincipalMulData
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃*
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  exact ⟨(padicPrincipalDataDirect p).1,
    (padicPrincipalDataDirect p).2.toMulEquiv⟩

/-- The first-principal-unit structure data transported to the standard
`p`-adic topology. -/
noncomputable def padicPrincipalData
    (p : ℕ) [Fact p.Prime] :
    let v := padicDVRValuation p
    let F := LocalField.ofWithZeroValuation v
    letI : LocalField.MixedWithZeroValuationContext v :=
      LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
    Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ*
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1 := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
  let U := CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let direct : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) :=
    Valued.mk' v
  letI : Valued ℚ_[p] (WithZero (Multiplicative ℤ)) := direct
  let raw :=
    LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v (padicDVRValuation_surjective p)
  let directTopology : TopologicalSpace U := inferInstance
  let standardTopology : TopologicalSpace U :=
    padicPrincipalUnitStandardTopology p
  have hdirect :
      directTopology = padicPrincipalUnitDirectTopology p := by
    unfold directTopology padicPrincipalUnitDirectTopology
    rfl
  have htop : directTopology = standardTopology :=
    hdirect.trans (padicPrincipalUnitDirectTopology_eq_standard p)
  let P : TopologicalSpace U → Type := fun T => by
    letI : TopologicalSpace U := T
    exact Σ a : ℕ,
      Multiplicative
          (ZMod (F.residueCharacteristic ^ a) ×
            (Fin d → ℤ_[F.residueCharacteristic])) ≃ₜ* U
  have hraw : P directTopology := raw
  have hstandard : P standardTopology :=
    (congrArg P htop).mp hraw
  exact hstandard

/-- The finite factor in the topological decomposition of `ℤ_pˣ`. -/
noncomputable abbrev padicUnitFiniteFactor
    (p : ℕ) [Fact p.Prime] : Type :=
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  Multiplicative
      (ZMod (Nat.card F.residueField - 1)) ×
    Multiplicative
      (ZMod
        (F.residueCharacteristic ^ (padicPrincipalData p).1))

/-- The standard topological decomposition
`ℤ_pˣ ≃ finite × ℤ_p` used in the local reciprocity calculation. -/
noncomputable def padicUnitDecomposition
    (p : ℕ) [Fact p.Prime] :
    padicUnitFiniteFactor p × Multiplicative ℤ_[p] ≃ₜ*
      ℤ_[p]ˣ := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  letI : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let d := Module.finrank ℚ_[F.residueCharacteristic] ℚ_[p]
  let a := (padicPrincipalData p).1
  let RootCyc :=
    Multiplicative
      (ZMod (Nat.card F.residueField - 1))
  let FinCyc :=
    Multiplicative (ZMod (F.residueCharacteristic ^ a))
  let Free :=
    Fin d → ℤ_[F.residueCharacteristic]
  let RootGroup :=
    CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup
      F.toCompleteDVF
  let U :=
    CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  change (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃ₜ*
    ℤ_[p]ˣ
  let rootsAlg : RootCyc ≃* RootGroup := by
    letI : Valued ℚ_[p]
        (MonoidHom.mrange
          F.toCompleteDVF.valuation.toMonoidWithZeroHom) :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
        F.toCompleteDVF
    exact
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityContinuousMulEquivZMod
        F.toCompleteDVF).toMulEquiv
  letI : Finite RootGroup :=
    Finite.of_equiv F.residueFieldˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits
        F.toCompleteDVF).symm.toEquiv
  letI : Finite RootCyc :=
    Finite.of_equiv RootGroup rootsAlg.symm.toEquiv
  letI : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _
      F.residueCharacteristic_prime.ne_zero⟩
  let roots : RootCyc ≃ₜ* RootGroup :=
    { rootsAlg with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let principalRaw : Multiplicative (ZMod
      (F.residueCharacteristic ^ a) × Free) ≃ₜ* U := by
    exact (padicPrincipalData p).2
  let principalSplit : FinCyc × Multiplicative Free ≃ₜ* U :=
    (prodMultiplicativeContinuousMulEquiv
      (ZMod (F.residueCharacteristic ^ a)) Free).symm.trans
        principalRaw
  let free :
      Multiplicative Free ≃ₜ* Multiplicative ℤ_[p] :=
    continuousMultiplicativeEquivOfAddEquiv
      (padicFreeContinuousAddEquiv p)
  let principal :
      FinCyc × Multiplicative ℤ_[p] ≃ₜ* U :=
    (continuousMulEquivProdCongr
      (ContinuousMulEquiv.refl FinCyc) free.symm).trans
        principalSplit
  let factors : (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃ₜ*
      RootGroup × U :=
    (continuousMulEquivProdAssoc
      RootCyc FinCyc (Multiplicative ℤ_[p])).trans
        (continuousMulEquivProdCongr roots principal)
  let unitsAlg : RootGroup × U ≃*
      F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F.toCompleteDVF
  let totalAlg :
      (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃*
        F.valuationSubringˣ :=
    factors.toMulEquiv.trans unitsAlg
  have hUnitsAlg : Continuous unitsAlg := by
    have hmul : Continuous (fun z : RootGroup × U =>
        (z.1 : F.valuationSubringˣ) *
          (z.2 : F.valuationSubringˣ)) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
    refine hmul.congr ?_
    intro z
    exact
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits_apply
        F.toCompleteDVF z).symm
  have hTotal : Continuous totalAlg :=
    hUnitsAlg.comp factors.continuous_toFun
  let total :
      (RootCyc × FinCyc) × Multiplicative ℤ_[p] ≃ₜ*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
      totalAlg hTotal
  let integral :
      ℤ_[p]ˣ ≃ₜ* F.valuationSubringˣ := by
    exact Units.mapContinuousMulEquiv
      (padicIntValuationSubringContinuousMulEquiv p)
  exact total.trans integral.symm

noncomputable instance padicUnitFiniteFactor_finite
    (p : ℕ) [Fact p.Prime] :
    Finite (padicUnitFiniteFactor p) := by
  let v := padicDVRValuation p
  let F := LocalField.ofWithZeroValuation v
  let : LocalField.MixedWithZeroValuationContext v :=
    LocalField.mixedWithZeroValuationContext v
  let a := (padicPrincipalData p).1
  change Finite
    (Multiplicative
        (ZMod (Nat.card F.residueField - 1)) ×
      Multiplicative
        (ZMod (F.residueCharacteristic ^ a)))
  let : NeZero (Nat.card F.residueField - 1) :=
    ⟨by
      have hcard : 1 < Nat.card F.residueField :=
        Finite.one_lt_card
      omega⟩
  let : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _ F.residueCharacteristic_prime.ne_zero⟩
  infer_instance

end Padic
end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Comparison of the chosen and canonical valuations on the p-adic field

The concrete local-field package on `ℚ_[p]` uses the DVR valuation obtained
from `ℤ_[p]`, whereas mathlib's nonarchimedean-local-field API uses
`ValuativeRel.valuation ℚ_[p]`.  This file proves that these are equivalent
valuations and makes the comparison usable when transporting valuation
extensions.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalFieldTheory
namespace DiscreteValuationField
namespace Examples
namespace Qp

universe u v

/-- The DVR valuation on `ℚ_[p]` obtained from `ℤ_[p]` is equivalent to the
canonical valuation attached to the p-adic valuative relation. -/
theorem padicDVRValuation_isEquiv_valuativeRelValuation
    (p : ℕ) [Fact p.Prime] :
    (padicDVRValuation p).IsEquiv
      (ValuativeRel.valuation ℚ_[p]) := by
  apply _root_.Valuation.isEquiv_of_val_le_one
  intro a
  have hcanonical :
      ValuativeRel.valuation ℚ_[p] a ≤ 1 ↔ ‖a‖ ≤ 1 := by
    simpa only [_root_.Valuation.mem_integer_iff] using
      LocalFieldTheory.Padic.integer_mem_iff_norm_le_one p a
  exact
    (LocalFieldTheory.DiscreteValuationField.LocalField.padicDVRValuation_le_one_iff_norm_le_one
      p a).trans
      hcanonical.symm

/-- The valuation selected by the concrete p-adic local-field package is
equivalent to mathlib's canonical valuation on `ℚ_[p]`. -/
theorem padicLocalField_valuation_isEquiv_valuativeRelValuation
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).toCompleteDVF.valuation.IsEquiv
      (ValuativeRel.valuation ℚ_[p]) := by
  change
    (padicDVRValuation p).IsEquiv
      (ValuativeRel.valuation ℚ_[p])
  exact padicDVRValuation_isEquiv_valuativeRelValuation p

/-- The chosen valuation in `padicLocalField p` is equivalent to the
canonical complete-DVF valuation supplied by the topology-first local-field
structure on `ℚ_[p]`. -/
theorem padicLocalField_valuation_isEquiv_localCompleteDVF
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).toCompleteDVF.valuation.IsEquiv
      (LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation := by
  rw [LocalFieldTheory.localCompleteDVF_valuation_eq]
  exact padicLocalField_valuation_isEquiv_valuativeRelValuation p

/-- Symmetric comparison, oriented for transporting canonical local-field
valuation extensions to the chosen p-adic DVR valuation. -/
theorem localCompleteDVF_valuation_isEquiv_padicLocalField
    (p : ℕ) [Fact p.Prime] :
    (LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation.IsEquiv
      (padicLocalField p).toCompleteDVF.valuation :=
  (padicLocalField_valuation_isEquiv_localCompleteDVF p).symm

/-- Any valuation extension of the canonical complete-DVF valuation on
`ℚ_[p]` is also an extension of the valuation selected by
`padicLocalField p`. -/
theorem padicLocalFieldValuation_hasExtension_of_localCompleteDVF
    (p : ℕ) [Fact p.Prime]
    {E : Type u} [Field E] [Algebra ℚ_[p] E]
    {Gamma : Type v} [LinearOrderedCommGroupWithZero Gamma]
    (wE : _root_.Valuation E Gamma)
    [(LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation.HasExtension wE] :
    (padicLocalField p).toCompleteDVF.valuation.HasExtension wE :=
  ValuationTheory.DiscreteValuationField.ValuedExtension.hasExtension_of_isEquiv_base
    (padicLocalField_valuation_isEquiv_localCompleteDVF p)

/-- Conversely, any valuation extension of the valuation selected by
`padicLocalField p` is also an extension of the canonical complete-DVF
valuation on `ℚ_[p]`. -/
theorem localCompleteDVFValuation_hasExtension_of_padicLocalField
    (p : ℕ) [Fact p.Prime]
    {E : Type u} [Field E] [Algebra ℚ_[p] E]
    {Gamma : Type v} [LinearOrderedCommGroupWithZero Gamma]
    (wE : _root_.Valuation E Gamma)
    [(padicLocalField p).toCompleteDVF.valuation.HasExtension wE] :
    (LocalFieldTheory.localCompleteDVF ℚ_[p]).valuation.HasExtension wE :=
  ValuationTheory.DiscreteValuationField.ValuedExtension.hasExtension_of_isEquiv_base
    (localCompleteDVF_valuation_isEquiv_padicLocalField p)

end Qp
end Examples
end DiscreteValuationField
end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormSubgroupFunctoriality
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Functoriality of finite-extension norm subgroups

The local existence proof repeatedly enlarges a finite extension and replaces
finite extensions by isomorphic realizations.  This file records the resulting
identities for unit norms and their images in the base field.
-/

noncomputable section

namespace LocalFieldTheory

open LocalFieldTheory

/-- Enlarging the top field in a finite tower can only shrink its norm
subgroup in the base field. -/
theorem normSubgroup_le_of_tower
    (K M L : Type) [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [FiniteDimensional M L] :
    localNormSubgroup K L ≤ localNormSubgroup K M := by
  rintro x ⟨y, rfl⟩
  refine ⟨normUnits M L y, ?_⟩
  exact normUnits_tower K M L y

/-- The norm on units is unchanged after replacing a finite extension by an
isomorphic realization. -/
theorem normUnits_algEquiv
    (K L M : Type) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (e : L ≃ₐ[K] M) (x : Lˣ) :
    normUnits K M (Units.mapEquiv e.toMulEquiv x) = normUnits K L x := by
  apply Units.ext
  exact Algebra.norm_eq_of_algEquiv e (x : L)

/-- Norm subgroups are unchanged after replacing an extension by an
isomorphic realization. -/
theorem normSubgroup_algEquiv
    (K L M : Type) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (e : L ≃ₐ[K] M) :
    localNormSubgroup K M = localNormSubgroup K L := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    let z : Lˣ := Units.mapEquiv e.symm.toMulEquiv y
    refine ⟨z, ?_⟩
    have hz : Units.mapEquiv e.toMulEquiv z = y := by
      exact (Units.mapEquiv e.toMulEquiv).apply_symm_apply y
    calc
      normUnits K L z =
          normUnits K M (Units.mapEquiv e.toMulEquiv z) :=
        (normUnits_algEquiv K L M e z).symm
      _ = normUnits K M y := congrArg (normUnits K M) hz
  · rintro ⟨x, rfl⟩
    refine ⟨Units.mapEquiv e.toMulEquiv x, ?_⟩
    exact normUnits_algEquiv K L M e x

/-- An algebra embedding of finite extensions reverses inclusion of their
norm subgroups. -/
theorem normSubgroup_le_of_algHom
    (K M D : Type) [Field K] [Field M] [Field D]
    [Algebra K M] [Algebra K D]
    [FiniteDimensional K M] [FiniteDimensional K D]
    (i : M →ₐ[K] D) :
    localNormSubgroup K D ≤ localNormSubgroup K M := by
  let : Algebra M D := i.toRingHom.toAlgebra
  let : IsScalarTower K M D := IsScalarTower.of_algebraMap_eq fun x => by
    exact (i.commutes x).symm
  let : FiniteDimensional M D := FiniteDimensional.right K M D
  exact normSubgroup_le_of_tower K M D

end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.ClosedAddSubgroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Closed additive subgroups of the p-adic integers

A nonzero closed additive subgroup of `ℤ_[p]` contains a nonzero principal
ideal.  Since every nonzero ideal of `ℤ_[p]` is generated by a power of `p`,
such a subgroup is open.
-/

open scoped Topology

namespace PadicInt

/-- A nonzero closed additive subgroup of the `p`-adic integers is open. -/
theorem addSubgroup_isOpen_of_isClosed_of_ne_bot
    (p : ℕ) [hp : Fact p.Prime]
    (H : AddSubgroup ℤ_[p])
    (hclosed : IsClosed (H : Set ℤ_[p]))
    (hne : H ≠ ⊥) :
    IsOpen (H : Set ℤ_[p]) := by
  obtain ⟨⟨x, hxH⟩, hx⟩ :=
    AddSubgroup.ne_bot_iff_exists_ne_zero.mp hne
  have hx0 : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hmul (a : ℤ_[p]) : x * a ∈ H := by
    refine PadicInt.denseRange_intCast.induction_on a ?_ ?_
    · change IsClosed ((fun y : ℤ_[p] ↦ x * y) ⁻¹' (H : Set ℤ_[p]))
      exact hclosed.preimage (continuous_const.mul continuous_id)
    · intro z
      simpa only [zsmul_eq_mul, mul_comm] using H.zsmul_mem hxH z
  have hspan_le :
      (Ideal.span ({x} : Set ℤ_[p])).toAddSubgroup ≤ H := by
    intro y hy
    change y ∈ Ideal.span ({x} : Set ℤ_[p]) at hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    exact hmul a
  have hspan_ne :
      (Ideal.span ({x} : Set ℤ_[p]) : Ideal ℤ_[p]) ≠ ⊥ := by
    intro hzero
    have hxmem :
        x ∈ (Ideal.span ({x} : Set ℤ_[p]) : Ideal ℤ_[p]) :=
      Ideal.subset_span (by simp)
    rw [hzero] at hxmem
    exact hx0 (by simpa using hxmem)
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p hspan_ne
  have hpow_open :
      IsOpen
        ((Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) :
            Ideal ℤ_[p]) :
          Set ℤ_[p]) := by
    have hset :
        ((Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) :
            Ideal ℤ_[p]) :
          Set ℤ_[p]) =
          Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
      ext y
      change y ∈
          (Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) :
            Ideal ℤ_[p]) ↔
        dist y 0 ≤ (p : ℝ) ^ (-n : ℤ)
      rw [dist_zero_right,
        PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [hset]
    exact IsUltrametricDist.isOpen_closedBall
      (0 : ℤ_[p]) (by
        apply zpow_ne_zero
        exact_mod_cast hp.out.ne_zero)
  have hspan_open :
      IsOpen
        ((Ideal.span ({x} : Set ℤ_[p]) : Ideal ℤ_[p]) :
          Set ℤ_[p]) := by
    rw [hn]
    exact hpow_open
  exact AddSubgroup.isOpen_mono hspan_le hspan_open

/-- Every additive coset of an open subgroup of the `p`-adic integers
contains the cast of a positive natural number.

The positive natural numbers are dense because they are the translate
by one of the dense image of `ℕ` in `ℤ_[p]`. -/
theorem exists_positive_natCast_sub_mem_of_isOpen_addSubgroup
    (p : ℕ) [Fact p.Prime]
    (H : AddSubgroup ℤ_[p])
    (hopen : IsOpen (H : Set ℤ_[p]))
    (z : ℤ_[p]) :
    ∃ n : ℕ, 0 < n ∧ z - (n : ℤ_[p]) ∈ H := by
  have htranslate :
      Function.Surjective (fun y : ℤ_[p] ↦ y + 1) := by
    intro y
    exact ⟨y - 1, sub_add_cancel y 1⟩
  have hdense :
      DenseRange (fun n : ℕ ↦ (n : ℤ_[p]) + 1) := by
    exact
      htranslate.denseRange.comp
        PadicInt.denseRange_natCast
        (continuous_id.add continuous_const)
  let U : Set ℤ_[p] := {y | z - y ∈ H}
  have hUopen : IsOpen U := by
    exact hopen.preimage (continuous_const.sub continuous_id)
  have hUne : U.Nonempty := by
    refine ⟨z, ?_⟩
    change z - z ∈ H
    simpa only [sub_self] using H.zero_mem
  obtain ⟨n, hn⟩ := hdense.exists_mem_open hUopen hUne
  refine ⟨n + 1, Nat.zero_lt_succ n, ?_⟩
  simpa only [U, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using hn

/-- A positive integral degree is nontrivial in the multiplicative
copy of the additive group of `ℤ_p`. -/
theorem multiplicative_positiveNatDegree_ne_one
    (p : ℕ) [Fact p.Prime]
    (n : ℕ) (hn : 0 < n) :
    (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n ≠ 1 := by
  intro h
  have h' := congrArg Multiplicative.toAdd h
  change n • (1 : ℤ_[p]) = 0 at h'
  have hn0 : (n : ℤ_[p]) = 0 := by
    simpa only [nsmul_one] using h'
  have : n = 0 := by
    exact_mod_cast hn0
  exact (Nat.ne_of_gt hn) this

end PadicInt

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.IntegralClosure
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The integral closure in the totally ramified cyclotomic extension

This file identifies `ℤ_[p][ζ]` with the actual integral closure and proves
that it is a discrete valuation ring.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open scoped Polynomial

universe u

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedIntegralClosureAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedIntegralClosureScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- the totally ramified cyclotomic theorem(iii): `ℤ_[p][ζ]` is the integral closure of `ℤ_[p]`
in `ℚ_[p](ζ)`.  Since the base is complete, the integral closure is the
unique valuation ring upstairs. -/
theorem padicCyclotomicTotallyRamified_isIntegralClosure_adjoin
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    IsIntegralClosure (Algebra.adjoin ℤ_[p] ({ζ} : Set L)) ℤ_[p] L := by
  let n := p ^ (k + 1)
  let : NeZero n := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let hcycl : IsCyclotomicExtension {n} ℚ_[p] L := by
    simpa [n] using padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  let : FiniteDimensional ℚ_[p] L :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ_[p] L
  let : Algebra.IsSeparable ℚ_[p] L := by infer_instance
  have hirr : Irreducible (cyclotomic n ℚ_[p]) := by
    simpa [n] using padicCyclotomicPolynomial_irreducible_prime_pow_succ p k
  have hintζ : IsIntegral ℤ_[p] ζ :=
    padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt ζ hζ
  have hintα : IsIntegral ℤ_[p] (ζ - 1) := hintζ.sub isIntegral_one
  let Bζ := hζ.powerBasis ℚ_[p]
  let Bα := hζ.subOnePowerBasis ℚ_[p]
  have hintBζ : IsIntegral ℤ_[p] Bζ.gen := by
    simpa [Bζ] using hintζ
  have hintBα : IsIntegral ℤ_[p] Bα.gen := by
    simpa [Bα] using hintα
  have hadjoin :
      Algebra.adjoin ℤ_[p] ({ζ} : Set L) =
        Algebra.adjoin ℤ_[p] ({ζ - 1} : Set L) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      simpa using Subalgebra.add_mem _
        (Algebra.self_mem_adjoin_singleton ℤ_[p] (ζ - 1))
        (Subalgebra.one_mem _)
    · apply Algebra.adjoin_le
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact Subalgebra.sub_mem _
        (Algebra.self_mem_adjoin_singleton ℤ_[p] ζ)
        (Subalgebra.one_mem _)
  refine ⟨Subtype.val_injective, @fun x => ⟨fun hx => ⟨⟨x, ?_⟩, rfl⟩, ?_⟩⟩
  swap
  · rintro ⟨y, rfl⟩
    exact
      IsIntegral.algebraMap
        ((le_integralClosure_iff_isIntegral.1
          (adjoin_le_integralClosure hintζ)).isIntegral _)
  have H := Algebra.discr_mul_isIntegral_mem_adjoin ℚ_[p] hintBζ hx
  obtain ⟨u, r, hu⟩ :=
    IsCyclotomicExtension.discr_prime_pow_eq_unit_mul_pow hζ hirr
  rw [hu] at H
  let uZ : ℤ_[p]ˣ := Units.map (algebraMap ℤ ℤ_[p]) u
  replace H := Subalgebra.smul_mem _ H (↑(uZ⁻¹) : ℤ_[p])
  have huZ : algebraMap ℤ_[p] ℚ_[p] (uZ : ℤ_[p]) = (u : ℚ_[p]) := by
    simp [uZ]
  have huZL : algebraMap ℤ_[p] L (uZ : ℤ_[p]) =
      algebraMap ℚ_[p] L (u : ℚ_[p]) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L, huZ]
  have Hζ : (↑(uZ⁻¹) : ℤ_[p]) •
      (((uZ : ℤ_[p]) * (p : ℤ_[p]) ^ r) • x) ∈
      Algebra.adjoin ℤ_[p] ({ζ} : Set L) := by
    simpa [Bζ, Algebra.smul_def, IsScalarTower.algebraMap_apply, huZ, huZL,
      map_mul, map_pow] using H
  have Hpow : (p : ℤ_[p]) ^ r • x ∈
      Algebra.adjoin ℤ_[p] ({Bα.gen} : Set L) := by
    rw [hadjoin] at Hζ
    simpa [Bα, ← mul_smul, mul_assoc] using Hζ
  have hmin :
      (minpoly ℤ_[p] Bα.gen).IsEisensteinAt
        (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])) := by
    rw [show Bα.gen = ζ - 1 by simp [Bα],
      padicCyclotomicTotallyRamified_minpoly_sub_one_padicInt ζ hζ hgen]
    exact padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_isEisensteinAt p k
  have hxα : x ∈ Algebra.adjoin ℤ_[p] ({Bα.gen} : Set L) :=
    mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
      (n := r) PadicInt.prime_p hintBα hx Hpow hmin
  rw [show Algebra.adjoin ℤ_[p] ({Bα.gen} : Set L) =
      Algebra.adjoin ℤ_[p] ({ζ} : Set L) by simpa [Bα] using hadjoin.symm] at hxα
  exact hxα

/-- Literal ring-of-integers equality in the totally ramified cyclotomic theorem(iii). -/
theorem padicCyclotomicTotallyRamified_integralClosure_eq_adjoin
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    integralClosure ℤ_[p] L = Algebra.adjoin ℤ_[p] ({ζ} : Set L) := by
  let hIC := padicCyclotomicTotallyRamified_isIntegralClosure_adjoin ζ hζ hgen
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := hIC.isIntegral_iff.mp hx
    rw [← hy]
    exact y.2
  · exact adjoin_le_integralClosure
      (padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt ζ hζ)

/-- The explicit ring `ℤ_[p][ζ]` is a DVR.  This transports the standard
finite-integral-closure theorem across the concrete equivalence between
`ℤ_[p]` and the valuation subring of `ℚ_[p]`. -/
theorem padicCyclotomicTotallyRamified_adjoin_isDiscreteValuationRing
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    IsDiscreteValuationRing (Algebra.adjoin ℤ_[p] ({ζ} : Set L)) := by
  let n := p ^ (k + 1)
  let : NeZero n := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {n} ℚ_[p] L := by
    simpa [n] using padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  let : FiniteDimensional ℚ_[p] L :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ_[p] L
  let : Algebra.IsSeparable ℚ_[p] L := by infer_instance
  let base := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let V := base.valuationSubring
  let : Algebra V L :=
    ((algebraMap ℚ_[p] L).comp (algebraMap V ℚ_[p])).toAlgebra
  let : IsScalarTower V ℚ_[p] L := IsScalarTower.of_algebraMap_eq' rfl
  let e : ℤ_[p] ≃+* V :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p
  have he : (algebraMap V L).comp e.toRingHom = algebraMap ℤ_[p] L := by
    ext z
    rfl
  let eIC : integralClosure ℤ_[p] L ≃+* integralClosure V L :=
    { toFun := fun z => ⟨z.1, (e.isIntegral_iff he z.1).mp z.2⟩
      invFun := fun z => ⟨z.1, (e.isIntegral_iff he z.1).mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let : IsDiscreteValuationRing (integralClosure V L) :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.integralClosure_isDiscreteValuationRing_of_finite_separable
      base
  let : IsDiscreteValuationRing (integralClosure ℤ_[p] L) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eIC.symm
  let eA : integralClosure ℤ_[p] L ≃+*
      Algebra.adjoin ℤ_[p] ({ζ} : Set L) :=
    (Subalgebra.equivOfEq _ _
      (padicCyclotomicTotallyRamified_integralClosure_eq_adjoin ζ hζ hgen)).toRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eA

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.PrimeElement
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# A prime element for the totally ramified cyclotomic extension

This file proves directly from its norm that `1 - ζ` is prime in the explicit DVR `ℤ_[p][ζ]`.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open scoped Polynomial

universe u

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedPrimeElementAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedPrimeElementScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The element `1 - ζ`, viewed in the explicit integer ring `ℤ_[p][ζ]`. -/
def padicCyclotomicTotallyRamifiedOneSubPrimitiveRootInteger (ζ : L) :
    Algebra.adjoin ℤ_[p] ({ζ} : Set L) :=
  ⟨1 - ζ, Subalgebra.sub_mem _ (Subalgebra.one_mem _)
    (Algebra.self_mem_adjoin_singleton ℤ_[p] ζ)⟩

/-- the totally ramified cyclotomic theorem(iv): `1 - ζ` is a prime element of `ℤ_[p][ζ]`. -/
theorem padicCyclotomicTotallyRamified_one_sub_primitiveRoot_prime
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Prime (padicCyclotomicTotallyRamifiedOneSubPrimitiveRootInteger (p := p) ζ) := by
  let α : L := ζ - 1
  have hintα : IsIntegral ℤ_[p] α := by
    exact (padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt ζ hζ).sub isIntegral_one
  let Aζ := Algebra.adjoin ℤ_[p] ({ζ} : Set L)
  let A := Algebra.adjoin ℤ_[p] ({α} : Set L)
  let : Module.IsTorsionFree ℤ_[p] L :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] L
  let B : PowerBasis ℤ_[p] A := Algebra.adjoin.powerBasis' hintα
  let : Module.Finite ℤ_[p] A := B.finite
  let : Module.Free ℤ_[p] A := Module.Free.of_basis B.basis
  have hadjoin : Aζ = A := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      change ζ ∈ A
      simpa [α] using Subalgebra.add_mem _
        (Algebra.self_mem_adjoin_singleton ℤ_[p] α)
        (Subalgebra.one_mem _)
    · apply Algebra.adjoin_le
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      change α ∈ Aζ
      exact Subalgebra.sub_mem _
        (Algebra.self_mem_adjoin_singleton ℤ_[p] ζ)
        (Subalgebra.one_mem _)
  let : IsDiscreteValuationRing Aζ := by
    simpa [Aζ] using
      padicCyclotomicTotallyRamified_adjoin_isDiscreteValuationRing ζ hζ hgen
  let e : Aζ ≃+* A := (Subalgebra.equivOfEq Aζ A hadjoin).toRingEquiv
  let : IsDiscreteValuationRing A :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have hmin : minpoly ℤ_[p] α =
      padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k := by
    simpa [α] using padicCyclotomicTotallyRamified_minpoly_sub_one_padicInt ζ hζ hgen
  have hnorm : Algebra.norm ℤ_[p] B.gen =
      (-1) ^ B.dim * (p : ℤ_[p]) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      ← Algebra.adjoin.powerBasis'_minpoly_gen hintα, hmin,
      coeff_zero_eq_eval_zero]
    simp [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, eval_comp]
  have hirrNorm : Irreducible (Algebra.norm ℤ_[p] B.gen) := by
    rw [hnorm]
    have ha : Associated
        (((-1 : ℤ_[p]) ^ B.dim) * (p : ℤ_[p])) (p : ℤ_[p]) :=
      associated_unit_mul_left _ _ (isUnit_neg_one.pow _)
    exact ha.symm.irreducible PadicInt.irreducible_p
  let : IsLocalHom (Algebra.norm ℤ_[p] : A →* ℤ_[p]) :=
    ⟨fun y hy => (padicCyclotomicTotallyRamified_norm_isUnit_iff y).mp hy⟩
  have hirrGen : Irreducible B.gen := hirrNorm.of_map
  have hirrNegGen : Irreducible (-B.gen) := by
    have ha : Associated (-B.gen) B.gen :=
      (Associated.refl B.gen).neg_left
    exact ha.symm.irreducible hirrGen
  have hprimeNegGen : Prime (-B.gen) := hirrNegGen.prime
  apply (MulEquiv.prime_iff e).mp
  convert hprimeNegGen using 1
  apply Subtype.ext
  simp [e, padicCyclotomicTotallyRamifiedOneSubPrimitiveRootInteger, B,
    Algebra.adjoin.powerBasis'_gen, α, Aζ, A]

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.EisensteinRelation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The Eisenstein relation for the cyclotomic uniformizer

This file extracts the unit relation `p · u = (ζ - 1)^φ` from the translated Eisenstein polynomial.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open scoped Polynomial

universe u

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedEisensteinRelationAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedEisensteinRelationScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The Eisenstein relation behind total ramification: in
`ℤ_[p][ζ - 1]`, the base prime times a unit is the field generator raised
to the full power-basis degree. -/
theorem padicCyclotomicTotallyRamified_exists_unit_mul_p_eq_sub_one_pow
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    let α : L := ζ - 1
    let A := Algebra.adjoin ℤ_[p] ({α} : Set L)
    ∃ y : A, IsUnit y ∧
      algebraMap ℤ_[p] A (p : ℤ_[p]) * y =
        (⟨α, Algebra.self_mem_adjoin_singleton ℤ_[p] α⟩ : A) ^
          Nat.totient (p ^ (k + 1)) := by
  let α : L := ζ - 1
  have hintα : IsIntegral ℤ_[p] α :=
    (padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt ζ hζ).sub isIntegral_one
  let A := Algebra.adjoin ℤ_[p] ({α} : Set L)
  let : Module.IsTorsionFree ℤ_[p] L :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] L
  let B : PowerBasis ℤ_[p] A := Algebra.adjoin.powerBasis' hintα
  let : Module.Finite ℤ_[p] A := B.finite
  let : Module.Free ℤ_[p] A := Module.Free.of_basis B.basis
  have hmin : minpoly ℤ_[p] α =
      padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k := by
    simpa [α] using padicCyclotomicTotallyRamified_minpoly_sub_one_padicInt ζ hζ hgen
  have hei : (minpoly ℤ_[p] α).IsEisensteinAt
      (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])) := by
    rw [hmin]
    exact padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_isEisensteinAt p k
  have heiB : (minpoly ℤ_[p] B.gen).IsEisensteinAt
      (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])) := by
    rw [← Algebra.adjoin.powerBasis'_minpoly_gen hintα]
    exact hei
  obtain ⟨y, _hyMem, hy⟩ :=
    heiB.isWeaklyEisensteinAt.exists_mem_adjoin_mul_eq_pow_natDegree
      (minpoly.aeval ℤ_[p] B.gen) (minpoly.monic B.isIntegral_gen)
  have hy' : algebraMap ℤ_[p] A (p : ℤ_[p]) * y = B.gen ^ B.dim := by
    rw [(minpoly.monic B.isIntegral_gen).natDegree_map,
      B.natDegree_minpoly] at hy
    simpa using hy
  have hnorm : Algebra.norm ℤ_[p] B.gen =
      (-1) ^ B.dim * (p : ℤ_[p]) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      ← Algebra.adjoin.powerBasis'_minpoly_gen hintα, hmin,
      coeff_zero_eq_eval_zero]
    simp [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, eval_comp]
  have hnormEq := congrArg (Algebra.norm ℤ_[p]) hy'
  rw [map_mul, Algebra.norm_algebraMap_of_basis B.basis, map_pow,
    hnorm, mul_pow] at hnormEq
  have hcancel : Algebra.norm ℤ_[p] y =
      ((-1 : ℤ_[p]) ^ B.dim) ^ B.dim := by
    apply mul_left_cancel₀ (pow_ne_zero B.dim PadicInt.prime_p.ne_zero)
    simpa [mul_comm] using hnormEq
  have hyu : IsUnit y := by
    apply (padicCyclotomicTotallyRamified_norm_isUnit_iff (R := ℤ_[p]) (A := A) y).mp
    rw [hcancel]
    exact (isUnit_neg_one.pow _).pow _
  have hdim : B.dim = Nat.totient (p ^ (k + 1)) := by
    calc
      B.dim = (minpoly ℤ_[p] α).natDegree := by simp [B]
      _ = (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).natDegree :=
        congrArg Polynomial.natDegree hmin
      _ = Nat.totient (p ^ (k + 1)) := by
        rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, natDegree_comp,
          show (X + 1 : ℤ_[p][X]) = X + C 1 by simp,
          natDegree_X_add_C, mul_one, natDegree_cyclotomic]
  refine ⟨y, hyu, ?_⟩
  rw [hdim] at hy'
  simpa [B, Algebra.adjoin.powerBasis'_gen, α] using hy'

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.IntegralTranslate
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Translation of the integral ring in the totally ramified cyclotomic extension

This file records that translating `ζ` by one preserves the explicit integral closure.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open scoped Polynomial

universe u

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedIntegralTranslateAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedIntegralTranslateScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Translating the generator by one does not change the explicit
`ℤ_[p]`-algebra. -/
theorem padicCyclotomicTotallyRamified_adjoin_sub_one_eq_adjoin
    (ζ : L) :
    Algebra.adjoin ℤ_[p] ({ζ - 1} : Set L) =
      Algebra.adjoin ℤ_[p] ({ζ} : Set L) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Subalgebra.sub_mem _
      (Algebra.self_mem_adjoin_singleton ℤ_[p] ζ)
      (Subalgebra.one_mem _)
  · apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    simpa using Subalgebra.add_mem _
      (Algebra.self_mem_adjoin_singleton ℤ_[p] (ζ - 1))
      (Subalgebra.one_mem _)

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.ValuationRingEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The valuation-ring equivalence for the totally ramified cyclotomic extension

This file constructs the concrete equivalence from `ℤ_[p][ζ - 1]` to the actual valuation subring.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open scoped Polynomial

universe u

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedValuationRingEquivAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedValuationRingEquivScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The concrete ring `ℤ_[p][ζ - 1]` is canonically equivalent to the
valuation subring in the actual-integral-closure complete-DVF model, and the
equivalence preserves the represented element of `L`. -/
theorem padicCyclotomicTotallyRamified_exists_adjoin_sub_one_equiv_valuationSubring
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤)
    [FiniteDimensional ℚ_[p] L] [Algebra.IsSeparable ℚ_[p] L]
    (target : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} L)
    [hExt : (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.HasExtension
      target.valuation]
    [hTarget : IsIntegralClosure target.valuationSubring
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring L] :
    ∃ q : Algebra.adjoin ℤ_[p] ({ζ - 1} : Set L) ≃+*
        target.valuationSubring,
      ∀ z, algebraMap target.valuationSubring L (q z) =
        algebraMap (Algebra.adjoin ℤ_[p] ({ζ - 1} : Set L)) L z := by
  let A := Algebra.adjoin ℤ_[p] ({ζ - 1} : Set L)
  let Aζ := Algebra.adjoin ℤ_[p] ({ζ} : Set L)
  have hA : A = Aζ := by
    simpa [A, Aζ] using padicCyclotomicTotallyRamified_adjoin_sub_one_eq_adjoin ζ
  let eTranslate : A ≃+* Aζ :=
    (Subalgebra.equivOfEq A Aζ hA).toRingEquiv
  let base := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let V := base.valuationSubring
  let : Algebra V L := Algebra.ofSubsemiring base.valuation.valuationSubring
  let : IsScalarTower V ℚ_[p] L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsIntegralClosure target.valuationSubring V L := by
    simpa [V, base] using hTarget
  let : IsScalarTower V target.valuationSubring L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : IsIntegralClosure Aζ ℤ_[p] L := by
    simpa [Aζ] using padicCyclotomicTotallyRamified_isIntegralClosure_adjoin ζ hζ hgen
  let eZV : ℤ_[p] ≃+* V :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p
  have heZV : (algebraMap V L).comp eZV.toRingHom = algebraMap ℤ_[p] L := by
    ext z
    rfl
  let eIC : integralClosure ℤ_[p] L ≃+* integralClosure V L :=
    { toFun := fun z => ⟨z.1, (eZV.isIntegral_iff heZV z.1).mp z.2⟩
      invFun := fun z => ⟨z.1, (eZV.isIntegral_iff heZV z.1).mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eAζ : Aζ ≃+* integralClosure ℤ_[p] L :=
    (IsIntegralClosure.equiv ℤ_[p] Aζ L
      (integralClosure ℤ_[p] L)).toRingEquiv
  let eTarget : integralClosure V L ≃+* target.valuationSubring :=
    (IsIntegralClosure.equiv V (integralClosure V L) L
      target.valuationSubring).toRingEquiv
  let q : A ≃+* target.valuationSubring :=
    eTranslate.trans (eAζ.trans (eIC.trans eTarget))
  refine ⟨q, ?_⟩
  intro z
  have heAζ :
      algebraMap (integralClosure ℤ_[p] L) L (eAζ (eTranslate z)) =
        algebraMap Aζ L (eTranslate z) :=
    IsIntegralClosure.algebraMap_equiv ℤ_[p] Aζ L
      (integralClosure ℤ_[p] L) (eTranslate z)
  have heTarget :
      algebraMap target.valuationSubring L
          (eTarget (eIC (eAζ (eTranslate z)))) =
        algebraMap (integralClosure V L) L (eIC (eAζ (eTranslate z))) :=
    IsIntegralClosure.algebraMap_equiv V (integralClosure V L) L
      target.valuationSubring (eIC (eAζ (eTranslate z)))
  calc
    algebraMap target.valuationSubring L (q z) =
        algebraMap target.valuationSubring L
          (eTarget (eIC (eAζ (eTranslate z)))) := rfl
    _ = algebraMap (integralClosure V L) L
          (eIC (eAζ (eTranslate z))) := heTarget
    _ = algebraMap (integralClosure ℤ_[p] L) L
          (eAζ (eTranslate z)) := rfl
    _ = algebraMap Aζ L (eTranslate z) := heAζ
    _ = algebraMap A L z := rfl

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end
