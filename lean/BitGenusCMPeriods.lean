module

public import BitGenusCMHermitian
public import Mathlib.Algebra.Module.ZLattice.Summable

@[expose] public section

/-! Unimodularity gives the four dual real coordinate functionals.
This proves that the periods form a full lattice and identifies its
dual for the imaginary part of the Hermitian form. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

def functional (z : V) : V →ₗ[ℝ] ℝ :=
  Complex.imLm.comp ((innerSL ℂ z).restrictScalars ℝ).toLinearMap

theorem functional_apply (z w : V) : functional z w = E z w := rfl

theorem skew (z w : V) : E z w = -E w z := by
  unfold E
  rw [← inner_conj_symm w z,Complex.conj_im,neg_neg]

theorem rank_four : finrank ℝ V = 4 := by
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace,Fintype.card_fin]

structure Periods (M : Type) [AddCommGroup M] where
  basis : Basis (Fin 4) ℤ M
  dual : M ≃ₗ[ℤ] (M →ₗ[ℤ] ℤ)
  ι : M →ₗ[ℤ] V
  integral : ∀ x y, E (ι x) (ι y) = (dual x y : ℝ)

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)

theorem injective : Function.Injective L.ι := by
  intro x y e
  apply L.dual.injective
  ext z
  apply Int.cast_injective (α := ℝ)
  rw [← L.integral,← L.integral,e]

def test (i : Fin 4) := L.dual.symm (L.basis.coord i)
def coord (i : Fin 4) := functional (L.ι (L.test i))

theorem repr (i : Fin 4) (x : M) : L.coord i (L.ι x) = (L.basis.repr x i : ℝ) := by
  rw [coord,functional_apply,L.integral,test,LinearEquiv.apply_symm_apply,Basis.coord_apply]

theorem delta (i j : Fin 4) :
    L.coord i (L.ι (L.basis j)) = if j = i then 1 else 0 := by
  simp [repr,Finsupp.single_apply]

theorem independent : LinearIndependent ℝ (fun i => L.ι (L.basis i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f e j
  have h := congrArg (L.coord j) e
  simpa [map_sum,map_smul,L.delta] using h

def realBasis : Basis (Fin 4) ℝ V :=
  Basis.mk L.independent (L.independent.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,rank_four])).ge

theorem basis_apply (i) : L.realBasis i = L.ι (L.basis i) := Basis.mk_apply _ _ _

theorem coord_eq (i : Fin 4) : L.coord i = L.realBasis.coord i := by
  apply L.realBasis.ext
  intro j
  rw [Basis.coord_apply,Basis.repr_self,L.basis_apply,L.delta,Finsupp.single_apply]

theorem ext {z w : V} (h : ∀ i, L.coord i z = L.coord i w) : z = w := by
  apply L.realBasis.ext_elem
  intro i
  rw [← Basis.coord_apply,← Basis.coord_apply,← L.coord_eq]
  exact h i

def lattice : Submodule ℤ V := L.ι.range

theorem lattice_eq : L.lattice = Submodule.span ℤ (Set.range L.realBasis) := by
  rw [lattice,LinearMap.range_eq_map,← L.basis.span_eq,Submodule.map_span,← Set.range_comp]
  exact congrArg (fun f : Fin 4 → V => Submodule.span ℤ (Set.range f)) (funext L.basis_apply).symm

instance discrete : DiscreteTopology L.lattice := by rw [L.lattice_eq]; infer_instance
instance full : IsZLattice ℝ L.lattice := by
  constructor
  have s : Set.range L.realBasis ⊆ (L.lattice : Set V) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(L.basis_apply i).symm⟩
  exact top_unique (L.realBasis.span_eq ▸ (Submodule.span_mono (R := ℝ) s))

def latticeEquiv : M ≃ₗ[ℤ] L.lattice := LinearEquiv.ofInjective L.ι L.injective

theorem self_dual (z : V) : z ∈ L.lattice ↔ ∀ m, ∃ n : ℤ, E (L.ι m) z = n := by
  constructor
  · rintro ⟨y,rfl⟩ m
    exact ⟨_,L.integral _ _⟩
  · intro h
    choose n hn using (fun i => h (L.test i))
    refine ⟨∑ i, n i • L.basis i, L.ext (fun i => ?_)⟩
    change L.coord i _ = E (L.ι (L.test i)) z
    rw [hn]
    simp [map_sum,L.delta]

abbrev Torus := V ⧸ L.lattice.toAddSubgroup
def proj : V →+ L.Torus := QuotientAddGroup.mk' _
theorem proj_onto : Function.Surjective L.proj := QuotientAddGroup.mk'_surjective _
theorem proj_zero (z : V) : L.proj z = 0 ↔ z ∈ L.lattice := QuotientAddGroup.eq_zero_iff _
theorem proj_period (x : M) : L.proj (L.ι x) = 0 := (L.proj_zero _).mpr ⟨x,rfl⟩
theorem proj_continuous : Continuous L.proj := QuotientAddGroup.continuous_mk

instance compact : CompactSpace L.Torus := by
  have K := (ZSpan.fundamentalDomain_isBounded L.realBasis).isCompact_closure
  have e : L.proj '' closure (ZSpan.fundamentalDomain L.realBasis) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨z,rfl⟩ := L.proj_onto t
    refine ⟨ZSpan.fract L.realBasis z,subset_closure (ZSpan.fract_mem_fundamentalDomain _ _),?_⟩
    have hz : (ZSpan.floor L.realBasis z : V) ∈ L.lattice := by
      rw [L.lattice_eq]
      exact (ZSpan.floor L.realBasis z).property
    rw [ZSpan.fract_apply,map_sub,(L.proj_zero _).mpr hz,sub_zero]
  exact ⟨e ▸ K.image L.proj_continuous⟩

end Periods

open LPPNativeDeligne LPPActualPicard LPPPrincipalLattice LPPNativeDeligneConditions
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

def periods (C : CMChoice R) (J : Pairs p a b) : Periods J.1.ideal where
  basis := latticeBasis R J
  dual := principal R.large R.box R.regular J.1
  ι := CM.period C J
  integral := CM.integral C J

end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.compact
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.self_dual
