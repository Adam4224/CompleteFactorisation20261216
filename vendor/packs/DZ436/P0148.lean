-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0092
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import DZ436.P0143
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Frobenius.LaurentSeriesFrobenius
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The equal-characteristic completed-unramified construction: finite unramified coefficient extensions in equal characteristic

For a finite extension `l / k` of finite fields, coefficientwise extension
makes `l((T))` a finite extension of `k((T))` of the same degree.  Every
automorphism of `l / k` extends coefficientwise, and these extensions exhaust
the Galois group of `l((T)) / k((T))`.  In particular, arithmetic Frobenius
on `l` gives the genuine Frobenius automorphism of this finite Laurent-series
base change and fixes `T`.

This is the finite unramified source used to model the completed maximal
unramified field in the equal-characteristic completed-unramified construction.  The construction is coefficientwise and does not
postulate an abstract unramified extension.
-/

noncomputable section


open scoped LaurentSeries PowerSeries

universe u v

namespace LubinTate
namespace EqualCharacteristic

variable {k : Type u} {l : Type v}

/-- The coefficientwise map `k((T)) -> l((T))` induced by a ring map
`k -> l`. -/
noncomputable def laurentSeriesCoefficientMap
    {k : Type u} {l : Type v} [Field k] [Field l]
    (f : k →+* l) : k⸨X⸩ →+* l⸨X⸩ where
  toFun x := HahnSeries.map x f
  map_zero' := by
    change HahnSeries.map (0 : k⸨X⸩) f.toZeroHom = 0
    exact HahnSeries.map_zero (Γ := ℤ) f.toZeroHom
  map_one' := by
    change HahnSeries.map (1 : k⸨X⸩) f.toMonoidWithZeroHom = 1
    exact HahnSeries.map_one (Γ := ℤ) f.toMonoidWithZeroHom
  map_add' x y := by
    change HahnSeries.map (x + y) f.toAddMonoidHom =
      HahnSeries.map x f.toAddMonoidHom + HahnSeries.map y f.toAddMonoidHom
    exact HahnSeries.map_add (Γ := ℤ) f.toAddMonoidHom
  map_mul' x y := by
    change HahnSeries.map (x * y) f.toNonUnitalRingHom =
      HahnSeries.map x f.toNonUnitalRingHom * HahnSeries.map y f.toNonUnitalRingHom
    exact HahnSeries.map_mul (Γ := ℤ) f.toNonUnitalRingHom

/-- Mapping Laurent-series coefficients applies the ring homomorphism coefficientwise. -/
@[simp]
theorem laurentSeriesCoefficientMap_coeff
    [Field k] [Field l] (f : k →+* l) (x : k⸨X⸩) (m : ℤ) :
    (laurentSeriesCoefficientMap f x).coeff m = f (x.coeff m) :=
  rfl

/-- The coefficient map sends a constant series to the mapped constant series. -/
@[simp]
theorem laurentSeriesCoefficientMap_C
    [Field k] [Field l] (f : k →+* l) (a : k) :
    laurentSeriesCoefficientMap f (HahnSeries.C (Γ := ℤ) a) =
      HahnSeries.C (Γ := ℤ) (f a) := by
  change HahnSeries.map (HahnSeries.C (Γ := ℤ) a) f = _
  exact HahnSeries.map_C a f

/-- The coefficient map fixes the Laurent uniformizer monomial. -/
@[simp]
theorem laurentSeriesCoefficientMap_single_one
    [Field k] [Field l] (f : k →+* l) :
    laurentSeriesCoefficientMap f (HahnSeries.single (1 : ℤ) 1) =
      (HahnSeries.single (1 : ℤ) 1 : l⸨X⸩) := by
  ext m
  by_cases h : m = 1
  · subst m
    simp
  · simp [HahnSeries.coeff_single_of_ne h]

/-- The induced `k((T))`-algebra structure on `l((T))`. -/
@[reducible]
noncomputable def laurentSeriesCoefficientAlgebra
    [Field k] [Field l] [Algebra k l] : Algebra k⸨X⸩ l⸨X⸩ :=
  RingHom.toAlgebra
    (laurentSeriesCoefficientMap (algebraMap k l))

/-- The induced Laurent-series algebra map is the coefficientwise scalar map. -/
theorem laurentSeriesCoefficientAlgebra_algebraMap
    [Field k] [Field l] [Algebra k l] :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    algebraMap k⸨X⸩ l⸨X⸩ =
      laurentSeriesCoefficientMap (algebraMap k l) :=
  rfl

attribute [local instance] laurentSeriesCoefficientAlgebra

/-- One coefficient coordinate of a Laurent series with respect to a basis
of the coefficient extension. -/
noncomputable def laurentSeriesCoefficientCoord
    [Field k] [Field l] [Algebra k l]
    {ι : Type*} (b : Module.Basis ι k l)
    (x : l⸨X⸩) (i : ι) : k⸨X⸩ :=
  HahnSeries.ofSuppBddBelow
    (fun m : ℤ ↦ b.repr (x.coeff m) i)
    (by
      refine ⟨x.order, ?_⟩
      intro m hm
      by_contra hnot
      have hxzero : x.coeff m = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hnot)
      exact hm (by simp [hxzero]))

/-- A Laurent coordinate series records the corresponding basis coordinate coefficientwise. -/
@[simp]
theorem laurentSeriesCoefficientCoord_coeff
    [Field k] [Field l] [Algebra k l]
    {ι : Type*} (b : Module.Basis ι k l)
    (x : l⸨X⸩) (i : ι) (m : ℤ) :
    (laurentSeriesCoefficientCoord b x i).coeff m =
      b.repr (x.coeff m) i := by
  rfl

section FiniteBasis

variable [Field k] [Field l] [Algebra k l]
  {ι : Type*} [Fintype ι]

 theorem laurentSeriesCoefficientBasis_linearIndependent
    (b : Module.Basis ι k l) :
    LinearIndependent k⸨X⸩
      (fun i : ι ↦ (HahnSeries.C (Γ := ℤ) (b i) : l⸨X⸩)) := by
  let : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  ext m
  have hcoeff := congrArg (fun x : l⸨X⸩ ↦ x.coeff m) hg
  have halgebraMap_coeff (x : k⸨X⸩) :
      (algebraMap k⸨X⸩ l⸨X⸩ x).coeff m =
        algebraMap k l (x.coeff m) := by
    change
      (laurentSeriesCoefficientMap (algebraMap k l) x).coeff m =
        algebraMap k l (x.coeff m)
    exact laurentSeriesCoefficientMap_coeff (algebraMap k l) x m
  have hsum :
      ∑ j : ι, algebraMap k l ((g j).coeff m) * b j = 0 := by
    simpa [Algebra.smul_def, laurentSeriesCoefficientAlgebra,
      laurentSeriesCoefficientMap, halgebraMap_coeff, mul_comm] using hcoeff
  have hrepr : ∀ j : ι, (g j).coeff m = 0 := by
    intro j
    have hb := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun t : ι ↦ (g t).coeff m) (by
        simpa [Algebra.smul_def] using hsum) j
    exact hb
  exact hrepr i

 theorem laurentSeriesCoefficientBasis_span
    (b : Module.Basis ι k l) :
    Submodule.span k⸨X⸩
        (Set.range (fun i : ι ↦
          (HahnSeries.C (Γ := ℤ) (b i) : l⸨X⸩))) = ⊤ := by
  let : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  classical
  rw [eq_top_iff]
  intro x _hx
  let coord : ι → k⸨X⸩ := fun i ↦ laurentSeriesCoefficientCoord b x i
  have hsum :
      (∑ i : ι, coord i •
        (HahnSeries.C (Γ := ℤ) (b i) : l⸨X⸩)) = x := by
    ext m
    rw [HahnSeries.coeff_sum]
    calc
      (∑ i : ι, (coord i •
          (HahnSeries.C (Γ := ℤ) (b i) : l⸨X⸩) : l⸨X⸩).coeff m) =
          ∑ i : ι, algebraMap k l (b.repr (x.coeff m) i) * b i := by
        apply Finset.sum_congr rfl
        intro i _
        change
          ((HahnSeries.map (coord i) (algebraMap k l)) *
            (HahnSeries.C (Γ := ℤ) (b i) : l⸨X⸩)).coeff m = _
        rw [mul_comm]
        simp [coord, mul_comm]
      _ = x.coeff m := by
        simpa [Algebra.smul_def] using b.sum_repr (x.coeff m)
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (coord i)
      (Submodule.subset_span ⟨i, rfl⟩)

/-- A finite coefficient basis extends coefficientwise to a Laurent-series
basis. -/
noncomputable def laurentSeriesCoefficientBasis
    (b : Module.Basis ι k l) : Module.Basis ι k⸨X⸩ l⸨X⸩ := by
  letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  exact Module.Basis.mk
    (laurentSeriesCoefficientBasis_linearIndependent b)
    (laurentSeriesCoefficientBasis_span b).ge

/-- The induced Laurent-series basis consists of constant images of the coefficient basis. -/
@[simp]
theorem laurentSeriesCoefficientBasis_apply
    (b : Module.Basis ι k l) (i : ι) :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    laurentSeriesCoefficientBasis b i =
      (HahnSeries.C (Γ := ℤ) (b i) : l⸨X⸩) := by
  let : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  exact Module.Basis.mk_apply _ _ _

end FiniteBasis

/-- Finite-dimensionality is preserved by coefficientwise Laurent-series
extension. -/
theorem laurentSeriesCoefficient_finiteDimensional
    [Field k] [Field l] [Algebra k l] [FiniteDimensional k l] :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    FiniteDimensional k⸨X⸩ l⸨X⸩ := by
  let : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  let b : Module.Basis (Fin (Module.finrank k l)) k l := Module.finBasis k l
  exact (laurentSeriesCoefficientBasis b).finiteDimensional_of_finite

/-- Coefficient extension does not change the finite extension degree. -/
theorem laurentSeriesCoefficient_finrank
    [Field k] [Field l] [Algebra k l] [FiniteDimensional k l] :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    Module.finrank k⸨X⸩ l⸨X⸩ = Module.finrank k l := by
  let : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  let b : Module.Basis (Fin (Module.finrank k l)) k l := Module.finBasis k l
  let B := laurentSeriesCoefficientBasis b
  let : FiniteDimensional k⸨X⸩ l⸨X⸩ :=
    B.finiteDimensional_of_finite
  simpa [B] using Module.finrank_eq_card_basis B

/-- A coefficient-field ring equivalence extends coefficientwise to Laurent
series. -/
noncomputable def laurentSeriesCoefficientRingEquiv
    [Field k] [Field l] (e : k ≃+* l) : k⸨X⸩ ≃+* l⸨X⸩ where
  toFun := laurentSeriesCoefficientMap e.toRingHom
  invFun := laurentSeriesCoefficientMap e.symm.toRingHom
  left_inv x := by
    ext m
    simp
  right_inv x := by
    ext m
    simp
  map_add' := map_add (laurentSeriesCoefficientMap e.toRingHom)
  map_mul' := map_mul (laurentSeriesCoefficientMap e.toRingHom)

/-- A coefficientwise ring equivalence applies the base equivalence at every exponent. -/
@[simp]
theorem laurentSeriesCoefficientRingEquiv_coeff
    [Field k] [Field l] (e : k ≃+* l) (x : k⸨X⸩) (m : ℤ) :
    (laurentSeriesCoefficientRingEquiv e x).coeff m = e (x.coeff m) :=
  rfl

/-- An automorphism of the coefficient extension acts coefficientwise as an
automorphism over the Laurent-series base. -/
noncomputable def laurentSeriesCoefficientAlgEquiv
    [Field k] [Field l] [Algebra k l]
    (e : l ≃ₐ[k] l) : l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩ := by
  letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  refine
    { laurentSeriesCoefficientRingEquiv e.toRingEquiv with
      commutes' := ?_ }
  intro x
  change laurentSeriesCoefficientMap e.toRingHom
      (laurentSeriesCoefficientMap (algebraMap k l) x) =
    laurentSeriesCoefficientMap (algebraMap k l) x
  ext m
  change e (algebraMap k l (x.coeff m)) = algebraMap k l (x.coeff m)
  exact e.commutes (x.coeff m)

/-- A coefficientwise algebra equivalence applies the base automorphism at every exponent. -/
@[simp]
theorem laurentSeriesCoefficientAlgEquiv_coeff
    [Field k] [Field l] [Algebra k l]
    (e : l ≃ₐ[k] l) (x : l⸨X⸩) (m : ℤ) :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    (laurentSeriesCoefficientAlgEquiv e x).coeff m = e (x.coeff m) :=
  rfl

/-- Coefficientwise extension is faithful on automorphisms. -/
theorem laurentSeriesCoefficientAlgEquiv_injective
    [Field k] [Field l] [Algebra k l] :
    Function.Injective
      (fun e : l ≃ₐ[k] l ↦
        letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
        laurentSeriesCoefficientAlgEquiv e) := by
  intro e f hef
  apply AlgEquiv.ext
  intro x
  have h := DFunLike.congr_fun hef (HahnSeries.C (Γ := ℤ) x : l⸨X⸩)
  have hc := congrArg (fun y : l⸨X⸩ ↦ y.coeff 0) h
  simpa using hc

/-- Coefficientwise extension as a homomorphism between the two Galois
groups. -/
noncomputable def laurentSeriesCoefficientGalHom
    [Field k] [Field l] [Algebra k l] :
    (l ≃ₐ[k] l) →* (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩) := by
  letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
  exact
    { toFun := laurentSeriesCoefficientAlgEquiv
      map_one' := by
        apply AlgEquiv.ext
        intro x
        ext m
        simp
      map_mul' := by
        intro e f
        apply AlgEquiv.ext
        intro x
        ext m
        simp }

/-- The Galois homomorphism sends an automorphism to its coefficientwise Laurent action. -/
@[simp]
theorem laurentSeriesCoefficientGalHom_apply
    [Field k] [Field l] [Algebra k l]
    (e : l ≃ₐ[k] l) :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    laurentSeriesCoefficientGalHom e = laurentSeriesCoefficientAlgEquiv e :=
  rfl

/-- Distinct coefficient automorphisms induce distinct Laurent-series automorphisms. -/
theorem laurentSeriesCoefficientGalHom_injective
    [Field k] [Field l] [Algebra k l] :
    Function.Injective
      (letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
       laurentSeriesCoefficientGalHom :
        (l ≃ₐ[k] l) → (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩)) :=
  laurentSeriesCoefficientAlgEquiv_injective

section FiniteFields

variable [Field k] [Finite k] [Field l] [Finite l] [Algebra k l]

omit [Finite k] in
/-- For finite coefficient fields, all Laurent-series automorphisms come
from coefficient automorphisms. -/
theorem laurentSeriesCoefficientGalHom_surjective :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    Function.Surjective (laurentSeriesCoefficientGalHom :
      (l ≃ₐ[k] l) → (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩)) := by
  let : Module.Finite k l := Module.Finite.of_finite
  let : FiniteDimensional k⸨X⸩ l⸨X⸩ :=
    laurentSeriesCoefficient_finiteDimensional
  have hcard :
      Nat.card (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩) ≤ Nat.card (l ≃ₐ[k] l) := by
    calc
      Nat.card (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩) ≤
          Module.finrank k⸨X⸩ l⸨X⸩ := by
        simpa only [Nat.card_eq_fintype_card] using
          (AlgEquiv.card_le (F := k⸨X⸩) (K := l⸨X⸩))
      _ = Module.finrank k l := laurentSeriesCoefficient_finrank
      _ = Nat.card (l ≃ₐ[k] l) :=
        (IsGalois.card_aut_eq_finrank k l).symm
  have hbijective : Function.Bijective
      (laurentSeriesCoefficientGalHom :
        (l ≃ₐ[k] l) → (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩)) :=
    Function.Injective.bijective_of_nat_card_le
      laurentSeriesCoefficientGalHom_injective hcard
  exact hbijective.2

omit [Finite k] in
/-- The coefficient Laurent-series extension is Galois. -/
theorem laurentSeriesCoefficient_isGalois :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    IsGalois k⸨X⸩ l⸨X⸩ := by
  let : Module.Finite k l := Module.Finite.of_finite
  let : FiniteDimensional k⸨X⸩ l⸨X⸩ :=
    laurentSeriesCoefficient_finiteDimensional
  apply IsGalois.of_card_aut_eq_finrank
  apply Nat.le_antisymm
  · simpa only [Nat.card_eq_fintype_card] using
      (AlgEquiv.card_le (F := k⸨X⸩) (K := l⸨X⸩))
  · calc
      Module.finrank k⸨X⸩ l⸨X⸩ = Nat.card (l ≃ₐ[k] l) := by
        exact laurentSeriesCoefficient_finrank.trans
          (IsGalois.card_aut_eq_finrank k l).symm
      _ ≤ Nat.card (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩) :=
        Nat.card_le_card_of_injective
          (laurentSeriesCoefficientGalHom :
            (l ≃ₐ[k] l) → (l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩))
          laurentSeriesCoefficientGalHom_injective

/-- Arithmetic Frobenius on the coefficient field, extended to Laurent
series. -/
noncomputable def equalCharacteristicLaurentFrobenius :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    l⸨X⸩ ≃ₐ[k⸨X⸩] l⸨X⸩ := by
  letI : Fintype k := Fintype.ofFinite k
  exact laurentSeriesCoefficientAlgEquiv
    (k := k) (l := l)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k l)

/-- Laurent Frobenius raises each coefficient to the residue-field cardinality. -/
@[simp]
theorem equalCharacteristicLaurentFrobenius_coeff
    (x : l⸨X⸩) (m : ℤ) :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    (equalCharacteristicLaurentFrobenius (k := k) (l := l) x).coeff m =
      (x.coeff m) ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  simp [equalCharacteristicLaurentFrobenius,
    Nat.card_eq_fintype_card]

/-- Laurent Frobenius fixes the Laurent uniformizer. -/
@[simp]
theorem equalCharacteristicLaurentFrobenius_single_one :
    letI : Algebra k⸨X⸩ l⸨X⸩ := laurentSeriesCoefficientAlgebra
    equalCharacteristicLaurentFrobenius (k := k) (l := l)
        (HahnSeries.single (1 : ℤ) 1 : l⸨X⸩) =
      HahnSeries.single (1 : ℤ) 1 := by
  let : Fintype k := Fintype.ofFinite k
  ext m
  by_cases h : m = 1
  · subst m
    simp
  · simp [HahnSeries.coeff_single_of_ne h]

end FiniteFields

section ChosenFiniteExtension

variable (k : Type u) [Field k] [Finite k]
  (p n : ℕ) [Fact p.Prime] [CharP k p] [NeZero n]

/-- The finite unramified Laurent-series extension obtained from the chosen
degree-`n` extension of the residue field. -/
def equalCharacteristicFiniteUnramifiedExtension :=
  (FiniteField.Extension k p n)⸨X⸩

/-- The finite unramified Laurent-series extension is a field. -/
instance equalCharacteristicFiniteUnramifiedExtension_field :
    Field (equalCharacteristicFiniteUnramifiedExtension k p n) := by
  change Field ((FiniteField.Extension k p n)⸨X⸩)
  infer_instance

/-- The finite unramified extension is an algebra over the base Laurent field. -/
noncomputable instance equalCharacteristicFiniteUnramifiedAlgebra :
    Algebra k⸨X⸩ (equalCharacteristicFiniteUnramifiedExtension k p n) :=
  laurentSeriesCoefficientAlgebra

section

local instance equalCharacteristicFiniteUnramifiedModule :
    @Module k⸨X⸩ (equalCharacteristicFiniteUnramifiedExtension k p n)
      (inferInstance : DivisionRing k⸨X⸩).toRing.toSemiring
      (inferInstance : AddCommGroup
        (equalCharacteristicFiniteUnramifiedExtension k p n)).toAddCommMonoid :=
  @Algebra.toModule k⸨X⸩ (equalCharacteristicFiniteUnramifiedExtension k p n)
    _ _ (equalCharacteristicFiniteUnramifiedAlgebra k p n)

/-- The finite unramified Laurent extension is finite-dimensional over the base. -/
instance equalCharacteristicFiniteUnramifiedFiniteDimensional :
    FiniteDimensional k⸨X⸩
      (equalCharacteristicFiniteUnramifiedExtension k p n) :=
  laurentSeriesCoefficient_finiteDimensional

end

/-- Comparison with the Laurent-series presentation over the chosen finite
coefficient extension. -/
def equalCharacteristicFiniteUnramifiedExtensionEquivLaurentSeries :
    equalCharacteristicFiniteUnramifiedExtension k p n ≃+*
      (FiniteField.Extension k p n)⸨X⸩ :=
  RingEquiv.refl _

/-- Algebra-linear comparison with the Laurent-series presentation.  This is
the degree-preserving bridge for the named finite unramified extension. -/
def equalCharacteristicFiniteUnramifiedExtensionAlgEquivLaurentSeries :
    equalCharacteristicFiniteUnramifiedExtension k p n ≃ₐ[k⸨X⸩]
      (FiniteField.Extension k p n)⸨X⸩ := by
  change (FiniteField.Extension k p n)⸨X⸩ ≃ₐ[k⸨X⸩]
    (FiniteField.Extension k p n)⸨X⸩
  exact AlgEquiv.refl

/-- Construct a named finite unramified element from a Laurent series. -/
def equalCharacteristicFiniteUnramifiedExtensionOfLaurentSeries :
    (FiniteField.Extension k p n)⸨X⸩ →+*
      equalCharacteristicFiniteUnramifiedExtension k p n :=
  (equalCharacteristicFiniteUnramifiedExtensionEquivLaurentSeries
    k p n).symm.toRingHom

/-- Read a named finite unramified element as a Laurent series. -/
def equalCharacteristicFiniteUnramifiedExtensionToLaurentSeries :
    equalCharacteristicFiniteUnramifiedExtension k p n →+*
      (FiniteField.Extension k p n)⸨X⸩ :=
  (equalCharacteristicFiniteUnramifiedExtensionEquivLaurentSeries
    k p n).toRingHom

/-- The coefficient of a named finite unramified Laurent element. -/
def equalCharacteristicFiniteUnramifiedExtensionCoeff
    (x : equalCharacteristicFiniteUnramifiedExtension k p n) (m : ℤ) :
    FiniteField.Extension k p n :=
  (equalCharacteristicFiniteUnramifiedExtensionToLaurentSeries
    k p n x).coeff m

/-- The chosen coefficient extension has exactly the requested Laurent
degree. -/
theorem equalCharacteristicFiniteUnramifiedExtension_finrank :
    Module.finrank k⸨X⸩
      (equalCharacteristicFiniteUnramifiedExtension k p n) = n := by
  calc
    Module.finrank k⸨X⸩
        (equalCharacteristicFiniteUnramifiedExtension k p n) =
        Module.finrank k⸨X⸩ (FiniteField.Extension k p n)⸨X⸩ :=
      (equalCharacteristicFiniteUnramifiedExtensionAlgEquivLaurentSeries
        k p n).toLinearEquiv.finrank_eq
    _ = Module.finrank k (FiniteField.Extension k p n) :=
      laurentSeriesCoefficient_finrank
    _ = n := FiniteField.finrank_extension k p n

/-- The chosen finite unramified Laurent-series extension is Galois. -/
theorem equalCharacteristicFiniteUnramifiedExtension_isGalois :
    IsGalois k⸨X⸩
      (equalCharacteristicFiniteUnramifiedExtension k p n) :=
  laurentSeriesCoefficient_isGalois

/-- Its distinguished arithmetic Frobenius. -/
noncomputable def equalCharacteristicFiniteUnramifiedFrobenius :
    Gal(equalCharacteristicFiniteUnramifiedExtension k p n / k⸨X⸩) :=
  laurentSeriesCoefficientGalHom (FiniteField.Extension.frob k p n)

/-- Finite unramified Frobenius applies finite-field Frobenius coefficientwise. -/
@[simp]
theorem equalCharacteristicFiniteUnramifiedFrobenius_coeff
    (x : equalCharacteristicFiniteUnramifiedExtension k p n) (m : ℤ) :
    equalCharacteristicFiniteUnramifiedExtensionCoeff k p n
        (equalCharacteristicFiniteUnramifiedFrobenius k p n x) m =
      (equalCharacteristicFiniteUnramifiedExtensionCoeff k p n x m) ^
        Nat.card k :=
  by
    change ((FiniteField.Extension.frob k p n)
      (equalCharacteristicFiniteUnramifiedExtensionCoeff k p n x m)) = _
    exact FiniteField.Extension.frob_apply k p n

/-- Every automorphism of the chosen unramified factor is a power of its
arithmetic Frobenius. -/
theorem equalCharacteristicFiniteUnramifiedFrobenius_pow_surjective
    (σ : Gal(equalCharacteristicFiniteUnramifiedExtension k p n / k⸨X⸩)) :
    ∃ i < n, equalCharacteristicFiniteUnramifiedFrobenius k p n ^ i = σ := by
  obtain ⟨τ, rfl⟩ := (laurentSeriesCoefficientGalHom_surjective
    (k := k) (l := FiniteField.Extension k p n)) σ
  obtain ⟨i, hi, hτ⟩ := FiniteField.Extension.exists_frob_pow_eq k p n τ
  refine ⟨i, hi, ?_⟩
  rw [← hτ]
  exact (map_pow laurentSeriesCoefficientGalHom
    (FiniteField.Extension.frob k p n) i).symm

end ChosenFiniteExtension

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Frobenius.CoefficientFrobenius
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The equal-characteristic completed-unramified construction: equal-characteristic Frobenius on the completed unramified ring

For a finite field `k`, arithmetic Frobenius acts on `AlgebraicClosure k`
by the `#k`-power map and hence coefficientwise on
`(AlgebraicClosure k)[[T]]`.  These definitions belong to the completed
maximal-unramified source used in the equal-characteristic completed-unramified construction; the theta construction of the equal-characteristic theta construction
depends on them, not conversely.

This is an equal-characteristic specialization of the general local-field construction, not a claim that Lemma the equal-characteristic completed-unramified construction is complete in general.
-/

noncomputable section

open scoped PowerSeries

universe u

namespace LubinTate
namespace EqualCharacteristic

variable (k : Type u) [Field k] [Finite k]

/-- Arithmetic Frobenius on the algebraic closure of the finite coefficient
field. -/
noncomputable def equalCharacteristicCoefficientFrobenius :
    AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k := by
  letI : Fintype k := Fintype.ofFinite k
  exact FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)

/-- States the theorem `equalCharacteristicCoefficientFrobenius_apply`. -/
@[simp]
theorem equalCharacteristicCoefficientFrobenius_apply
    (x : AlgebraicClosure k) :
    equalCharacteristicCoefficientFrobenius k x = x ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  simp [equalCharacteristicCoefficientFrobenius,
    Nat.card_eq_fintype_card]

/-- Arithmetic Frobenius on the completed maximal-unramified coefficient
ring, acting coefficientwise and fixing `T`. -/
noncomputable def equalCharacteristicPowerSeriesFrobenius :
    (AlgebraicClosure k)⟦X⟧ →+* (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (equalCharacteristicCoefficientFrobenius k).toRingHom

/-- States the theorem `equalCharacteristicPowerSeriesFrobenius_coeff`. -/
@[simp]
theorem equalCharacteristicPowerSeriesFrobenius_coeff
    (f : (AlgebraicClosure k)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (equalCharacteristicPowerSeriesFrobenius k f) =
      (PowerSeries.coeff n f) ^ Nat.card k := by
  simp [equalCharacteristicPowerSeriesFrobenius,
    equalCharacteristicCoefficientFrobenius_apply]

/-- States the theorem `equalCharacteristicPowerSeriesFrobenius_X`. -/
@[simp]
theorem equalCharacteristicPowerSeriesFrobenius_X :
    equalCharacteristicPowerSeriesFrobenius k
        (PowerSeries.X : (AlgebraicClosure k)⟦X⟧) =
      PowerSeries.X := by
  simp [equalCharacteristicPowerSeriesFrobenius]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Frobenius.ContractingEquation
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# LubinTate the contracting Frobenius equation: the contracting Frobenius equation

The coefficient recursion in the proof of the contracting Frobenius equation repeatedly solves

`α - γ φ(α) = β`

in a complete discrete valuation ring, where `γ` has positive valuation.
For an equal-characteristic power-series ring, positive valuation is exactly
the vanishing of the constant coefficient.  The equation can therefore be
solved algebraically, coefficient by coefficient: the coefficient of degree
`n` on the right only involves coefficients of `α` of degree strictly less
than `n`.

This file records that source-producing recursion directly.  No completeness
or external existence assumption is needed.
-/

noncomputable section

open scoped PowerSeries

namespace LubinTate
namespace EqualCharacteristic

variable {R : Type*} [CommRing R]

/-- The recursively determined coefficients of the solution of
`α = β + γ * φ(α)` when `γ(0)=0`. -/
noncomputable def contractingFrobeniusEquationCoeff
    (φ : R →+* R) (γ β : R⟦X⟧) : ℕ → R :=
  Nat.strongRec fun n previous ↦
    PowerSeries.coeff n β +
      ∑ k : Fin n,
        PowerSeries.coeff (k.1 + 1) γ *
          φ (previous (n - 1 - k.1) (by omega))

/-- States the theorem `contractingFrobeniusEquationCoeff_eq`. -/
theorem contractingFrobeniusEquationCoeff_eq
    (φ : R →+* R) (γ β : R⟦X⟧) (n : ℕ) :
    contractingFrobeniusEquationCoeff φ γ β n =
      PowerSeries.coeff n β +
        ∑ k : Fin n,
          PowerSeries.coeff (k.1 + 1) γ *
            φ (contractingFrobeniusEquationCoeff φ γ β (n - 1 - k.1)) := by
  rw [contractingFrobeniusEquationCoeff, Nat.strongRec_eq]
  rfl

/-- The power series obtained from the contracting coefficient recursion. -/
noncomputable def contractingFrobeniusEquationSolution
    (φ : R →+* R) (γ β : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (contractingFrobeniusEquationCoeff φ γ β)

/-- States the theorem `contractingFrobeniusEquationSolution_coeff`. -/
@[simp]
theorem contractingFrobeniusEquationSolution_coeff
    (φ : R →+* R) (γ β : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n
        (contractingFrobeniusEquationSolution φ γ β) =
      contractingFrobeniusEquationCoeff φ γ β n := by
  simp [contractingFrobeniusEquationSolution]

private theorem sum_range_succ_convolution_of_constantCoeff_eq_zero
    (φ : R →+* R) (γ α : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k γ * φ (PowerSeries.coeff (n - k) α) =
      ∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) γ *
          φ (PowerSeries.coeff (n - 1 - k) α) := by
  rw [Finset.sum_range_succ']
  simp only [hγ, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  congr 2
  rw [Nat.sub_sub, Nat.add_comm]

/-- The recursively constructed series solves the contracting Frobenius
equation from the contracting Frobenius equation. -/
theorem contractingFrobeniusEquationSolution_spec
    (φ : R →+* R) (γ β : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0) :
    contractingFrobeniusEquationSolution φ γ β =
      β + γ * PowerSeries.map φ
        (contractingFrobeniusEquationSolution φ γ β) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_map]
  rw [sum_range_succ_convolution_of_constantCoeff_eq_zero φ γ _ hγ n,
    ← Fin.sum_univ_eq_sum_range,
    contractingFrobeniusEquationSolution_coeff,
    contractingFrobeniusEquationCoeff_eq]
  simp only [contractingFrobeniusEquationSolution_coeff]

/-- Uniqueness of the contracting Frobenius equation.  This is the
coefficientwise replacement for a global valuation argument. -/
theorem contractingFrobeniusEquationSolution_unique
    (φ : R →+* R) (γ β α : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0)
    (hα : α = β + γ * PowerSeries.map φ α) :
    α = contractingFrobeniusEquationSolution φ γ β := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have hcoeff := congrArg (PowerSeries.coeff n) hα
      rw [map_add, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
      simp only [PowerSeries.coeff_map] at hcoeff
      rw [sum_range_succ_convolution_of_constantCoeff_eq_zero
        φ γ α hγ n, ← Fin.sum_univ_eq_sum_range] at hcoeff
      rw [contractingFrobeniusEquationSolution_coeff,
        contractingFrobeniusEquationCoeff_eq, hcoeff]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      rw [← contractingFrobeniusEquationSolution_coeff]
      apply ih
      omega

/-- traditional notation form: the unique solution of `α - γ φ(α) = β`. -/
theorem existsUnique_contractingFrobeniusEquation
    (φ : R →+* R) (γ β : R⟦X⟧)
    (hγ : PowerSeries.coeff 0 γ = 0) :
    ∃! α : R⟦X⟧, α - γ * PowerSeries.map φ α = β := by
  refine ⟨contractingFrobeniusEquationSolution φ γ β, ?_, ?_⟩
  · apply (sub_eq_iff_eq_add).2
    exact contractingFrobeniusEquationSolution_spec φ γ β hγ
  · intro α hα
    apply contractingFrobeniusEquationSolution_unique φ γ β α hγ
    rw [sub_eq_iff_eq_add] at hα
    exact hα

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Theta.ThetaCoefficients
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# LubinTate the equal-characteristic theta construction: equal-characteristic theta coefficients

This file constructs the coefficient sources behind the power series
`theta` in the equal-characteristic specialization of the equal-characteristic theta construction.
For a finite field `k`, the completed maximal unramified coefficient ring of
`k((T))` is modeled by `(AlgebraicClosure k)[[T]]`, with arithmetic
Frobenius acting coefficientwise.

The first construction solves the exact semilinear equation

`phi(epsilon) = u * epsilon`

for every unit `u in k[[T]]`.  This is the linear coefficient equation forced
by `theta^phi o e_bar = e o theta` when `pi = u * bar_pi`.
-/

noncomputable section


open scoped PowerSeries Polynomial

universe u

namespace LubinTate
namespace EqualCharacteristic

variable (k : Type u) [Field k] [Finite k]

 theorem exists_frobenius_eq_mul_add
    (a c : AlgebraicClosure k) :
    ∃ x : AlgebraicClosure k,
      x ^ Nat.card k = a * x + c := by
  let q := Nat.card k
  let P : Polynomial (AlgebraicClosure k) :=
    Polynomial.X ^ q - Polynomial.C a * Polynomial.X - Polynomial.C c
  have hq : 1 < q := Finite.one_lt_card
  have hmain : (Polynomial.X ^ q : Polynomial (AlgebraicClosure k)).Monic :=
    Polynomial.monic_X_pow q
  have hlowerDegree :
      (Polynomial.C a * Polynomial.X + Polynomial.C c :
        Polynomial (AlgebraicClosure k)).degree <
        (Polynomial.X ^ q : Polynomial (AlgebraicClosure k)).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    rw [max_lt_iff]
    constructor
    · by_cases ha : a = 0
      · simp [ha]
      · rw [Polynomial.degree_C_mul_X ha]
        exact_mod_cast hq
    · by_cases hc : c = 0
      · simp [hc]
      · rw [Polynomial.degree_C hc]
        exact_mod_cast Nat.zero_lt_one.trans hq
  have hPdegree : P.degree = (q : WithBot ℕ) := by
    dsimp only [P]
    rw [sub_sub]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlowerDegree,
      Polynomial.degree_X_pow]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (by
    rw [hPdegree]
    exact_mod_cast
      (ne_of_gt (Nat.zero_lt_one.trans hq)))
  refine ⟨x, ?_⟩
  change Polynomial.eval x P = 0 at hx
  have hxc : x ^ q - a * x = c := by
    apply sub_eq_zero.mp
    simpa [P, q] using hx
  calc
    x ^ Nat.card k = c + a * x := sub_eq_iff_eq_add.mp hxc
    _ = a * x + c := add_comm _ _

variable {k}

/-- The constant coefficient chosen for a solution of
`phi(epsilon)=u*epsilon`. -/
noncomputable def chosenEqualCharacteristicSemilinearLeadingCoefficient
    (u : k⟦X⟧) :
    AlgebraicClosure k :=
  Classical.choose
    (IsAlgClosed.exists_pow_nat_eq
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
      (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card k)))

/-- The chosen leading coefficient is a `(q - 1)`st root of the source constant term. -/
theorem chosenEqualCharacteristicSemilinearLeadingCoefficient_pow
    (u : k⟦X⟧) :
    chosenEqualCharacteristicSemilinearLeadingCoefficient u ^
        (Nat.card k - 1) =
      algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u) :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
      (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card k)))

/-- A nonzero source constant term gives a nonzero chosen leading coefficient. -/
theorem chosenEqualCharacteristicSemilinearLeadingCoefficient_ne_zero
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    chosenEqualCharacteristicSemilinearLeadingCoefficient u ≠ 0 := by
  intro hzero
  have hpow := chosenEqualCharacteristicSemilinearLeadingCoefficient_pow u
  rw [hzero, zero_pow] at hpow
  · apply hu
    apply (algebraMap k (AlgebraicClosure k)).injective
    simpa using hpow.symm
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card k)

/-- Coefficients of the exact semilinear solution.  At stage `n+1`, the
new coefficient is chosen as a root of the separable additive polynomial
forced by the first `n+1` coefficient equations. -/
noncomputable def chosenEqualCharacteristicSemilinearCoefficient
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    (n : ℕ) → AlgebraicClosure k
  | 0 => chosenEqualCharacteristicSemilinearLeadingCoefficient u
  | n + 1 =>
      Classical.choose
        (exists_frobenius_eq_mul_add k
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
          (∑ j : Fin (n + 1),
            algebraMap k (AlgebraicClosure k)
                (PowerSeries.coeff (j + 1) u) *
              chosenEqualCharacteristicSemilinearCoefficient u hu (n - j)))
termination_by n => n
decreasing_by
  all_goals exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The zeroth semilinear coefficient is the chosen leading coefficient. -/
@[simp]
theorem chosenEqualCharacteristicSemilinearCoefficient_zero
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    chosenEqualCharacteristicSemilinearCoefficient u hu 0 =
      chosenEqualCharacteristicSemilinearLeadingCoefficient u := by
  rw [chosenEqualCharacteristicSemilinearCoefficient]

/-- Successive semilinear coefficients satisfy the defining Frobenius recursion. -/
theorem chosenEqualCharacteristicSemilinearCoefficient_succ
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) (n : ℕ) :
    chosenEqualCharacteristicSemilinearCoefficient u hu (n + 1) ^ Nat.card k =
      algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u) *
          chosenEqualCharacteristicSemilinearCoefficient u hu (n + 1) +
        ∑ j : Fin (n + 1),
          algebraMap k (AlgebraicClosure k)
              (PowerSeries.coeff (j + 1) u) *
            chosenEqualCharacteristicSemilinearCoefficient u hu (n - j) := by
  rw [chosenEqualCharacteristicSemilinearCoefficient]
  exact Classical.choose_spec
    (exists_frobenius_eq_mul_add k
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u))
      (∑ j : Fin (n + 1),
        algebraMap k (AlgebraicClosure k)
            (PowerSeries.coeff (j + 1) u) *
          chosenEqualCharacteristicSemilinearCoefficient u hu (n - j)))

/-- The exact power-series solution of the semilinear Hilbert--90 equation
in the completed maximal unramified coefficient ring. -/
noncomputable def equalCharacteristicSemilinearUnit
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.mk (chosenEqualCharacteristicSemilinearCoefficient u hu)

/-- The semilinear unit records the recursively chosen coefficients. -/
@[simp]
theorem equalCharacteristicSemilinearUnit_coeff
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (equalCharacteristicSemilinearUnit u hu) =
      chosenEqualCharacteristicSemilinearCoefficient u hu n := by
  simp [equalCharacteristicSemilinearUnit]

/-- The semilinear unit has nonzero constant coefficient. -/
theorem equalCharacteristicSemilinearUnit_constantCoeff_ne_zero
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    PowerSeries.coeff 0 (equalCharacteristicSemilinearUnit u hu) ≠ 0 := by
  rw [equalCharacteristicSemilinearUnit_coeff,
    chosenEqualCharacteristicSemilinearCoefficient_zero]
  exact chosenEqualCharacteristicSemilinearLeadingCoefficient_ne_zero u hu

/-- The completed theta-intertwining theorem, linear theta-coefficient equation:
`phi(epsilon) = u * epsilon`. -/
theorem equalCharacteristicPowerSeriesFrobenius_semilinearUnit
    (u : k⟦X⟧) (hu : PowerSeries.coeff 0 u ≠ 0) :
    equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicSemilinearUnit u hu) =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) u *
        equalCharacteristicSemilinearUnit u hu := by
  apply PowerSeries.ext
  intro n
  rw [equalCharacteristicPowerSeriesFrobenius_coeff,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    equalCharacteristicSemilinearUnit_coeff]
  simp only [PowerSeries.coeff_map,
    equalCharacteristicSemilinearUnit_coeff]
  cases n with
  | zero =>
      rw [chosenEqualCharacteristicSemilinearCoefficient_zero]
      simp only [Finset.sum_range_one, Nat.zero_sub,
        chosenEqualCharacteristicSemilinearCoefficient_zero]
      calc
        chosenEqualCharacteristicSemilinearLeadingCoefficient u ^ Nat.card k =
            chosenEqualCharacteristicSemilinearLeadingCoefficient u ^
                (Nat.card k - 1) *
              chosenEqualCharacteristicSemilinearLeadingCoefficient u := by
          have hq : 1 < Nat.card k := Finite.one_lt_card
          rw [← pow_succ]
          congr 1
          omega
        _ = algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 u) *
              chosenEqualCharacteristicSemilinearLeadingCoefficient u := by
          rw [chosenEqualCharacteristicSemilinearLeadingCoefficient_pow]
  | succ n =>
      rw [chosenEqualCharacteristicSemilinearCoefficient_succ,
        Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [← Fin.sum_univ_eq_sum_range]
      ac_rfl

section ThetaRecursion

variable (u : k⟦X⟧ˣ)

/-- The image in the completed maximal-unramified coefficient ring of the
unit relating the two prime elements. -/
noncomputable def equalCharacteristicCompletedUnit :
    (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧)

/-- We normalize the target prime to `T`; the source prime is therefore
`bar_pi = u^{-1} T`. -/
noncomputable def equalCharacteristicCompletedSourceUniformizer :
    (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k)) ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
    PowerSeries.X

/-- The contracting coefficient
`gamma_j = bar_pi^(q^j) / T` in the `j`-th theta recursion. -/
noncomputable def equalCharacteristicThetaGamma (j : ℕ) :
    (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k)) ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^
      (Nat.card k ^ j) *
    PowerSeries.X ^ (Nat.card k ^ j - 1)

/-- Positive-index theta gamma terms have zero constant coefficient. -/
theorem equalCharacteristicThetaGamma_constantCoeff
    (j : ℕ) (hj : 0 < j) :
    PowerSeries.coeff 0 (equalCharacteristicThetaGamma u j) = 0 := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 0 < Nat.card k ^ j - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hj.ne' hq)
  simp [equalCharacteristicThetaGamma, hpow.ne']

/-- Multiplying theta gamma by `X` gives the corresponding source-uniformizer power. -/
theorem equalCharacteristicThetaGamma_mul_X
    (j : ℕ) (hj : 0 < j) :
    PowerSeries.X * equalCharacteristicThetaGamma u j =
      equalCharacteristicCompletedSourceUniformizer u ^ (Nat.card k ^ j) := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 1 ≤ Nat.card k ^ j :=
    (Nat.one_lt_pow hj.ne' hq).le
  rw [equalCharacteristicThetaGamma,
    equalCharacteristicCompletedSourceUniformizer, mul_pow]
  calc
    PowerSeries.X *
          (PowerSeries.map (algebraMap k (AlgebraicClosure k))
              (((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ (Nat.card k ^ j) *
            PowerSeries.X ^ (Nat.card k ^ j - 1)) =
        PowerSeries.map (algebraMap k (AlgebraicClosure k))
              (((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ (Nat.card k ^ j) *
            (PowerSeries.X ^ (Nat.card k ^ j - 1) * PowerSeries.X) := by
      ac_rfl
    _ = PowerSeries.map (algebraMap k (AlgebraicClosure k))
              (((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ (Nat.card k ^ j) *
            PowerSeries.X ^ ((Nat.card k ^ j - 1) + 1) := by
      rw [pow_succ]
    _ = PowerSeries.map (algebraMap k (AlgebraicClosure k))
              (((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ (Nat.card k ^ j) *
            PowerSeries.X ^ (Nat.card k ^ j) := by
      rw [Nat.sub_add_cancel hpow]

/-- The numerator occurring on the right of the `j`-th theta recursion. -/
noncomputable def equalCharacteristicThetaBetaNumerator
    (b : (AlgebraicClosure k)⟦X⟧) :
    (AlgebraicClosure k)⟦X⟧ :=
  equalCharacteristicPowerSeriesFrobenius k b - b ^ Nat.card k

/-- The theta beta numerator has zero constant coefficient. -/
theorem equalCharacteristicThetaBetaNumerator_constantCoeff
    (b : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.coeff 0 (equalCharacteristicThetaBetaNumerator b) = 0 := by
  rw [equalCharacteristicThetaBetaNumerator, map_sub,
    equalCharacteristicPowerSeriesFrobenius_coeff]
  simp

/-- The quotient
`beta(b) = (phi(b) - b^q) / T`. -/
noncomputable def equalCharacteristicThetaBeta
    (b : (AlgebraicClosure k)⟦X⟧) :
    (AlgebraicClosure k)⟦X⟧ :=
  equalCharacteristicPowerSeriesTail
    (equalCharacteristicThetaBetaNumerator b)

/-- Multiplying theta beta by `X` recovers its numerator. -/
theorem equalCharacteristicThetaBeta_mul_X
    (b : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.X * equalCharacteristicThetaBeta b =
      equalCharacteristicThetaBetaNumerator b := by
  have hsplit := equalCharacteristicPowerSeries_eq_X_mul_tail_add_C
    (equalCharacteristicThetaBetaNumerator b)
  rw [equalCharacteristicThetaBetaNumerator_constantCoeff] at hsplit
  simp only [map_zero, add_zero] at hsplit
  exact hsplit.symm

/-- The coefficients `b_j` of the additive theta series
`theta(X)=sum_j b_j X^(q^j)`.  The leading coefficient is the exact
semilinear unit constructed above; every later coefficient is the unique
contracting solution supplied by the contracting Frobenius equation. -/
noncomputable def equalCharacteristicThetaCoefficient :
    ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => equalCharacteristicSemilinearUnit (u : k⟦X⟧)
      (by
        intro hzero
        have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
        apply hunit.ne_zero
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero)
  | j + 1 =>
      contractingFrobeniusEquationSolution
        (equalCharacteristicCoefficientFrobenius k).toRingHom
        (equalCharacteristicThetaGamma u (j + 1))
        (equalCharacteristicThetaBeta
          (equalCharacteristicThetaCoefficient j))

/-- The zeroth theta coefficient is the semilinear source unit. -/
@[simp]
theorem equalCharacteristicThetaCoefficient_zero :
    equalCharacteristicThetaCoefficient u 0 =
      equalCharacteristicSemilinearUnit (u : k⟦X⟧)
        (by
          intro hzero
          have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
          apply hunit.ne_zero
          simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero) :=
  rfl

/-- The canonical contracting recursion for the non-leading theta
coefficients. -/
theorem equalCharacteristicThetaCoefficient_succ_equation (j : ℕ) :
    equalCharacteristicThetaCoefficient u (j + 1) -
        equalCharacteristicThetaGamma u (j + 1) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicThetaCoefficient u (j + 1)) =
      equalCharacteristicThetaBeta
        (equalCharacteristicThetaCoefficient u j) := by
  rw [equalCharacteristicThetaCoefficient]
  have hgamma := equalCharacteristicThetaGamma_constantCoeff u
    (j + 1) (Nat.zero_lt_succ j)
  apply (sub_eq_iff_eq_add).2
  simpa [equalCharacteristicPowerSeriesFrobenius] using
    (contractingFrobeniusEquationSolution_spec
      (equalCharacteristicCoefficientFrobenius k).toRingHom
      (equalCharacteristicThetaGamma u (j + 1))
      (equalCharacteristicThetaBeta
        (equalCharacteristicThetaCoefficient u j)) hgamma)

/-- Clearing the factor `T` gives the coefficient comparison in
`theta^phi o e_bar = e_T o theta`. -/
theorem equalCharacteristicThetaCoefficient_succ_comparison (j : ℕ) :
    PowerSeries.X * equalCharacteristicThetaCoefficient u (j + 1) -
        equalCharacteristicCompletedSourceUniformizer u ^
            (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicThetaCoefficient u (j + 1)) =
      equalCharacteristicThetaBetaNumerator
        (equalCharacteristicThetaCoefficient u j) := by
  have hrec := congrArg (fun z : (AlgebraicClosure k)⟦X⟧ ↦
      PowerSeries.X * z)
    (equalCharacteristicThetaCoefficient_succ_equation u j)
  change PowerSeries.X *
      (equalCharacteristicThetaCoefficient u (j + 1) -
        equalCharacteristicThetaGamma u (j + 1) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicThetaCoefficient u (j + 1))) =
      PowerSeries.X * equalCharacteristicThetaBeta
        (equalCharacteristicThetaCoefficient u j) at hrec
  rw [mul_sub, ← mul_assoc,
    equalCharacteristicThetaGamma_mul_X u (j + 1) (Nat.zero_lt_succ j),
    equalCharacteristicThetaBeta_mul_X] at hrec
  exact hrec

end ThetaRecursion

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Theta.ThetaSeries
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# LubinTate the equal-characteristic theta construction: the equal-characteristic theta series

The coefficient recursion of the contracting Frobenius equation produces a sequence `b_j` in the
completed maximal-unramified integer ring.  The series used in the completed theta-intertwining theorem is the
genuine sparse power series

`theta(Y) = sum_j b_j Y^(q^j)`.

This file packages that outer series as an actual `PowerSeries`; no
convergence or evaluation hypothesis is inserted into its definition.
-/

noncomputable section

open scoped PowerSeries


universe u v w

namespace LubinTate
namespace EqualCharacteristic

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable (k : Type u) [Field k] [Finite k]

/-- The predicate saying that a degree is one of the additive exponents
`q^j`, where `q = #k`. -/
def IsEqualCharacteristicAdditiveExponent (n : ℕ) : Prop :=
  ∃ j : ℕ, Nat.card k ^ j = n

/-- The unique index of an additive exponent.  It is only used under a proof
that the degree really has the required form. -/
noncomputable def equalCharacteristicAdditiveExponentIndex
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n) : ℕ :=
  Nat.find hn

omit [Field k] [Finite k] in
/-- The chosen additive exponent index realizes `n` as a power of `q`. -/
theorem equalCharacteristicAdditiveExponentIndex_spec
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n) :
    Nat.card k ^ equalCharacteristicAdditiveExponentIndex k n hn = n :=
  Nat.find_spec hn

omit [Field k] [Finite k] in
/-- The selected additive-exponent index is no larger than any index
realizing the same exponent. -/
theorem equalCharacteristicAdditiveExponentIndex_min
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n)
    (j : ℕ) (hj : Nat.card k ^ j = n) :
    equalCharacteristicAdditiveExponentIndex k n hn ≤ j :=
  Nat.find_min' hn hj

/-- The selected additive-exponent index equals every index representing
the same power.  In particular it is independent of the existence proof
used to define it. -/
theorem equalCharacteristicAdditiveExponentIndex_eq_of_pow_eq
    (n : ℕ) (hn : IsEqualCharacteristicAdditiveExponent k n)
    (j : ℕ) (hj : Nat.card k ^ j = n) :
    equalCharacteristicAdditiveExponentIndex k n hn = j := by
  apply Nat.pow_right_injective
      (Finite.one_lt_card : 2 ≤ Nat.card k)
  exact (equalCharacteristicAdditiveExponentIndex_spec k n hn).trans hj.symm

/-- The chosen index of `q ^ j` is `j`. -/
theorem equalCharacteristicAdditiveExponentIndex_pow (j : ℕ) :
    equalCharacteristicAdditiveExponentIndex k (Nat.card k ^ j) ⟨j, rfl⟩ = j := by
  exact equalCharacteristicAdditiveExponentIndex_eq_of_pow_eq
    k (Nat.card k ^ j) ⟨j, rfl⟩ j rfl

/-- Powers of the cardinality of a nontrivial finite field have unique
exponents. -/
theorem natCard_pow_injective : Function.Injective (Nat.card k ^ ·) :=
  Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card k)

/-- A power of the nontrivial finite-field cardinality is one only at exponent zero. -/
theorem natCard_pow_eq_one_iff (j : ℕ) : Nat.card k ^ j = 1 ↔ j = 0 := by
  rw [← pow_zero (Nat.card k)]
  exact (natCard_pow_injective k).eq_iff

variable {R : Type v} [CommRing R]

/-- The `q`-additive sparse power series attached to a coefficient sequence
`b`: its coefficient at `q^j` is `b_j`, and every other coefficient is zero.
-/
noncomputable def equalCharacteristicQAdditiveSeries (b : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if hn : IsEqualCharacteristicAdditiveExponent k n then
      b (equalCharacteristicAdditiveExponentIndex k n hn)
    else 0

omit [Field k] [Finite k] in
/-- The `n`th coefficient of a `q`-additive series is selected by its power index. -/
theorem equalCharacteristicQAdditiveSeries_coeff
    (b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (equalCharacteristicQAdditiveSeries k b) =
      if hn : IsEqualCharacteristicAdditiveExponent k n then
        b (equalCharacteristicAdditiveExponentIndex k n hn)
      else 0 := by
  simp [equalCharacteristicQAdditiveSeries]

/-- The coefficient at exponent `q ^ j` is the prescribed coefficient `b j`. -/
@[simp]
theorem equalCharacteristicQAdditiveSeries_coeff_pow
    (b : ℕ → R) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicQAdditiveSeries k b) = b j := by
  rw [equalCharacteristicQAdditiveSeries_coeff]
  split_ifs with h
  · rw [equalCharacteristicAdditiveExponentIndex_pow]
  · exact (h ⟨j, rfl⟩).elim

omit [Field k] [Finite k] in
/-- Coefficients away from powers of `q` vanish in a `q`-additive series. -/
theorem equalCharacteristicQAdditiveSeries_coeff_eq_zero
    (b : ℕ → R) (n : ℕ)
    (hn : ¬ IsEqualCharacteristicAdditiveExponent k n) :
    PowerSeries.coeff n (equalCharacteristicQAdditiveSeries k b) = 0 := by
  rw [equalCharacteristicQAdditiveSeries_coeff]
  simp [hn]

/-- Every `q`-additive series has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicQAdditiveSeries_constantCoeff
    (b : ℕ → R) :
    PowerSeries.constantCoeff (equalCharacteristicQAdditiveSeries k b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  apply equalCharacteristicQAdditiveSeries_coeff_eq_zero
  rintro ⟨j, hj⟩
  have hpositive : 0 < Nat.card k ^ j := pow_pos Nat.card_pos j
  omega

/-- The linear coefficient of a `q`-additive series is its zeroth parameter. -/
@[simp]
theorem equalCharacteristicQAdditiveSeries_coeff_one
    (b : ℕ → R) :
    PowerSeries.coeff 1 (equalCharacteristicQAdditiveSeries k b) = b 0 := by
  simpa using equalCharacteristicQAdditiveSeries_coeff_pow k b 0

variable {S : Type w} [CommRing S]

omit [Field k] [Finite k] in
/-- Mapping the coefficient ring maps a `q`-additive series coefficientwise.
-/
theorem equalCharacteristicQAdditiveSeries_map
    (f : R →+* S) (b : ℕ → R) :
    PowerSeries.map f (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k (fun j ↦ f (b j)) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,
    equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff]
  split_ifs <;> simp

omit [Field k] [Finite k] in
/-- Multiplication by a constant acts coefficientwise on a `q`-additive
series. -/
theorem equalCharacteristicQAdditiveSeries_C_mul
    (a : R) (b : ℕ → R) :
    PowerSeries.C a * equalCharacteristicQAdditiveSeries k b =
      equalCharacteristicQAdditiveSeries k (fun j ↦ a * b j) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul,
    equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff]
  split_ifs <;> simp

omit [Field k] [Finite k] in
/-- Addition of `q`-additive series is coefficientwise. -/
theorem equalCharacteristicQAdditiveSeries_add
    (a b : ℕ → R) :
    equalCharacteristicQAdditiveSeries k a +
        equalCharacteristicQAdditiveSeries k b =
      equalCharacteristicQAdditiveSeries k (fun j ↦ a j + b j) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff,
    equalCharacteristicQAdditiveSeries_coeff]
  split_ifs <;> simp

section FrobeniusPowers

variable {A : Type w} [CommRing A] [Algebra k A]

/-- In every algebra over the finite field `k`, raising to a `q^j`-th power
is additive.  This is the characteristic-`p` calculation used when composing
additive power series. -/
theorem add_pow_natCard_pow (a b : A) (j : ℕ) :
    (a + b) ^ (Nat.card k ^ j) =
      a ^ (Nat.card k ^ j) + b ^ (Nat.card k ^ j) := by
  let : Fintype k := Fintype.ofFinite k
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
      simpa only [FiniteField.coe_frobeniusAlgHom,
        Nat.card_eq_fintype_card] using
        map_add (FiniteField.frobeniusAlgHom k A)
          (a ^ Nat.card k ^ j) (b ^ Nat.card k ^ j)

/-- The `q`-power Frobenius on an algebra over the finite field `k`.  Unlike
the completed-unramified Frobenius used above, this raises the whole algebra
element to its `q`-th power. -/
noncomputable def equalCharacteristicCardFrobenius
    {B : Type w} [CommRing B] [Algebra k B] : B →+* B := by
  letI : Fintype k := Fintype.ofFinite k
  exact (FiniteField.frobeniusAlgHom k B).toRingHom

/-- Cardinal Frobenius raises an element to the finite-field cardinality. -/
theorem equalCharacteristicCardFrobenius_apply
    {B : Type w} [CommRing B] [Algebra k B] (x : B) :
    equalCharacteristicCardFrobenius k x = x ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  simp [equalCharacteristicCardFrobenius, Nat.card_eq_fintype_card]

/-- Frobenius on a power-series algebra is coefficient Frobenius followed by
the exponent expansion `Y ↦ Y^q`. -/
theorem powerSeries_pow_natCard_eq_expand_map_cardFrobenius
    {B : Type w} [CommRing B] [Nontrivial B] [Algebra k B]
    (f : B⟦X⟧) :
    f ^ Nat.card k =
      PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
        (PowerSeries.map (equalCharacteristicCardFrobenius k) f) := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hpchar, n, hp, hcard⟩ := FiniteField.card' k
  let : CharP k p := hpchar
  let : ExpChar k p := ExpChar.prime hp
  let : ExpChar B p :=
    expChar_of_injective_algebraMap (algebraMap k B).injective p
  have hiter :
      iterateFrobenius B p (n : ℕ) =
        equalCharacteristicCardFrobenius k := by
    ext x
    rw [equalCharacteristicCardFrobenius_apply]
    rw [Nat.card_eq_fintype_card, hcard]
    rw [show (iterateFrobenius B p (n : ℕ)) x = x ^ p ^ (n : ℕ) by
      rw [congrFun (coe_iterateFrobenius B p (n : ℕ)) x]
      rw [show (⇑(frobenius B p) : B → B) = fun y ↦ y ^ p by
        funext y
        exact frobenius_def p y]
      exact congrFun (pow_iterate p (n : ℕ)) x]
  have hmain := MvPowerSeries.map_iterateFrobenius_expand
    (R := B) p hp.ne_zero (f : MvPowerSeries Unit B) (n : ℕ)
  rw [hiter] at hmain
  change
    PowerSeries.map (equalCharacteristicCardFrobenius k)
        (PowerSeries.expand (p ^ (n : ℕ))
          (pow_ne_zero (n : ℕ) hp.ne_zero) f) =
      f ^ p ^ (n : ℕ) at hmain
  have hcardNat : Nat.card k = p ^ (n : ℕ) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hmain' :
      PowerSeries.map (equalCharacteristicCardFrobenius k)
          (PowerSeries.expand (Nat.card k) Nat.card_pos.ne' f) =
        f ^ Nat.card k := by
    simpa only [hcardNat] using hmain
  rw [← hmain']
  exact PowerSeries.map_expand (Nat.card k) Nat.card_pos.ne'
    (equalCharacteristicCardFrobenius k) f

end FrobeniusPowers

/-- Shift of a coefficient sequence induced by `Y ↦ Y^q`. -/
def equalCharacteristicQAdditiveShift (b : ℕ → R) : ℕ → R
  | 0 => 0
  | j + 1 => b j

/-- Expanding exponents by `q` shifts a `q`-additive coefficient sequence by
one place. -/
theorem equalCharacteristicQAdditiveSeries_expand
    (b : ℕ → R) :
    PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
        (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicQAdditiveShift b) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨j, rfl⟩ := hn
    cases j with
    | zero =>
        rw [pow_zero, PowerSeries.coeff_expand,
          equalCharacteristicQAdditiveSeries_coeff_one]
        have hnot : ¬ Nat.card k ∣ 1 := by
          intro h
          have hq : Nat.card k = 1 := Nat.eq_one_of_dvd_one h
          exact (Finite.one_lt_card : 1 < Nat.card k).ne hq.symm
        simp [hnot, equalCharacteristicQAdditiveShift]
    | succ j =>
        rw [equalCharacteristicQAdditiveSeries_coeff_pow]
        change PowerSeries.coeff (Nat.card k ^ (j + 1))
            (PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
              (equalCharacteristicQAdditiveSeries k b)) = b j
        calc
          _ = PowerSeries.coeff (Nat.card k * Nat.card k ^ j)
                (PowerSeries.expand (Nat.card k) Nat.card_pos.ne'
                  (equalCharacteristicQAdditiveSeries k b)) := by
              congr 2
              rw [pow_succ, Nat.mul_comm]
          _ = PowerSeries.coeff (Nat.card k ^ j)
                (equalCharacteristicQAdditiveSeries k b) :=
              PowerSeries.coeff_expand_mul (Nat.card k) Nat.card_pos.ne'
                (equalCharacteristicQAdditiveSeries k b) (Nat.card k ^ j)
          _ = b j := equalCharacteristicQAdditiveSeries_coeff_pow k b j
  · rw [PowerSeries.coeff_expand,
      equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn]
    split_ifs with hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hmexp : ¬ IsEqualCharacteristicAdditiveExponent k m := by
        rintro ⟨j, hj⟩
        apply hn
        refine ⟨j + 1, ?_⟩
        calc
          Nat.card k ^ (j + 1) = Nat.card k * Nat.card k ^ j := by
            rw [pow_succ, Nat.mul_comm]
          _ = Nat.card k * m := by rw [hj]
          _ = n := hm.symm
      have hdiv : n / Nat.card k = m := by
        rw [hm, Nat.mul_div_cancel_left m Nat.card_pos]
      rw [hdiv,
        equalCharacteristicQAdditiveSeries_coeff_eq_zero k b m hmexp]
    · rfl

/-- Taking a `q`-th power shifts the additive series and raises every
coefficient to its `q`-th power. -/
theorem equalCharacteristicQAdditiveSeries_pow_card
    [Nontrivial R] [Algebra k R] (b : ℕ → R) :
    equalCharacteristicQAdditiveSeries k b ^ Nat.card k =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicQAdditiveShift
          (fun j ↦ b j ^ Nat.card k)) := by
  rw [powerSeries_pow_natCard_eq_expand_map_cardFrobenius k,
    equalCharacteristicQAdditiveSeries_map,
    equalCharacteristicQAdditiveSeries_expand]
  congr 2
  funext j
  exact equalCharacteristicCardFrobenius_apply k (b j)

variable {k}

/-- The actual outer theta series from the completed theta-intertwining theorem. -/
noncomputable def equalCharacteristicThetaSeries
    (u : k⟦X⟧ˣ) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicThetaCoefficient u)

/-- The theta series coefficient at `q ^ j` is the `j`th theta coefficient. -/
@[simp]
theorem equalCharacteristicThetaSeries_coeff_pow
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicThetaSeries u) =
      equalCharacteristicThetaCoefficient u j := by
  exact equalCharacteristicQAdditiveSeries_coeff_pow k
    (equalCharacteristicThetaCoefficient u) j

/-- The equal-characteristic theta series has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicThetaSeries_constantCoeff
    (u : k⟦X⟧ˣ) :
    PowerSeries.constantCoeff (equalCharacteristicThetaSeries u) = 0 := by
  exact equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The zero constant coefficient makes theta a valid formal substitution.
-/
theorem equalCharacteristicThetaSeries_hasSubst
    (u : k⟦X⟧ˣ) :
    PowerSeries.HasSubst (equalCharacteristicThetaSeries u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicThetaSeries_constantCoeff u)

/-- Frobenius acts on the completed-unramified coefficients of theta. -/
noncomputable def equalCharacteristicThetaSeriesFrobenius
    (u : k⟦X⟧ˣ) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
    (equalCharacteristicThetaSeries u)

/-- Coefficientwise Frobenius of theta is the `q`-additive series of Frobenius coefficients. -/
theorem equalCharacteristicThetaSeriesFrobenius_eq_qAdditiveSeries
    (u : k⟦X⟧ˣ) :
    equalCharacteristicThetaSeriesFrobenius u =
      equalCharacteristicQAdditiveSeries k
        (fun j ↦ equalCharacteristicPowerSeriesFrobenius k
          (equalCharacteristicThetaCoefficient u j)) := by
  exact equalCharacteristicQAdditiveSeries_map k
    (equalCharacteristicPowerSeriesFrobenius k)
    (equalCharacteristicThetaCoefficient u)

/-- The Frobenius theta coefficient at `q ^ j` is Frobenius of the `j`th coefficient. -/
@[simp]
theorem equalCharacteristicThetaSeriesFrobenius_coeff_pow
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicThetaSeriesFrobenius u) =
      equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicThetaCoefficient u j) := by
  rw [equalCharacteristicThetaSeriesFrobenius_eq_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_coeff_pow]

/-- The additive Lubin--Tate series `Y^q + pi Y`, now with coefficients in
the completed maximal-unramified integer ring. -/
noncomputable def equalCharacteristicCompletedLubinTateSeries
    (pi : (AlgebraicClosure k)⟦X⟧) :
    ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  PowerSeries.X ^ Nat.card k + PowerSeries.C pi * PowerSeries.X

/-- The completed Lubin–Tate series has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicCompletedLubinTateSeries_constantCoeff
    (pi : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.constantCoeff
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi) = 0 := by
  have hq : Nat.card k ≠ 0 := Nat.card_pos.ne'
  simp [equalCharacteristicCompletedLubinTateSeries, hq]

/-- A Lubin--Tate series has zero constant coefficient and can therefore be
substituted into theta. -/
theorem equalCharacteristicCompletedLubinTateSeries_hasSubst
    (pi : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.HasSubst
      (equalCharacteristicCompletedLubinTateSeries (k := k) pi) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicCompletedLubinTateSeries_constantCoeff pi)

/-- A `q^j`-th power of `Y^q + pi Y` has exactly the two expected additive
monomials. -/
theorem equalCharacteristicCompletedLubinTateSeries_pow_card_pow
    (pi : (AlgebraicClosure k)⟦X⟧) (j : ℕ) :
    equalCharacteristicCompletedLubinTateSeries (k := k) pi ^
        (Nat.card k ^ j) =
      PowerSeries.X ^ (Nat.card k ^ (j + 1)) +
        PowerSeries.C (pi ^ (Nat.card k ^ j)) *
          PowerSeries.X ^ (Nat.card k ^ j) := by
  rw [equalCharacteristicCompletedLubinTateSeries,
    add_pow_natCard_pow k, mul_pow, map_pow]
  congr 1
  rw [← pow_mul, pow_succ, Nat.mul_comm]

/-- Coefficient form of the preceding two-monomial calculation. -/
theorem equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff
    (pi : (AlgebraicClosure k)⟦X⟧) (j n : ℕ) :
    PowerSeries.coeff n
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi ^
          (Nat.card k ^ j)) =
      (if n = Nat.card k ^ (j + 1) then 1 else 0) +
        (if n = Nat.card k ^ j then pi ^ (Nat.card k ^ j) else 0) := by
  rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow]
  simp only [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
  split_ifs <;> simp_all

/-- Coefficients obtained by substituting `Y^q + pi Y` into a `q`-additive
series. -/
def equalCharacteristicLubinTateSubstitutionCoefficient
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => b 0 * pi
  | j + 1 => b j + b (j + 1) * pi ^ (Nat.card k ^ (j + 1))

/-- Substitution into an additive series cannot create a non-additive
exponent. -/
theorem equalCharacteristicQAdditiveSeries_subst_coeff_eq_zero
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧)
    (n : ℕ) (hn : ¬ IsEqualCharacteristicAdditiveExponent k n) :
    PowerSeries.coeff n
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
          (equalCharacteristicQAdditiveSeries k b)) = 0 := by
  rw [PowerSeries.coeff_subst'
    (equalCharacteristicCompletedLubinTateSeries_hasSubst pi)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : IsEqualCharacteristicAdditiveExponent k d
  · obtain ⟨j, rfl⟩ := hd
    rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
    have hnSucc : n ≠ Nat.card k ^ (j + 1) := by
      intro h
      exact hn ⟨j + 1, h.symm⟩
    have hnSelf : n ≠ Nat.card k ^ j := by
      intro h
      exact hn ⟨j, h.symm⟩
    simp [hnSucc, hnSelf]
  · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hd]
    simp

/-- The linear coefficient after substitution is `b_0 pi`. -/
theorem equalCharacteristicQAdditiveSeries_subst_coeff_one
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.coeff 1
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
          (equalCharacteristicQAdditiveSeries k b)) = b 0 * pi := by
  rw [PowerSeries.coeff_subst'
    (equalCharacteristicCompletedLubinTateSeries_hasSubst pi),
    finsum_eq_single _ 1]
  · rw [equalCharacteristicQAdditiveSeries_coeff_one]
    have hpow : (1 : ℕ) = Nat.card k ^ 0 := by simp
    conv_lhs =>
      rhs
      rw [hpow,
        equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
    have hq : (1 : ℕ) ≠ Nat.card k :=
      ne_of_lt (Finite.one_lt_card : 1 < Nat.card k)
    simp [hq]
  · intro d hd
    by_cases hde : IsEqualCharacteristicAdditiveExponent k d
    · obtain ⟨j, rfl⟩ := hde
      rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
      have hj : j ≠ 0 := by
        intro hj
        subst j
        simp at hd
      have hSelf : (1 : ℕ) ≠ Nat.card k ^ j := by
        intro h
        exact hj ((natCard_pow_eq_one_iff k j).1 h.symm)
      have hSucc : (1 : ℕ) ≠ Nat.card k ^ (j + 1) := by
        intro h
        have : j + 1 = 0 :=
          (natCard_pow_eq_one_iff k (j + 1)).1 h.symm
        omega
      simp [hSelf, hSucc]
    · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde]
      simp

/-- At the next additive exponent, substitution receives one contribution
from the preceding `q`-power term and one from the linear term. -/
theorem equalCharacteristicQAdditiveSeries_subst_coeff_pow_succ
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) (r : ℕ) :
    PowerSeries.coeff (Nat.card k ^ (r + 1))
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
          (equalCharacteristicQAdditiveSeries k b)) =
      b r + b (r + 1) * pi ^ (Nat.card k ^ (r + 1)) := by
  rw [PowerSeries.coeff_subst'
    (equalCharacteristicCompletedLubinTateSeries_hasSubst pi)]
  let F : ℕ → (AlgebraicClosure k)⟦X⟧ := fun d ↦
    PowerSeries.coeff d (equalCharacteristicQAdditiveSeries k b) •
      PowerSeries.coeff (Nat.card k ^ (r + 1))
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi ^ d)
  change ∑ᶠ d : ℕ, F d = _
  have hsupport : Function.support F ⊆
      (({Nat.card k ^ r, Nat.card k ^ (r + 1)} : Finset ℕ) : Set ℕ) := by
    intro d hd
    change F d ≠ 0 at hd
    by_cases hde : IsEqualCharacteristicAdditiveExponent k d
    · obtain ⟨j, rfl⟩ := hde
      dsimp only [F] at hd
      rw [equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff] at hd
      by_cases hHigh : Nat.card k ^ (r + 1) = Nat.card k ^ (j + 1)
      · have hrj : r = j := by
          have := natCard_pow_injective k hHigh
          omega
        simp [hrj]
      · by_cases hLow : Nat.card k ^ (r + 1) = Nat.card k ^ j
        · have hj : j = r + 1 :=
            (natCard_pow_injective k hLow).symm
          simp [hj]
        · simp [hHigh, hLow] at hd
    · dsimp only [F] at hd
      rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde] at hd
      simp at hd
  rw [finsum_eq_sum_of_support_subset F hsupport]
  have hne : Nat.card k ^ r ≠ Nat.card k ^ (r + 1) := by
    intro h
    have := natCard_pow_injective k h
    omega
  rw [Finset.sum_pair hne]
  dsimp only [F]
  rw [equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff,
    equalCharacteristicCompletedLubinTateSeries_pow_card_pow_coeff]
  have hSelf : Nat.card k ^ (r + 1) ≠ Nat.card k ^ r := hne.symm
  have hNext : Nat.card k ^ (r + 1) ≠ Nat.card k ^ (r + 1 + 1) := by
    intro h
    have := natCard_pow_injective k h
    omega
  simp [hSelf, hNext]

/-- Formal substitution formula for a `q`-additive series. -/
theorem equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi)
        (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicLubinTateSubstitutionCoefficient pi b) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨j, rfl⟩ := hn
    cases j with
    | zero =>
        rw [pow_zero,
          equalCharacteristicQAdditiveSeries_subst_coeff_one,
          equalCharacteristicQAdditiveSeries_coeff_one]
        rfl
    | succ j =>
        rw [equalCharacteristicQAdditiveSeries_subst_coeff_pow_succ,
          equalCharacteristicQAdditiveSeries_coeff_pow]
        rfl
  · rw [equalCharacteristicQAdditiveSeries_subst_coeff_eq_zero pi b n hn,
      equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn]

/-- Coefficients obtained by applying `Y^q + pi Y` after a `q`-additive
series. -/
def equalCharacteristicLubinTatePostcompositionCoefficient
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => pi * b 0
  | j + 1 => b j ^ Nat.card k + pi * b (j + 1)

/-- Formal postcomposition formula
`(Y^q + pi Y) ∘ (Σ b_j Y^(q^j))`. -/
theorem equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries
    (pi : (AlgebraicClosure k)⟦X⟧)
    (b : ℕ → (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.subst (equalCharacteristicQAdditiveSeries k b)
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicLubinTatePostcompositionCoefficient pi b) := by
  have hsubst : PowerSeries.HasSubst
      (equalCharacteristicQAdditiveSeries k b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (equalCharacteristicQAdditiveSeries_constantCoeff k b)
  rw [equalCharacteristicCompletedLubinTateSeries,
    ← PowerSeries.smul_eq_C_mul]
  rw [PowerSeries.subst_add hsubst,
    PowerSeries.subst_pow hsubst,
    PowerSeries.subst_smul hsubst,
    PowerSeries.subst_X hsubst,
    equalCharacteristicQAdditiveSeries_pow_card k,
    PowerSeries.smul_eq_C_mul,
    equalCharacteristicQAdditiveSeries_C_mul,
    equalCharacteristicQAdditiveSeries_add]
  congr 2
  funext j
  cases j <;>
    simp [equalCharacteristicQAdditiveShift,
      equalCharacteristicLubinTatePostcompositionCoefficient]

/-- The completed theta-intertwining theorem, the second theta identity
`theta^phi o e_bar_pi = e_T o theta`.

Both sides are genuine formal substitutions.  At the linear coefficient the
claim is the semilinear unit equation `phi(b_0) = u b_0`; at every higher
`q`-power coefficient it is exactly the contracting recursion defining
`b_(j+1)`. -/
theorem equalCharacteristicThetaSeries_intertwines
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicCompletedSourceUniformizer u))
        (equalCharacteristicThetaSeriesFrobenius u) =
      PowerSeries.subst (equalCharacteristicThetaSeries u)
        (equalCharacteristicCompletedLubinTateSeries (k := k) PowerSeries.X) := by
  rw [equalCharacteristicThetaSeriesFrobenius_eq_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries,
    equalCharacteristicThetaSeries,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries]
  congr 1
  funext j
  cases j with
  | zero =>
      rw [equalCharacteristicLubinTateSubstitutionCoefficient,
        equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicThetaCoefficient_zero,
        equalCharacteristicPowerSeriesFrobenius_semilinearUnit,
        equalCharacteristicCompletedSourceUniformizer]
      have huinv :
          PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
              PowerSeries.map (algebraMap k (AlgebraicClosure k))
                ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
        rw [← map_mul]
        simp
      calc
        _ = (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
              PowerSeries.map (algebraMap k (AlgebraicClosure k))
                ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
              (equalCharacteristicSemilinearUnit (u : k⟦X⟧) _ * PowerSeries.X) := by
            ring
        _ = _ := by rw [huinv]; simp [mul_comm]
  | succ j =>
      rw [equalCharacteristicLubinTateSubstitutionCoefficient,
        equalCharacteristicLubinTatePostcompositionCoefficient]
      have h := equalCharacteristicThetaCoefficient_succ_comparison u j
      rw [equalCharacteristicThetaBetaNumerator] at h
      linear_combination -h

/-- The linear coefficient of theta is the semilinear unit constructed from
`phi(epsilon) = u * epsilon`. -/
theorem equalCharacteristicThetaSeries_coeff_one
    (u : k⟦X⟧ˣ) :
    PowerSeries.coeff 1 (equalCharacteristicThetaSeries u) =
      equalCharacteristicSemilinearUnit (u : k⟦X⟧)
        (by
          intro hzero
          have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
          apply hunit.ne_zero
          simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero) := by
  calc
    PowerSeries.coeff 1 (equalCharacteristicThetaSeries u) =
        equalCharacteristicThetaCoefficient u 0 := by
      simpa only [pow_zero] using equalCharacteristicThetaSeries_coeff_pow u 0
    _ = _ := equalCharacteristicThetaCoefficient_zero u

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Theta.ThetaUniqueness
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The Lubin–Tate endomorphism commutation law: uniqueness source for the first theta identity

This file proves the uniqueness lemma used for the first theta identity in
the equal-characteristic specialization.  The identity
`theta^phi = theta o [u]` itself is a separate required endpoint.
-/

noncomputable section

open scoped PowerSeries

namespace LubinTate
namespace EqualCharacteristic


variable {k : Type*} [Field k] [Finite k]

/-- A `q`-additive theta intertwiner is uniquely determined by its linear
coefficient.  This is the uniqueness part of the contracting Frobenius equation specialized to the
coefficient recursion used in the completed theta-intertwining theorem. -/
theorem equalCharacteristicThetaCoefficient_unique
    (u : k⟦X⟧ˣ)
    (c : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hc0 : c 0 = equalCharacteristicThetaCoefficient u 0)
    (hrec : ∀ j : ℕ,
      PowerSeries.X * c (j + 1) -
          equalCharacteristicCompletedSourceUniformizer u ^
              (Nat.card k ^ (j + 1)) *
            equalCharacteristicPowerSeriesFrobenius k (c (j + 1)) =
        equalCharacteristicThetaBetaNumerator (c j)) :
    c = equalCharacteristicThetaCoefficient u := by
  funext j
  induction j with
  | zero => exact hc0
  | succ j ih =>
      have hcleared := hrec j
      rw [ih] at hcleared
      have hgamma := equalCharacteristicThetaGamma_constantCoeff u
        (j + 1) (Nat.zero_lt_succ j)
      have hmul : PowerSeries.X *
          (c (j + 1) -
            equalCharacteristicThetaGamma u (j + 1) *
              equalCharacteristicPowerSeriesFrobenius k (c (j + 1)) -
            equalCharacteristicThetaBeta
              (equalCharacteristicThetaCoefficient u j)) = 0 := by
        rw [mul_sub, mul_sub, ← mul_assoc,
          equalCharacteristicThetaGamma_mul_X u (j + 1)
            (Nat.zero_lt_succ j),
          equalCharacteristicThetaBeta_mul_X]
        exact sub_eq_zero.mpr hcleared
      have hcontract :
          c (j + 1) =
            equalCharacteristicThetaBeta
                (equalCharacteristicThetaCoefficient u j) +
              equalCharacteristicThetaGamma u (j + 1) *
                equalCharacteristicPowerSeriesFrobenius k (c (j + 1)) := by
        apply sub_eq_zero.mp
        apply PowerSeries.X_mul_injective
        simpa [sub_eq_add_neg, add_assoc] using hmul
      have huniq := contractingFrobeniusEquationSolution_unique
        (equalCharacteristicCoefficientFrobenius k).toRingHom
        (equalCharacteristicThetaGamma u (j + 1))
        (equalCharacteristicThetaBeta
          (equalCharacteristicThetaCoefficient u j))
        (c (j + 1)) hgamma
        (by
          simpa [equalCharacteristicPowerSeriesFrobenius] using hcontract)
      simpa [equalCharacteristicThetaCoefficient] using huniq
end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectThetaSeries
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the direct-orientation theta series

This file constructs the theta series in the orientation used directly in
the completed theta-intertwining theorem: the source prime is `pi = T` and the target prime is
`bar_pi = uT`.  Thus the second identity is

`theta^φ ∘ e_T = e_(uT) ∘ theta`.

This coefficient recursion is mathematically distinct from the
constructed specialization `u⁻¹T → T`.  The first theta identity and
analytic evaluation at division points are developed in the corresponding
companion modules.
-/

noncomputable section

open scoped PowerSeries


universe u

namespace LubinTate
namespace EqualCharacteristic

variable {k : Type u} [Field k] [Finite k]

/-- The target prime `bar_pi = uT` in the completed maximal-unramified
coefficient ring. -/
noncomputable def equalCharacteristicDirectCompletedTargetUniformizer
    (u : k⟦X⟧ˣ) : (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
    PowerSeries.X

/-- The direct-orientation contracting coefficient
`gamma_j = u⁻¹ T^(q^j-1)`. -/
noncomputable def equalCharacteristicDirectThetaGamma
    (u : k⟦X⟧ˣ) (j : ℕ) : (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k))
      ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
    PowerSeries.X ^ (Nat.card k ^ j - 1)

/-- Positive-index direct theta gamma terms have zero constant coefficient. -/
theorem equalCharacteristicDirectThetaGamma_constantCoeff
    (u : k⟦X⟧ˣ) (j : ℕ) (hj : 0 < j) :
    PowerSeries.coeff 0 (equalCharacteristicDirectThetaGamma u j) = 0 := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 0 < Nat.card k ^ j - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hj.ne' hq)
  simp [equalCharacteristicDirectThetaGamma, hpow.ne']

/-- Clearing the direct gamma by the target prime `uT` gives
`T^(q^j)`. -/
theorem equalCharacteristicDirectTargetUniformizer_mul_gamma
    (u : k⟦X⟧ˣ) (j : ℕ) (hj : 0 < j) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
        equalCharacteristicDirectThetaGamma u j =
      PowerSeries.X ^ (Nat.card k ^ j) := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 1 ≤ Nat.card k ^ j :=
    (Nat.one_lt_pow hj.ne' hq).le
  have huinv :
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
    rw [← map_mul]
    simp
  rw [equalCharacteristicDirectCompletedTargetUniformizer,
    equalCharacteristicDirectThetaGamma]
  calc
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.X) *
        (PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
          PowerSeries.X ^ (Nat.card k ^ j - 1)) =
      (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (PowerSeries.X ^ (Nat.card k ^ j - 1) * PowerSeries.X) := by
          ring
    _ = PowerSeries.X ^ (Nat.card k ^ j) := by
      rw [huinv, one_mul, ← pow_succ, Nat.sub_add_cancel hpow]

/-- The direct right-hand side
`beta(b) = u⁻¹ (phi(b)-b^q)/T` of the contracting recursion. -/
noncomputable def equalCharacteristicDirectThetaBeta
    (u : k⟦X⟧ˣ) (b : (AlgebraicClosure k)⟦X⟧) :
    (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k))
      ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
    equalCharacteristicPowerSeriesTail
      (equalCharacteristicPowerSeriesFrobenius k b - b ^ Nat.card k)

/-- Clearing the direct beta by `uT` recovers its numerator
`phi(b)-b^q`. -/
theorem equalCharacteristicDirectTargetUniformizer_mul_beta
    (u : k⟦X⟧ˣ) (b : (AlgebraicClosure k)⟦X⟧) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
        equalCharacteristicDirectThetaBeta u b =
      equalCharacteristicPowerSeriesFrobenius k b - b ^ Nat.card k := by
  have huinv :
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
    rw [← map_mul]
    simp
  rw [equalCharacteristicDirectCompletedTargetUniformizer,
    equalCharacteristicDirectThetaBeta]
  calc
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.X) *
        (PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
          equalCharacteristicPowerSeriesTail
            (equalCharacteristicPowerSeriesFrobenius k b -
              b ^ Nat.card k)) =
      (PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) *
          PowerSeries.map (algebraMap k (AlgebraicClosure k))
            ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) *
        (PowerSeries.X * equalCharacteristicPowerSeriesTail
          (equalCharacteristicPowerSeriesFrobenius k b -
            b ^ Nat.card k)) := by
          ring
    _ = equalCharacteristicPowerSeriesFrobenius k b - b ^ Nat.card k := by
      rw [huinv, one_mul]
      exact equalCharacteristicThetaBeta_mul_X b

/-- Coefficients of the direct-orientation additive theta series.  Its
linear coefficient solves `phi(b₀)=u b₀`; the later coefficients are the
actual recursively constructed solutions of the contracting equations. -/
noncomputable def equalCharacteristicDirectThetaCoefficient
    (u : k⟦X⟧ˣ) : ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => equalCharacteristicSemilinearUnit (u : k⟦X⟧)
      (by
        intro hzero
        have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
        apply hunit.ne_zero
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero)
  | j + 1 =>
      contractingFrobeniusEquationSolution
        (equalCharacteristicCoefficientFrobenius k).toRingHom
        (equalCharacteristicDirectThetaGamma u (j + 1))
        (equalCharacteristicDirectThetaBeta u
          (equalCharacteristicDirectThetaCoefficient u j))

/-- The zeroth direct theta coefficient is the semilinear source unit. -/
@[simp]
theorem equalCharacteristicDirectThetaCoefficient_zero
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaCoefficient u 0 =
      equalCharacteristicSemilinearUnit (u : k⟦X⟧)
        (by
          intro hzero
          have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
          apply hunit.ne_zero
          simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero) :=
  rfl

/-- The direct contracting recursion
`b_(j+1) - gamma_(j+1) phi(b_(j+1)) = beta(b_j)`. -/
theorem equalCharacteristicDirectThetaCoefficient_succ_equation
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectThetaCoefficient u (j + 1) -
        equalCharacteristicDirectThetaGamma u (j + 1) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1)) =
      equalCharacteristicDirectThetaBeta u
        (equalCharacteristicDirectThetaCoefficient u j) := by
  rw [equalCharacteristicDirectThetaCoefficient]
  have hgamma := equalCharacteristicDirectThetaGamma_constantCoeff u
    (j + 1) (Nat.zero_lt_succ j)
  apply (sub_eq_iff_eq_add).2
  simpa [equalCharacteristicPowerSeriesFrobenius] using
    (contractingFrobeniusEquationSolution_spec
      (equalCharacteristicCoefficientFrobenius k).toRingHom
      (equalCharacteristicDirectThetaGamma u (j + 1))
      (equalCharacteristicDirectThetaBeta u
        (equalCharacteristicDirectThetaCoefficient u j)) hgamma)

/-- The coefficient comparison obtained after clearing `uT`. -/
theorem equalCharacteristicDirectThetaCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
          equalCharacteristicDirectThetaCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1)) =
      equalCharacteristicPowerSeriesFrobenius k
          (equalCharacteristicDirectThetaCoefficient u j) -
        equalCharacteristicDirectThetaCoefficient u j ^ Nat.card k := by
  have hrec := congrArg (fun z : (AlgebraicClosure k)⟦X⟧ ↦
      equalCharacteristicDirectCompletedTargetUniformizer u * z)
    (equalCharacteristicDirectThetaCoefficient_succ_equation u j)
  change equalCharacteristicDirectCompletedTargetUniformizer u *
      (equalCharacteristicDirectThetaCoefficient u (j + 1) -
        equalCharacteristicDirectThetaGamma u (j + 1) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1))) =
      equalCharacteristicDirectCompletedTargetUniformizer u *
        equalCharacteristicDirectThetaBeta u
          (equalCharacteristicDirectThetaCoefficient u j) at hrec
  rw [mul_sub, ← mul_assoc,
    equalCharacteristicDirectTargetUniformizer_mul_gamma u
      (j + 1) (Nat.zero_lt_succ j),
    equalCharacteristicDirectTargetUniformizer_mul_beta] at hrec
  exact hrec

/-- The genuine sparse outer theta series for the direct orientation
`T → uT`. -/
noncomputable def equalCharacteristicDirectThetaSeries
    (u : k⟦X⟧ˣ) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicDirectThetaCoefficient u)

/-- The direct theta coefficient at `q ^ j` is its `j`th recursive coefficient. -/
@[simp]
theorem equalCharacteristicDirectThetaSeries_coeff_pow
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicDirectThetaSeries u) =
      equalCharacteristicDirectThetaCoefficient u j :=
  equalCharacteristicQAdditiveSeries_coeff_pow k
    (equalCharacteristicDirectThetaCoefficient u) j

/-- The direct theta series has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicDirectThetaSeries_constantCoeff
    (u : k⟦X⟧ˣ) :
    PowerSeries.constantCoeff (equalCharacteristicDirectThetaSeries u) = 0 :=
  equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The direct theta series is valid as a substitution series. -/
theorem equalCharacteristicDirectThetaSeries_hasSubst
    (u : k⟦X⟧ˣ) :
    PowerSeries.HasSubst (equalCharacteristicDirectThetaSeries u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicDirectThetaSeries_constantCoeff u)

/-- Arithmetic Frobenius on every coefficient of the direct theta series. -/
noncomputable def equalCharacteristicDirectThetaSeriesFrobenius
    (u : k⟦X⟧ˣ) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
    (equalCharacteristicDirectThetaSeries u)

/-- Frobenius of direct theta is the `q`-additive series of Frobenius coefficients. -/
theorem equalCharacteristicDirectThetaSeriesFrobenius_eq_qAdditiveSeries
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaSeriesFrobenius u =
      equalCharacteristicQAdditiveSeries k
        (fun j ↦ equalCharacteristicPowerSeriesFrobenius k
          (equalCharacteristicDirectThetaCoefficient u j)) := by
  exact equalCharacteristicQAdditiveSeries_map k
    (equalCharacteristicPowerSeriesFrobenius k)
    (equalCharacteristicDirectThetaCoefficient u)

/-- Direct the completed theta-intertwining theorem second identity:
`theta^φ ∘ e_T = e_(uT) ∘ theta`. -/
theorem equalCharacteristicDirectThetaSeries_intertwines
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (equalCharacteristicDirectThetaSeriesFrobenius u) =
      PowerSeries.subst (equalCharacteristicDirectThetaSeries u)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicDirectCompletedTargetUniformizer u)) := by
  rw [equalCharacteristicDirectThetaSeriesFrobenius_eq_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries,
    equalCharacteristicDirectThetaSeries,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries]
  congr 1
  funext j
  cases j with
  | zero =>
      rw [equalCharacteristicLubinTateSubstitutionCoefficient,
        equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicDirectThetaCoefficient_zero,
        equalCharacteristicPowerSeriesFrobenius_semilinearUnit,
        equalCharacteristicDirectCompletedTargetUniformizer]
      ring
  | succ j =>
      rw [equalCharacteristicLubinTateSubstitutionCoefficient,
        equalCharacteristicLubinTatePostcompositionCoefficient]
      have h := equalCharacteristicDirectThetaCoefficient_succ_comparison u j
      linear_combination -h

/-- The direct theta series has the semilinear leading unit as its linear
coefficient. -/
theorem equalCharacteristicDirectThetaSeries_coeff_one
    (u : k⟦X⟧ˣ) :
    PowerSeries.coeff 1 (equalCharacteristicDirectThetaSeries u) =
      equalCharacteristicSemilinearUnit (u : k⟦X⟧)
        (by
          intro hzero
          have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
          apply hunit.ne_zero
          simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero) := by
  calc
    PowerSeries.coeff 1 (equalCharacteristicDirectThetaSeries u) =
        equalCharacteristicDirectThetaCoefficient u 0 := by
      simpa only [pow_zero] using
        equalCharacteristicDirectThetaSeries_coeff_pow u 0
    _ = _ := equalCharacteristicDirectThetaCoefficient_zero u

end EqualCharacteristic
end LubinTate

end

end
