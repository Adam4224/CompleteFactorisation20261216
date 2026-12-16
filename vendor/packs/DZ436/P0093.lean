-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0053
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import DZ436.P0060
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import DZ436.P0087
public import DZ436.P0058
public import DZ436.P0090
public import DZ436.P0040
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.SUnit.LogLattice
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The logarithmic lattice of `S`-units

This file develops the logarithmic lattice of `S`-units. The
finite set `S` consists of the finite places; all infinite places are
understood to belong to the set of places used in the theorem.

The first construction uses the usual reduced archimedean logarithmic
space (one infinite coordinate is omitted) together with the integral
principal-divisor coordinates at `S`.  Its image is proved directly to
be a complete `ℤ`-lattice.  The normalized, all-place logarithmic map
and its coordinate-sum-zero hyperplane are constructed below from this
lattice.
-/

noncomputable section

open IsDedekindDomain Module
open scoped Classical NumberField nonZeroDivisors


variable {K : Type*} [Field K] [NumberField K]

namespace SUnitGroup

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The reduced logarithmic space for `S`-units.  It consists of the
Dirichlet logarithmic space and one real divisor coordinate for every
finite place in `S`. -/
abbrev ReducedLogSpace :=
  NumberField.Units.dirichletUnitTheorem.logSpace K × (S → ℝ)

/-- The reduced logarithmic embedding.  At an infinite place it is the
usual multiplicity-weighted logarithm.  At a finite place it is the
integer exponent of the principal fractional ideal, regarded as a real
number. -/
noncomputable def reducedLog :
    Additive (SUnitGroup (K := K) S) →+
      ReducedLogSpace (K := K) S where
  toFun x :=
    (fun w =>
      w.1.mult *
        Real.log
          (w.1
            (((Additive.toMul x :
              SUnitGroup (K := K) S) : Kˣ) : K)),
      fun v =>
        (divisorCoordinate (K := K) S
          (Additive.toMul x) v : ℝ))
  map_zero' := by
    apply Prod.ext
    · ext w
      simp
    · ext v
      change
        (divisorCoordinate (K := K) S 1 v : ℝ) = 0
      exact_mod_cast divisorCoordinate_one (K := K) S v
  map_add' x y := by
    apply Prod.ext
    · ext w
      simp [Real.log_mul, mul_add]
    · ext v
      change
        (divisorCoordinate (K := K) S
          (Additive.toMul x * Additive.toMul y) v : ℝ) =
          (divisorCoordinate (K := K) S
            (Additive.toMul x) v : ℝ) +
          (divisorCoordinate (K := K) S
            (Additive.toMul y) v : ℝ)
      exact_mod_cast
        divisorCoordinate_mul (K := K) S
          (Additive.toMul x) (Additive.toMul y) v

/-- The normalized finite absolute value is the norm of the prime
raised to minus the corresponding principal-divisor exponent. -/
theorem adicAbv_eq_zpow_neg_divisorCoordinate
    (x : SUnitGroup (K := K) S) (v : S) :
    NumberField.HeightOneSpectrum.adicAbv K
        (v : HeightOneSpectrum (𝓞 K)) (((x : Kˣ) : K)) =
      (Ideal.absNorm
        (v : HeightOneSpectrum (𝓞 K)).asIdeal : ℝ) ^
          (-divisorCoordinate (K := K) S x v) := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def,
    valuation_eq_exp_neg_count (K := K)]
  rw [WithZeroMulInt.toNNReal_neg_apply]
  · norm_cast
  · simp

/-- The logarithm of a normalized finite absolute value is the divisor
coordinate times `-log Nv`. -/
theorem log_adicAbv_eq_neg_divisorCoordinate_mul_log_absNorm
    (x : SUnitGroup (K := K) S) (v : S) :
    Real.log
        (NumberField.HeightOneSpectrum.adicAbv K
          (v : HeightOneSpectrum (𝓞 K)) (((x : Kˣ) : K))) =
      -(divisorCoordinate (K := K) S x v : ℝ) *
        Real.log
          (Ideal.absNorm
            (v : HeightOneSpectrum (𝓞 K)).asIdeal : ℝ) := by
  rw [adicAbv_eq_zpow_neg_divisorCoordinate (K := K) S,
    Real.log_zpow]
  push_cast
  ring

/-- The `ℤ`-linear form of the reduced logarithmic embedding. -/
noncomputable def reducedLogLinearMap :
    Additive (SUnitGroup (K := K) S) →ₗ[ℤ]
      ReducedLogSpace (K := K) S :=
  (reducedLog (K := K) S).toIntLinearMap

@[simp]
theorem reducedLog_fst_fromNumberFieldUnits
    (u : (𝓞 K)ˣ) :
    (reducedLog (K := K) S
      (Additive.ofMul
        (fromNumberFieldUnits (K := K) S u))).1 =
      NumberField.Units.logEmbedding K (Additive.ofMul u) := by
  ext w
  rfl

@[simp]
theorem reducedLog_snd_fromNumberFieldUnits
    (u : (𝓞 K)ˣ) :
    (reducedLog (K := K) S
      (Additive.ofMul
        (fromNumberFieldUnits (K := K) S u))).2 = 0 := by
  ext v
  change
    (divisorCoordinate (K := K) S
      (fromNumberFieldUnits (K := K) S u) v : ℝ) = 0
  norm_cast
  have hrange :
      fromNumberFieldUnitsLinearMap (K := K) S
          (Additive.ofMul u) ∈
        LinearMap.range
          (fromNumberFieldUnitsLinearMap (K := K) S) :=
    LinearMap.mem_range_self _ _
  rw [range_fromNumberFieldUnitsLinearMap_eq_ker_divisorLinearMap
    (K := K) S] at hrange
  have hzero :=
    congrFun
      (LinearMap.mem_ker.mp hrange) v
  simpa [divisorLinearMap, divisor,
    fromNumberFieldUnitsLinearMap] using hzero

/-- The reduced logarithm vanishes precisely on the roots of unity. -/
theorem reducedLog_eq_zero_iff
    (x : Additive (SUnitGroup (K := K) S)) :
    reducedLog (K := K) S x = 0 ↔
      x ∈ AddCommGroup.torsion
        (Additive (SUnitGroup (K := K) S)) := by
  constructor
  · intro hx
    have hxdiv :
        x ∈ LinearMap.ker
          (divisorLinearMap (K := K) S) := by
      apply LinearMap.mem_ker.mpr
      ext v
      have hv := congrFun (congrArg Prod.snd hx) v
      simpa [reducedLog, divisorLinearMap, divisor] using
        (show
          (divisorCoordinate (K := K) S
            (Additive.toMul x) v : ℝ) = 0 from hv)
    rw [← range_fromNumberFieldUnitsLinearMap_eq_ker_divisorLinearMap
      (K := K) S] at hxdiv
    obtain ⟨u, hu⟩ := hxdiv
    have hxu :
        x =
          fromNumberFieldUnitsLinearMap (K := K) S u :=
      hu.symm
    have hlog :
        NumberField.Units.logEmbedding K u = 0 := by
      have hfst := congrArg Prod.fst hx
      rw [hxu] at hfst
      simpa [fromNumberFieldUnitsLinearMap] using hfst
    have hutors :
        Additive.toMul u ∈ NumberField.Units.torsion K := by
      exact
        NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mp
          hlog
    change
      Additive.toMul x ∈
        CommGroup.torsion (SUnitGroup (K := K) S)
    rw [torsion_eq_rootsOfUnity_range (K := K) S]
    refine ⟨Additive.toMul u, hutors, ?_⟩
    exact (congrArg Additive.toMul hxu).symm
  · intro hx
    change
      Additive.toMul x ∈
        CommGroup.torsion (SUnitGroup (K := K) S) at hx
    rw [torsion_eq_rootsOfUnity_range (K := K) S] at hx
    obtain ⟨u, hu, hux⟩ := hx
    have hxadd :
        x =
          Additive.ofMul
            (fromNumberFieldUnits (K := K) S u) := by
      apply Additive.toMul.injective
      exact hux.symm
    rw [hxadd]
    apply Prod.ext
    ·
      simpa using
        (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr
          hu)
    ·
      exact reducedLog_snd_fromNumberFieldUnits
        (K := K) S u

/-- The kernel of the reduced logarithmic map is the additive torsion
submodule. -/
theorem reducedLogLinearMap_ker :
    LinearMap.ker (reducedLogLinearMap (K := K) S) =
      (AddCommGroup.torsion
        (Additive (SUnitGroup (K := K) S))).toIntSubmodule := by
  ext x
  rw [LinearMap.mem_ker]
  exact reducedLog_eq_zero_iff (K := K) S x

/-- The reduced `S`-unit lattice. -/
noncomputable def reducedLogLattice :
    Submodule ℤ (ReducedLogSpace (K := K) S) :=
  LinearMap.range (reducedLogLinearMap (K := K) S)

/-- A reduced logarithmic vector in the lattice vanishes when all of its
finite coordinates have norm less than one. -/
theorem norm_reducedLog_finite_lt_one_implies_zero
    {x : Additive (SUnitGroup (K := K) S)}
    (hx :
      ‖reducedLog (K := K) S x‖ < 1) :
    (reducedLog (K := K) S x).2 = 0 := by
  ext v
  have hv :
      ‖(reducedLog (K := K) S x).2 v‖ < 1 := by
    exact
      (norm_le_pi_norm _ v).trans_lt
        ((norm_snd_le
          (reducedLog (K := K) S x)).trans_lt hx)
  change
    (divisorCoordinate (K := K) S
      (Additive.toMul x) v : ℝ) = 0
  change
    |(divisorCoordinate (K := K) S
      (Additive.toMul x) v : ℝ)| < 1 at hv
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hv
  exact_mod_cast Int.abs_lt_one_iff.mp hv

/-- The reduced logarithmic image is discrete.  Near the origin the
integral finite coordinates must vanish, reducing the assertion to the
ordinary Dirichlet unit lattice. -/
instance instDiscreteTopology_reducedLogLattice :
    DiscreteTopology (reducedLogLattice (K := K) S) := by
  classical
  let :
      DiscreteTopology
        {x :
          NumberField.Units.dirichletUnitTheorem.logSpace K //
          x ∈ NumberField.Units.unitLattice K} := by
    infer_instance
  obtain ⟨ε, hεpos, hε⟩ :=
    Metric.exists_ball_inter_eq_singleton_of_mem_discrete
      (s := (NumberField.Units.unitLattice K :
        Set
          (NumberField.Units.dirichletUnitTheorem.logSpace K)))
      DiscreteTopology.isDiscrete
      (show
        (0 :
          NumberField.Units.dirichletUnitTheorem.logSpace K) ∈
        NumberField.Units.unitLattice K by simp)
  let δ : ℝ := min ε 1
  have hδpos : 0 < δ := lt_min hεpos zero_lt_one
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨Metric.ball 0 δ, Metric.isOpen_ball, ?_⟩
  ext z
  constructor
  · intro hz
    have hzlt : ‖(z : ReducedLogSpace (K := K) S)‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    obtain ⟨x, hx⟩ := z.property
    have hxlog :
        reducedLog (K := K) S x =
          (z : ReducedLogSpace (K := K) S) := hx
    have hfin :
        (reducedLog (K := K) S x).2 = 0 := by
      apply norm_reducedLog_finite_lt_one_implies_zero
        (K := K) S
      rw [hxlog]
      exact hzlt.trans_le (min_le_right _ _)
    have hxdiv :
        x ∈ LinearMap.ker
          (divisorLinearMap (K := K) S) := by
      apply LinearMap.mem_ker.mpr
      ext v
      have hv := congrFun hfin v
      change
        divisorCoordinate (K := K) S
          (Additive.toMul x) v = 0
      have hvreal :
          (divisorCoordinate (K := K) S
            (Additive.toMul x) v : ℝ) = 0 := by
        simpa [reducedLog] using hv
      exact_mod_cast hvreal
    rw [← range_fromNumberFieldUnitsLinearMap_eq_ker_divisorLinearMap
      (K := K) S] at hxdiv
    obtain ⟨u, hu⟩ := hxdiv
    have hinf :
        NumberField.Units.logEmbedding K u =
          (z : ReducedLogSpace (K := K) S).1 := by
      rw [← hxlog, ← hu]
      simp [fromNumberFieldUnitsLinearMap]
    have hunitmem :
        NumberField.Units.logEmbedding K u ∈
          NumberField.Units.unitLattice K := by
      exact ⟨u, trivial, rfl⟩
    have hunitball :
        NumberField.Units.logEmbedding K u ∈
          Metric.ball 0 ε := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [hinf]
      exact
        (norm_fst_le
          (z : ReducedLogSpace (K := K) S)).trans_lt
            (hzlt.trans_le (min_le_left _ _))
    have hunitzero :
        NumberField.Units.logEmbedding K u = 0 := by
      have :
          NumberField.Units.logEmbedding K u ∈
            Metric.ball 0 ε ∩
              (NumberField.Units.unitLattice K :
                Set
                  (NumberField.Units.dirichletUnitTheorem.logSpace K)) :=
        ⟨hunitball, hunitmem⟩
      rw [hε] at this
      exact this
    apply Subtype.ext
    rw [← hxlog]
    apply Prod.ext
    · rw [← hu]
      simpa [fromNumberFieldUnitsLinearMap] using hunitzero
    · exact hfin
  · intro hz
    have hz0 : z = 0 := by
      simpa using hz
    subst z
    simp [Metric.mem_ball, hδpos]

/-- The integral rank of the reduced logarithmic lattice is the
Dirichlet unit rank plus the number of finite places in `S`. -/
theorem finrank_reducedLogLattice :
    Module.finrank ℤ (reducedLogLattice (K := K) S) =
      NumberField.Units.rank K + S.card := by
  let f := reducedLogLinearMap (K := K) S
  calc
    Module.finrank ℤ (reducedLogLattice (K := K) S) =
        Module.finrank ℤ
          (Additive (SUnitGroup (K := K) S) ⧸
            LinearMap.ker f) :=
      f.quotKerEquivRange.symm.finrank_eq
    _ = Module.finrank ℤ
          (Additive (SUnitGroup (K := K) S) ⧸
            (AddCommGroup.torsion
              (Additive
                (SUnitGroup (K := K) S))).toIntSubmodule) := by
      rw [show LinearMap.ker f =
        (AddCommGroup.torsion
          (Additive
            (SUnitGroup (K := K) S))).toIntSubmodule from
          reducedLogLinearMap_ker (K := K) S]
    _ = Module.finrank ℤ
          (Additive (SUnitGroup (K := K) S)) := by
      exact finrank_quotient_torsion_eq
    _ = NumberField.Units.rank K + S.card :=
      finrank (K := K) S

/-- The reduced logarithmic space has dimension equal to the Dirichlet
unit rank plus the number of finite places in `S`. -/
theorem finrank_reducedLogSpace :
    Module.finrank ℝ (ReducedLogSpace (K := K) S) =
      NumberField.Units.rank K + S.card := by
  classical
  simp [NumberField.Units.rank]

/-- The reduced logarithmic lattice spans its whole real ambient
space. -/
theorem reducedLogLattice_span_eq_top :
    Submodule.span ℝ
      (reducedLogLattice (K := K) S :
        Set (ReducedLogSpace (K := K) S)) = ⊤ := by
  classical
  let :
      DiscreteTopology
        (Submodule.span ℤ
          (reducedLogLattice (K := K) S :
            Set (ReducedLogSpace (K := K) S))) := by
    rw [Submodule.span_eq]
    infer_instance
  apply Submodule.eq_top_of_finrank_eq
  change
    Set.finrank ℝ
      (reducedLogLattice (K := K) S :
        Set (ReducedLogSpace (K := K) S)) =
      Module.finrank ℝ (ReducedLogSpace (K := K) S)
  calc
    Set.finrank ℝ
        (reducedLogLattice (K := K) S :
          Set (ReducedLogSpace (K := K) S)) =
        Set.finrank ℤ
          (reducedLogLattice (K := K) S :
            Set (ReducedLogSpace (K := K) S)) :=
      Real.finrank_eq_int_finrank_of_discrete inferInstance
    _ = Module.finrank ℤ
          (reducedLogLattice (K := K) S) := by
      rw [Set.finrank, Submodule.span_eq]
    _ = NumberField.Units.rank K + S.card :=
      finrank_reducedLogLattice (K := K) S
    _ = Module.finrank ℝ
          (ReducedLogSpace (K := K) S) :=
      (finrank_reducedLogSpace (K := K) S).symm

/-- The reduced logarithmic image of the `S`-units is a complete
`ℤ`-lattice. -/
instance instIsZLattice_reducedLogLattice :
    IsZLattice ℝ (reducedLogLattice (K := K) S) where
  span_top := reducedLogLattice_span_eq_top (K := K) S

section FullLogarithmicSpace

/-- The places occurring in the `S`-unit theorem: every infinite place
and the finite places belonging to `S`. -/
abbrev LogPlace :=
  NumberField.InfinitePlace K ⊕ S

/-- The ambient real coordinate space indexed by all places occurring
in the `S`-unit theorem. -/
abbrev FullLogSpace :=
  LogPlace (K := K) S → ℝ

/-- Sum of all logarithmic coordinates. -/
noncomputable def coordinateSum :
    FullLogSpace (K := K) S →ₗ[ℝ] ℝ where
  toFun z := ∑ p, z p
  map_add' x y := by
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    change
      (∑ p : LogPlace (K := K) S, c * x p) =
        c * ∑ p : LogPlace (K := K) S, x p
    rw [Finset.mul_sum]

/-- The coordinate-sum-zero hyperplane in the full logarithmic
space. -/
abbrev LogHyperplane :=
  LinearMap.ker (coordinateSum (K := K) S)

/-- The normalized logarithmic absolute-value map at all places in the
`S`-unit theorem. -/
noncomputable def fullLogAmbient :
    Additive (SUnitGroup (K := K) S) →+
      FullLogSpace (K := K) S where
  toFun x p :=
    match p with
    | Sum.inl w =>
        w.mult *
          Real.log
            (w
              (((Additive.toMul x :
                SUnitGroup (K := K) S) : Kˣ) : K))
    | Sum.inr v =>
        Real.log
          (NumberField.HeightOneSpectrum.adicAbv K
            (v : HeightOneSpectrum (𝓞 K))
            (((Additive.toMul x :
              SUnitGroup (K := K) S) : Kˣ) : K))
  map_zero' := by
    ext p
    cases p <;> simp
  map_add' x y := by
    ext p
    cases p <;> simp [Real.log_mul, mul_add]

@[simp]
theorem fullLogAmbient_infinite
    (x : Additive (SUnitGroup (K := K) S))
    (w : NumberField.InfinitePlace K) :
    fullLogAmbient (K := K) S x (Sum.inl w) =
      w.mult *
        Real.log
          (w
            (((Additive.toMul x :
              SUnitGroup (K := K) S) : Kˣ) : K)) :=
  rfl

@[simp]
theorem fullLogAmbient_finite
    (x : Additive (SUnitGroup (K := K) S)) (v : S) :
    fullLogAmbient (K := K) S x (Sum.inr v) =
      Real.log
        (NumberField.HeightOneSpectrum.adicAbv K
          (v : HeightOneSpectrum (𝓞 K))
          (((Additive.toMul x :
            SUnitGroup (K := K) S) : Kˣ) : K)) :=
  rfl

/-- An `S`-unit has normalized finite absolute value one outside `S`. -/
theorem adicAbv_eq_one_of_not_mem
    (x : SUnitGroup (K := K) S)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    NumberField.HeightOneSpectrum.adicAbv K v
        (((x : Kˣ) : K)) = 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def,
    x.property v hv]
  simp

/-- For an `S`-unit the finite part of the global product formula is
the product over the finite places in `S`. -/
theorem finprod_finitePlace_eq_prod_adicAbv
    (x : SUnitGroup (K := K) S) :
    (∏ᶠ w : NumberField.FinitePlace K,
        w (((x : Kˣ) : K))) =
      ∏ v : S,
        NumberField.HeightOneSpectrum.adicAbv K
          (v : HeightOneSpectrum (𝓞 K))
          (((x : Kˣ) : K)) := by
  rw [← finprod_comp_equiv
    NumberField.FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw
    [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
      NumberField.FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def]
  rw [finprod_eq_prod_of_mulSupport_subset
    (s := S)]
  · exact
      (Finset.prod_coe_sort
        (s := S)
        (f := fun v : HeightOneSpectrum (𝓞 K) =>
          (NumberField.HeightOneSpectrum.adicAbv K v
            (((x : Kˣ) : K))))).symm
  · intro v hv
    by_contra hnot
    apply hv
    simp [x.property v hnot]

/-- Logarithmic form of the product formula, restricted to the places
of the `S`-unit theorem. -/
theorem sum_log_absoluteValues_eq_zero
    (x : SUnitGroup (K := K) S) :
    (∑ w : NumberField.InfinitePlace K,
        w.mult * Real.log (w (((x : Kˣ) : K)))) +
      ∑ v : S,
        Real.log
          (NumberField.HeightOneSpectrum.adicAbv K
            (v : HeightOneSpectrum (𝓞 K))
            (((x : Kˣ) : K))) = 0 := by
  have hx0 : (((x : Kˣ) : K)) ≠ 0 :=
    Units.ne_zero (x : Kˣ)
  have hprod := NumberField.prod_abs_eq_one hx0
  rw [finprod_finitePlace_eq_prod_adicAbv
    (K := K) S x] at hprod
  calc
    (∑ w : NumberField.InfinitePlace K,
        w.mult * Real.log (w (((x : Kˣ) : K)))) +
      ∑ v : S,
        Real.log
          (NumberField.HeightOneSpectrum.adicAbv K
            (v : HeightOneSpectrum (𝓞 K))
            (((x : Kˣ) : K))) =
        Real.log
            (∏ w : NumberField.InfinitePlace K,
              w (((x : Kˣ) : K)) ^ w.mult) +
          Real.log
            (∏ v : S,
              NumberField.HeightOneSpectrum.adicAbv K
                (v : HeightOneSpectrum (𝓞 K))
                (((x : Kˣ) : K))) := by
      congr 1
      · rw [Real.log_prod]
        · apply Finset.sum_congr rfl
          intro w _
          rw [Real.log_pow]
        · intro w _
          exact pow_ne_zero _ ((w.pos_iff.mpr hx0).ne')
      · rw [Real.log_prod]
        intro v _
        exact
          ((NumberField.HeightOneSpectrum.adicAbv K
            (v : HeightOneSpectrum (𝓞 K))).pos_iff.mpr hx0).ne'
    _ = Real.log
        ((∏ w : NumberField.InfinitePlace K,
            w (((x : Kˣ) : K)) ^ w.mult) *
          ∏ v : S,
            NumberField.HeightOneSpectrum.adicAbv K
              (v : HeightOneSpectrum (𝓞 K))
              (((x : Kˣ) : K))) := by
      rw [Real.log_mul]
      · exact Finset.prod_ne_zero_iff.mpr fun w _ ↦
          pow_ne_zero _ ((w.pos_iff.mpr hx0).ne')
      · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
          ((NumberField.HeightOneSpectrum.adicAbv K
            (v : HeightOneSpectrum (𝓞 K))).pos_iff.mpr hx0).ne'
    _ = 0 := by
      rw [hprod, Real.log_one]

theorem fullLogAmbient_mem_logHyperplane
    (x : Additive (SUnitGroup (K := K) S)) :
    fullLogAmbient (K := K) S x ∈
      LogHyperplane (K := K) S := by
  apply LinearMap.mem_ker.mpr
  change
    ∑ p : LogPlace (K := K) S,
      fullLogAmbient (K := K) S x p = 0
  rw [Fintype.sum_sum_type]
  exact
    sum_log_absoluteValues_eq_zero (K := K) S
      (Additive.toMul x)

/-- The normalized all-place logarithmic map with codomain restricted
to the coordinate-sum-zero hyperplane. -/
noncomputable def fullLog :
    Additive (SUnitGroup (K := K) S) →+
      LogHyperplane (K := K) S :=
  (fullLogAmbient (K := K) S).codRestrict
    (LogHyperplane (K := K) S)
    (fullLogAmbient_mem_logHyperplane (K := K) S)

/-- The nonzero scale converting an integral divisor coordinate into
the logarithm of the corresponding normalized finite absolute value. -/
noncomputable def finiteLogWeight (v : S) : ℝ :=
  -Real.log
    (Ideal.absNorm
      (v : HeightOneSpectrum (𝓞 K)).asIdeal : ℝ)

theorem finiteLogWeight_ne_zero (v : S) :
    finiteLogWeight (K := K) S v ≠ 0 := by
  have hNv :
      (1 : ℝ) <
        (Ideal.absNorm
          (v : HeightOneSpectrum (𝓞 K)).asIdeal : ℝ) := by
    exact_mod_cast
      NumberField.HeightOneSpectrum.one_lt_absNorm
        (v : HeightOneSpectrum (𝓞 K))
  exact neg_ne_zero.mpr (ne_of_gt (Real.log_pos hNv))

/-- Forget the distinguished infinite coordinate and divide the finite
logarithmic coordinates by their nonzero normalizing weights. -/
noncomputable def forgetDistinguishedLog :
    LogHyperplane (K := K) S →ₗ[ℝ]
      ReducedLogSpace (K := K) S where
  toFun z :=
    (fun w => (z : FullLogSpace (K := K) S) (Sum.inl w.1),
      fun v =>
        (z : FullLogSpace (K := K) S) (Sum.inr v) /
          finiteLogWeight (K := K) S v)
  map_add' x y := by
    apply Prod.ext
    · ext w
      rfl
    · ext v
      simp [add_div]
  map_smul' c x := by
    apply Prod.ext
    · ext w
      rfl
    · ext v
      change
        (c *
            (x : FullLogSpace (K := K) S) (Sum.inr v)) /
            finiteLogWeight (K := K) S v =
          c *
            ((x : FullLogSpace (K := K) S) (Sum.inr v) /
              finiteLogWeight (K := K) S v)
      ring

/-- Forgetting the distinguished logarithmic coordinate is injective on
the product-formula hyperplane. -/
theorem forgetDistinguishedLog_injective :
    Function.Injective (forgetDistinguishedLog (K := K) S) := by
  intro x y hxy
  have hinf :
      ∀ w :
          {w : NumberField.InfinitePlace K //
            w ≠
              NumberField.Units.dirichletUnitTheorem.w₀},
        (x : FullLogSpace (K := K) S) (Sum.inl w.1) =
          (y : FullLogSpace (K := K) S) (Sum.inl w.1) := by
    intro w
    exact congrFun (congrArg Prod.fst hxy) w
  have hfin :
      ∀ v : S,
        (x : FullLogSpace (K := K) S) (Sum.inr v) =
          (y : FullLogSpace (K := K) S) (Sum.inr v) := by
    intro v
    have hv := congrFun (congrArg Prod.snd hxy) v
    exact
      (div_left_inj'
        (finiteLogWeight_ne_zero (K := K) S v)).mp hv
  apply Subtype.ext
  funext p
  cases p with
  | inr v => exact hfin v
  | inl w =>
      by_cases hw :
          w =
            NumberField.Units.dirichletUnitTheorem.w₀
      · subst w
        have hxsum :
            (x : FullLogSpace (K := K) S)
                (Sum.inl
                  NumberField.Units.dirichletUnitTheorem.w₀) +
                (∑ v :
                    {w : NumberField.InfinitePlace K //
                      w ≠
                        NumberField.Units.dirichletUnitTheorem.w₀},
                  (x : FullLogSpace (K := K) S)
                    (Sum.inl v.1)) +
              ∑ v : S,
                (x : FullLogSpace (K := K) S)
                  (Sum.inr v) = 0 := by
          have hxker := LinearMap.mem_ker.mp x.property
          change
            ∑ p : LogPlace (K := K) S,
              (x : FullLogSpace (K := K) S) p = 0 at hxker
          rw [Fintype.sum_sum_type,
            Fintype.sum_eq_add_sum_subtype_ne _
              NumberField.Units.dirichletUnitTheorem.w₀] at hxker
          exact hxker
        have hysum :
            (y : FullLogSpace (K := K) S)
                (Sum.inl
                  NumberField.Units.dirichletUnitTheorem.w₀) +
                (∑ v :
                    {w : NumberField.InfinitePlace K //
                      w ≠
                        NumberField.Units.dirichletUnitTheorem.w₀},
                  (y : FullLogSpace (K := K) S)
                    (Sum.inl v.1)) +
              ∑ v : S,
                (y : FullLogSpace (K := K) S)
                  (Sum.inr v) = 0 := by
          have hyker := LinearMap.mem_ker.mp y.property
          change
            ∑ p : LogPlace (K := K) S,
              (y : FullLogSpace (K := K) S) p = 0 at hyker
          rw [Fintype.sum_sum_type,
            Fintype.sum_eq_add_sum_subtype_ne _
              NumberField.Units.dirichletUnitTheorem.w₀] at hyker
          exact hyker
        have hsuminf :
            (∑ v :
                {w : NumberField.InfinitePlace K //
                  w ≠
                    NumberField.Units.dirichletUnitTheorem.w₀},
              (x : FullLogSpace (K := K) S)
                (Sum.inl v.1)) =
              ∑ v :
                {w : NumberField.InfinitePlace K //
                  w ≠
                    NumberField.Units.dirichletUnitTheorem.w₀},
                (y : FullLogSpace (K := K) S)
                  (Sum.inl v.1) := by
          apply Finset.sum_congr rfl
          intro v _
          exact hinf v
        have hsumfin :
            (∑ v : S,
              (x : FullLogSpace (K := K) S)
                (Sum.inr v)) =
              ∑ v : S,
                (y : FullLogSpace (K := K) S)
                  (Sum.inr v) := by
          apply Finset.sum_congr rfl
          intro v _
          exact hfin v
        linarith
      · exact hinf ⟨w, hw⟩

/-- Every reduced logarithmic vector has a lift to the product-formula
hyperplane. -/
theorem forgetDistinguishedLog_surjective :
    Function.Surjective (forgetDistinguishedLog (K := K) S) := by
  intro z
  let completed : FullLogSpace (K := K) S :=
    fun p =>
      match p with
      | Sum.inl w =>
          if hw :
              w =
                NumberField.Units.dirichletUnitTheorem.w₀ then
            -(∑ v :
                {w : NumberField.InfinitePlace K //
                  w ≠
                    NumberField.Units.dirichletUnitTheorem.w₀},
                z.1 v) -
              ∑ v : S,
                finiteLogWeight (K := K) S v * z.2 v
          else
            z.1 ⟨w, hw⟩
      | Sum.inr v =>
          finiteLogWeight (K := K) S v * z.2 v
  have hcompleted :
      completed ∈ LogHyperplane (K := K) S := by
    apply LinearMap.mem_ker.mpr
    change
      ∑ p : LogPlace (K := K) S, completed p = 0
    rw [Fintype.sum_sum_type,
      Fintype.sum_eq_add_sum_subtype_ne _
        NumberField.Units.dirichletUnitTheorem.w₀]
    have hw0 :
        completed
            (Sum.inl
              NumberField.Units.dirichletUnitTheorem.w₀) =
          -(∑ v :
              {w : NumberField.InfinitePlace K //
                w ≠
                  NumberField.Units.dirichletUnitTheorem.w₀},
              z.1 v) -
            ∑ v : S,
              finiteLogWeight (K := K) S v * z.2 v := by
      simp [completed]
    have hinf :
        (∑ v :
            {w : NumberField.InfinitePlace K //
              w ≠
                NumberField.Units.dirichletUnitTheorem.w₀},
          completed (Sum.inl v.1)) =
          ∑ v :
            {w : NumberField.InfinitePlace K //
              w ≠
                NumberField.Units.dirichletUnitTheorem.w₀},
            z.1 v := by
      apply Finset.sum_congr rfl
      intro v _
      simp [completed, v.property]
    have hfin :
        (∑ v : S, completed (Sum.inr v)) =
          ∑ v : S,
            finiteLogWeight (K := K) S v * z.2 v := by
      rfl
    rw [hw0, hinf, hfin]
    ring
  let y : LogHyperplane (K := K) S :=
    ⟨completed, hcompleted⟩
  refine ⟨y, ?_⟩
  apply Prod.ext
  · ext w
    simp [forgetDistinguishedLog, y, completed, w.property]
  · ext v
    simp [forgetDistinguishedLog, y, completed,
      finiteLogWeight_ne_zero (K := K) S v]

/-- Removing the distinguished infinite coordinate and rescaling the
finite coordinates is a real linear equivalence. -/
noncomputable def logHyperplaneEquivReduced :
    LogHyperplane (K := K) S ≃ₗ[ℝ]
      ReducedLogSpace (K := K) S :=
  LinearEquiv.ofBijective
    (forgetDistinguishedLog (K := K) S)
    ⟨forgetDistinguishedLog_injective (K := K) S,
      forgetDistinguishedLog_surjective (K := K) S⟩

/-- Under the coordinate equivalence, the normalized all-place
logarithm is exactly the reduced logarithm. -/
theorem logHyperplaneEquivReduced_fullLog
    (x : Additive (SUnitGroup (K := K) S)) :
    logHyperplaneEquivReduced (K := K) S
        (fullLog (K := K) S x) =
      reducedLog (K := K) S x := by
  apply Prod.ext
  · ext w
    rfl
  · ext v
    have hlog :
        Real.log
          (Ideal.absNorm
            (v : HeightOneSpectrum (𝓞 K)).asIdeal : ℝ) ≠ 0 :=
      neg_ne_zero.mp
        (finiteLogWeight_ne_zero (K := K) S v)
    change
      Real.log
          (NumberField.HeightOneSpectrum.adicAbv K
            (v : HeightOneSpectrum (𝓞 K))
            (((Additive.toMul x :
              SUnitGroup (K := K) S) : Kˣ) : K)) /
          finiteLogWeight (K := K) S v =
        (divisorCoordinate (K := K) S
          (Additive.toMul x) v : ℝ)
    rw [log_adicAbv_eq_neg_divisorCoordinate_mul_log_absNorm
      (K := K) S]
    dsimp [finiteLogWeight]
    field_simp [hlog]

/-- The kernel of the normalized all-place logarithm is the group of
roots of unity. -/
theorem fullLog_eq_zero_iff
    (x : Additive (SUnitGroup (K := K) S)) :
    fullLog (K := K) S x = 0 ↔
      x ∈ AddCommGroup.torsion
        (Additive (SUnitGroup (K := K) S)) := by
  rw [← reducedLog_eq_zero_iff (K := K) S]
  constructor
  · intro hx
    have := congrArg
      (logHyperplaneEquivReduced (K := K) S) hx
    simpa [logHyperplaneEquivReduced_fullLog] using this
  · intro hx
    apply (logHyperplaneEquivReduced (K := K) S).injective
    rw [logHyperplaneEquivReduced_fullLog, hx, map_zero]

/-- The coordinate equivalence as a continuous linear equivalence
(both spaces are finite-dimensional). -/
noncomputable def logHyperplaneContinuousEquivReduced :
    LogHyperplane (K := K) S ≃L[ℝ]
      ReducedLogSpace (K := K) S :=
  (logHyperplaneEquivReduced (K := K) S).toContinuousLinearEquiv

/-- The complete lattice in the coordinate-sum-zero hyperplane. -/
noncomputable def fullLogLattice :
    Submodule ℤ (LogHyperplane (K := K) S) :=
  ZLattice.comap ℝ
    (reducedLogLattice (K := K) S)
    (logHyperplaneContinuousEquivReduced
      (K := K) S).toLinearMap

/-- The complete lattice just defined is exactly the image of the
normalized all-place logarithmic map. -/
theorem fullLogLattice_eq_range :
    fullLogLattice (K := K) S =
      LinearMap.range
        (fullLog (K := K) S).toIntLinearMap := by
  ext z
  constructor
  · intro hz
    change
      logHyperplaneEquivReduced (K := K) S z ∈
        reducedLogLattice (K := K) S at hz
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, ?_⟩
    apply (logHyperplaneEquivReduced (K := K) S).injective
    change
      logHyperplaneEquivReduced (K := K) S
          (fullLog (K := K) S x) =
        logHyperplaneEquivReduced (K := K) S z
    rw [logHyperplaneEquivReduced_fullLog]
    exact hx
  · rintro ⟨x, rfl⟩
    change
      logHyperplaneEquivReduced (K := K) S
          (fullLog (K := K) S x) ∈
        reducedLogLattice (K := K) S
    rw [logHyperplaneEquivReduced_fullLog]
    exact LinearMap.mem_range_self _ x

instance instDiscreteTopology_fullLogLattice :
    DiscreteTopology (fullLogLattice (K := K) S) :=
  by
    change
      DiscreteTopology
        (ZLattice.comap ℝ
          (reducedLogLattice (K := K) S)
          (logHyperplaneContinuousEquivReduced
            (K := K) S).toLinearMap)
    infer_instance

/-- The image of the normalized all-place logarithmic embedding is a
complete `ℤ`-lattice in the coordinate-sum-zero hyperplane. -/
instance instIsZLattice_fullLogLattice :
    IsZLattice ℝ (fullLogLattice (K := K) S) :=
  by
    change
      IsZLattice ℝ
        (ZLattice.comap ℝ
          (reducedLogLattice (K := K) S)
          (logHyperplaneContinuousEquivReduced
            (K := K) S).toLinearMap)
    infer_instance

end FullLogarithmicSpace

section Decomposition

/-- The logarithmic rank: the number of places in the
`S`-unit theorem minus one. -/
def logRank : ℕ :=
  Fintype.card (NumberField.InfinitePlace K) + S.card - 1

/-- The additive realization of the roots of unity of `K`. -/
abbrev RootsOfUnityAdditive :=
  (NumberField.Units.torsion K).toAddSubgroup.toIntSubmodule

/-- The additive torsion submodule of the `S`-unit group. -/
abbrev TorsionAdditive :=
  Submodule.torsion ℤ
    (Additive (SUnitGroup (K := K) S))

theorem torsionAdditive_eq :
    TorsionAdditive (K := K) S =
      (AddCommGroup.torsion
        (Additive
          (SUnitGroup (K := K) S))).toIntSubmodule := by
  apply Submodule.toAddSubgroup_injective
  rw [Submodule.torsion_int,
    AddSubgroup.toIntSubmodule_toAddSubgroup]

/-- The torsion-free quotient of the additive `S`-unit group. -/
abbrev FreeQuotient :=
  Additive (SUnitGroup (K := K) S) ⧸
    TorsionAdditive (K := K) S

local instance instModuleFinite_additiveSUnit :
    Module.Finite ℤ (Additive (SUnitGroup (K := K) S)) :=
  moduleFinite (K := K) S

local instance instModule_freeQuotient :
    Module ℤ (FreeQuotient (K := K) S) :=
  Submodule.Quotient.module
    (TorsionAdditive (K := K) S)

local instance instModuleFinite_freeQuotient :
    Module.Finite ℤ (FreeQuotient (K := K) S) :=
  Module.Finite.quotient ℤ
    (TorsionAdditive (K := K) S)

local instance instModuleFree_freeQuotient :
    Module.Free ℤ (FreeQuotient (K := K) S) :=
  Module.free_of_finite_type_torsion_free'

/-- The free quotient has rank `#S - 1`, where `S` here includes all
infinite places. -/
theorem finrank_freeQuotient :
    Module.finrank ℤ (FreeQuotient (K := K) S) =
      logRank (K := K) S := by
  calc
    Module.finrank ℤ (FreeQuotient (K := K) S) =
        Module.finrank ℤ
          (Additive (SUnitGroup (K := K) S)) := by
      exact finrank_quotient_eq_of_le_torsion le_rfl
    _ = NumberField.Units.rank K + S.card :=
      finrank (K := K) S
    _ = logRank (K := K) S := by
      rw [NumberField.Units.rank]
      dsimp [logRank]
      have hpos :
          0 <
            Fintype.card
              (NumberField.InfinitePlace K) :=
        Fintype.card_pos
      omega

/-- A basis of the free quotient, indexed by its logarithmic rank. -/
noncomputable def basisFreeQuotient :
    Basis (Fin (logRank (K := K) S)) ℤ
      (FreeQuotient (K := K) S) :=
  Basis.reindex
    (Module.Free.chooseBasis ℤ
      (FreeQuotient (K := K) S))
    (Fintype.equivOfCardEq <| by
      rw [← Module.finrank_eq_card_chooseBasisIndex,
        finrank_freeQuotient (K := K) S,
        Fintype.card_fin])

/-- The ordinary roots of unity map linearly and bijectively onto the
torsion in the `S`-unit group. -/
noncomputable def rootsOfUnityEquivTorsion :
    RootsOfUnityAdditive (K := K) ≃ₗ[ℤ]
      TorsionAdditive (K := K) S := by
  let f :
      RootsOfUnityAdditive (K := K) →ₗ[ℤ]
        TorsionAdditive (K := K) S :=
    ((fromNumberFieldUnitsLinearMap (K := K) S).domRestrict
      (RootsOfUnityAdditive (K := K))).codRestrict
        (TorsionAdditive (K := K) S) fun u => by
          rw [torsionAdditive_eq (K := K) S]
          change
            Additive.toMul
                (fromNumberFieldUnitsLinearMap (K := K) S
                  (u :
                    Additive (𝓞 K)ˣ)) ∈
              CommGroup.torsion
                (SUnitGroup (K := K) S)
          rw [torsion_eq_rootsOfUnity_range (K := K) S]
          refine
            ⟨Additive.toMul
                (u : Additive (𝓞 K)ˣ), ?_, rfl⟩
          exact u.property
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply fromNumberFieldUnitsLinearMap_injective
      (K := K) S
    exact congrArg Subtype.val hxy
  · intro y
    have hyadd :
        (y :
          Additive (SUnitGroup (K := K) S)) ∈
          AddCommGroup.torsion
            (Additive (SUnitGroup (K := K) S)) := by
      have hy' :
          (y :
            Additive (SUnitGroup (K := K) S)) ∈
            (AddCommGroup.torsion
              (Additive
                (SUnitGroup (K := K) S))).toIntSubmodule := by
        rw [← torsionAdditive_eq (K := K) S]
        exact y.property
      exact hy'
    have hy :
        Additive.toMul
            (y :
              Additive (SUnitGroup (K := K) S)) ∈
          CommGroup.torsion
            (SUnitGroup (K := K) S) :=
      hyadd
    rw [torsion_eq_rootsOfUnity_range (K := K) S] at hy
    obtain ⟨u, hu, huy⟩ := hy
    let x : RootsOfUnityAdditive (K := K) :=
      ⟨Additive.ofMul u, hu⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    exact huy

/-- A linear section of the quotient by torsion.  It exists because
the quotient is a free, hence projective, `ℤ`-module. -/
 noncomputable def torsionQuotientSection :
    FreeQuotient (K := K) S →ₗ[ℤ]
      Additive (SUnitGroup (K := K) S) :=
  (Module.projective_lifting_property
    (TorsionAdditive (K := K) S).mkQ
    LinearMap.id
    (TorsionAdditive (K := K) S).mkQ_surjective).choose

 theorem torsionQuotientSection_spec :
    (TorsionAdditive (K := K) S).mkQ.comp
        (torsionQuotientSection (K := K) S) =
      LinearMap.id :=
  (Module.projective_lifting_property
    (TorsionAdditive (K := K) S).mkQ
    LinearMap.id
    (TorsionAdditive (K := K) S).mkQ_surjective).choose_spec

/-- Splitting the exact sequence consisting of torsion, the `S`-unit
group, and its torsion-free quotient. -/
 noncomputable def torsionProdFreeQuotientEquiv :
    Additive (SUnitGroup (K := K) S) ≃ₗ[ℤ]
      TorsionAdditive (K := K) S ×
        FreeQuotient (K := K) S :=
  (lequivProdOfRightSplitExact
    (TorsionAdditive (K := K) S).injective_subtype
    (by
      rw [Submodule.range_subtype, Submodule.ker_mkQ])
    (torsionQuotientSection_spec (K := K) S)).symm

/-- **`S`-unit theorem, decomposition form.**  Additively, the
`S`-unit group is the product of the roots of unity and a free
`ℤ`-module of rank `#S - 1`. -/
noncomputable def decompositionLinearEquiv :
    Additive (SUnitGroup (K := K) S) ≃ₗ[ℤ]
      RootsOfUnityAdditive (K := K) ×
        (Fin (logRank (K := K) S) →₀ ℤ) :=
  (torsionProdFreeQuotientEquiv (K := K) S).trans
    ((rootsOfUnityEquivTorsion (K := K) S).symm.prodCongr
      (basisFreeQuotient (K := K) S).repr)

/-- The multiplicative realization of the additive roots-of-unity
submodule is canonically the usual group `μ(K)`. -/
noncomputable def multiplicativeRootsOfUnityEquiv :
    Multiplicative (RootsOfUnityAdditive (K := K)) ≃*
      NumberField.Units.torsion K where
  toFun x :=
    ⟨Additive.toMul
      ((Multiplicative.toAdd x :
        RootsOfUnityAdditive (K := K)) :
        Additive (𝓞 K)ˣ),
      (Multiplicative.toAdd x :
        RootsOfUnityAdditive (K := K)).property⟩
  invFun u :=
    Multiplicative.ofAdd
      (⟨Additive.ofMul (u : (𝓞 K)ˣ), u.property⟩ :
        RootsOfUnityAdditive (K := K))
  left_inv x := by
    rfl
  right_inv u := by
    rfl
  map_mul' x y := by
    rfl

/-- **`S`-unit theorem, group form.**

Writing `S` for all infinite places together with the supplied finite
places, the `S`-unit group is `μ(K) × ℤ^(#S-1)`. -/
noncomputable def decomposition :
    SUnitGroup (K := K) S ≃*
      NumberField.Units.torsion K ×
        Multiplicative
          (Fin (logRank (K := K) S) →₀ ℤ) :=
  (AddEquiv.toMultiplicativeRight
      (decompositionLinearEquiv
        (K := K) S).toAddEquiv).trans
    (((MulEquiv.prodMultiplicative
        (RootsOfUnityAdditive (K := K))
        (Fin (logRank (K := K) S) →₀ ℤ)) :
        Multiplicative
            (RootsOfUnityAdditive (K := K) ×
              (Fin (logRank (K := K) S) →₀ ℤ)) ≃*
          Multiplicative (RootsOfUnityAdditive (K := K)) ×
            Multiplicative
              (Fin (logRank (K := K) S) →₀ ℤ)).trans
      ((multiplicativeRootsOfUnityEquiv
        (K := K)).prodCongr
          (MulEquiv.refl
            (Multiplicative
              (Fin (logRank (K := K) S) →₀ ℤ)))))

end Decomposition

end SUnitGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.SUnit.GaloisAction
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Galois actions on `S`-units and their logarithmic lattice

This file supplies the equivariant input for the `S`-unit calculation. A Galois
automorphism acts on finite places through its restriction to the ring of
integers, on infinite places by precomposition, and on field units in the
usual way.  For a stable finite set of finite places these actions restrict
to the actual `S`-unit group.
-/

open scoped BigOperators Classical NumberField nonZeroDivisors
open IsDedekindDomain Module
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

noncomputable section

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The permutation of finite places induced by a Galois automorphism. -/
noncomputable def finitePlaceEquiv
    (σ : L ≃ₐ[K] L) :
    HeightOneSpectrum (𝓞 L) ≃
      HeightOneSpectrum (𝓞 L) :=
  HeightOneSpectrum.equivOfRingEquiv
    (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv

/-- Transport of ideals along a ring automorphism, as a multiplicative
equivalence. -/
noncomputable def idealMapMulEquiv
    {R : Type*} [CommRing R]
    (e : R ≃+* R) : Ideal R ≃* Ideal R where
  toFun I := I.map e
  invFun I := I.map e.symm
  left_inv _ := Ideal.map_of_equiv e
  right_inv _ := Ideal.map_of_equiv e.symm
  map_mul' I J := Ideal.map_mul e I J

@[simp]
theorem idealMapMulEquiv_apply
    {R : Type*} [CommRing R]
    (e : R ≃+* R) (I : Ideal R) :
    idealMapMulEquiv e I = I.map e :=
  rfl

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_asIdeal
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    (finitePlaceEquiv K L σ v).asIdeal =
      v.asIdeal.map
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv := by
  ext x
  exact Ideal.symm_apply_mem_of_equiv_iff

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_one
    (v : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L (1 : L ≃ₐ[K] L) v = v := by
  apply HeightOneSpectrum.ext
  ext x
  change
    NumberField.RingOfIntegers.mapRingHom (1 : L ≃ₐ[K] L).symm.toRingHom x ∈
        v.asIdeal ↔
      x ∈ v.asIdeal
  have hx :
      NumberField.RingOfIntegers.mapRingHom (1 : L ≃ₐ[K] L).symm.toRingHom x =
        x := by
    apply NumberField.RingOfIntegers.ext
    rfl
  rw [hx]

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_mul
    (σ τ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L (σ * τ) v =
      finitePlaceEquiv K L σ
        (finitePlaceEquiv K L τ v) := by
  apply HeightOneSpectrum.ext
  ext x
  change
    NumberField.RingOfIntegers.mapRingHom (σ * τ).symm.toRingHom x ∈
        v.asIdeal ↔
      NumberField.RingOfIntegers.mapRingHom τ.symm.toRingHom
          (NumberField.RingOfIntegers.mapRingHom σ.symm.toRingHom x) ∈
        v.asIdeal
  have hx :
      NumberField.RingOfIntegers.mapRingHom (σ * τ).symm.toRingHom x =
        NumberField.RingOfIntegers.mapRingHom τ.symm.toRingHom
          (NumberField.RingOfIntegers.mapRingHom σ.symm.toRingHom x) := by
    apply NumberField.RingOfIntegers.ext
    rfl
  rw [hx]

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlaceEquiv_inv_apply
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L σ
        (finitePlaceEquiv K L σ⁻¹ v) = v := by
  rw [← finitePlaceEquiv_mul]
  simp

/-- The actual Galois action on finite places of `L`. -/
@[reducible]
noncomputable def finitePlaceMulAction :
    MulAction (L ≃ₐ[K] L)
      (HeightOneSpectrum (𝓞 L)) where
  smul σ v := finitePlaceEquiv K L σ v
  one_smul := finitePlaceEquiv_one K L
  mul_smul := finitePlaceEquiv_mul K L

omit [NumberField K] in
/-- The integral adic valuation is invariant under simultaneous transport
of the finite place and the integer. -/
theorem intValuation_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L))
    (r : 𝓞 L) :
    (finitePlaceEquiv K L σ v).intValuation
        (NumberField.RingOfIntegers.mapAlgEquiv σ r) =
      v.intValuation r := by
  let e := (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  by_cases hr : r = 0
  · subst r
    simp
  change
    (finitePlaceEquiv K L σ v).intValuation (e r) =
      v.intValuation r
  have her : e r ≠ 0 := by
    simpa using e.injective.ne hr
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity
      (finitePlaceEquiv K L σ v) her,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hr]
  congr 2
  have hspan :
      Ideal.span ({e r} : Set (𝓞 L)) =
        idealMapMulEquiv e (Ideal.span ({r} : Set (𝓞 L))) := by
    simp [idealMapMulEquiv, Ideal.map_span]
  rw [finitePlaceEquiv_asIdeal, hspan]
  norm_cast
  exact multiplicity_map_eq (idealMapMulEquiv e)
    (a := v.asIdeal) (b := Ideal.span ({r} : Set (𝓞 L)))

omit [NumberField K] in
/-- The field-valued adic valuation is invariant under simultaneous
transport of the finite place and the field element. -/
theorem valuation_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L))
    (x : L) :
    (finitePlaceEquiv K L σ v).valuation L (σ x) =
      v.valuation L x := by
  obtain ⟨r, d, hrd⟩ :=
    IsLocalization.exists_mk'_eq (𝓞 L)⁰ x
  rw [← hrd, IsFractionRing.mk'_eq_div, map_div₀,
    map_div₀, map_div₀]
  have hσr :
      σ ((algebraMap (𝓞 L) L) r) =
        (algebraMap (𝓞 L) L)
          (NumberField.RingOfIntegers.mapAlgEquiv σ r) :=
    rfl
  have hσd :
      σ ((algebraMap (𝓞 L) L) (d : 𝓞 L)) =
        (algebraMap (𝓞 L) L)
          (NumberField.RingOfIntegers.mapAlgEquiv σ (d : 𝓞 L)) :=
    rfl
  rw [hσr, hσd]
  simp only [HeightOneSpectrum.valuation_of_algebraMap]
  rw [intValuation_finitePlaceEquiv, intValuation_finitePlaceEquiv]

/-- Absolute ideal norms are invariant under a ring automorphism. -/
theorem absNorm_map_ringEquiv
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Infinite R]
    (e : R ≃+* R) (I : Ideal R) :
    Ideal.absNorm (I.map e) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr
    (Ideal.quotientEquiv I (I.map e) e rfl).toEquiv.symm

private theorem toNNReal_apply_congr
    {e f : NNReal} (he : e ≠ 0) (hf : f ≠ 0)
    (hef : e = f) (q : WithZero (Multiplicative ℤ)) :
    ((WithZeroMulInt.toNNReal he q : NNReal) : ℝ) =
      ((WithZeroMulInt.toNNReal hf q : NNReal) : ℝ) := by
  subst f
  rfl

omit [NumberField K] in
/-- The normalized finite absolute value is invariant under simultaneous
transport of its finite place and its field element. -/
theorem adicAbv_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L))
    (x : L) :
    NumberField.HeightOneSpectrum.adicAbv L
        (finitePlaceEquiv K L σ v) (σ x) =
      NumberField.HeightOneSpectrum.adicAbv L v x := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def,
    NumberField.HeightOneSpectrum.adicAbv_def,
    valuation_finitePlaceEquiv]
  have hnorm :
      Ideal.absNorm (finitePlaceEquiv K L σ v).asIdeal =
        Ideal.absNorm v.asIdeal := by
    rw [finitePlaceEquiv_asIdeal, absNorm_map_ringEquiv]
  have hnorm_nnreal :
      (Ideal.absNorm
          (finitePlaceEquiv K L σ v).asIdeal : NNReal) =
        (Ideal.absNorm v.asIdeal : NNReal) := by
    exact_mod_cast hnorm
  exact toNNReal_apply_congr
    (NumberField.HeightOneSpectrum.absNorm_ne_zero
      (finitePlaceEquiv K L σ v))
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    hnorm_nnreal (v.valuation L x)

omit [NumberField K] [NumberField L] in
/-- Archimedean multiplicities are constant on Galois orbits. -/
@[simp]
theorem infinitePlace_mult_smul
    (σ : L ≃ₐ[K] L)
    (w : NumberField.InfinitePlace L) :
    (σ • w).mult = w.mult := by
  unfold NumberField.InfinitePlace.mult
  rw [NumberField.InfinitePlace.isReal_smul_iff]

/-- The usual action of the relative Galois group on field units. -/
@[reducible]
noncomputable def fieldUnitsMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) Lˣ where
  smul σ x := Units.mapEquiv σ.toMulEquiv x
  one_smul x := by
    ext
    rfl
  mul_smul σ τ x := by
    ext
    rfl
  smul_one σ := map_one (Units.mapEquiv σ.toMulEquiv)
  smul_mul σ x y := map_mul (Units.mapEquiv σ.toMulEquiv) x y

section FinitePlaceAction

local instance :
    MulAction (L ≃ₐ[K] L)
      (HeightOneSpectrum (𝓞 L)) :=
  finitePlaceMulAction K L

local instance :
    MulDistribMulAction (L ≃ₐ[K] L) Lˣ :=
  fieldUnitsMulDistribMulAction K L

omit [NumberField K] [NumberField L] in
@[simp]
theorem finitePlace_smul_def
    (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)) :
    σ • v = finitePlaceEquiv K L σ v :=
  rfl

/-- A finite set of finite places is Galois-stable when it is invariant
under the concrete place permutation. -/
def IsGaloisStableFinitePlaces
    (S : Finset (HeightOneSpectrum (𝓞 L))) : Prop :=
  ∀ (σ : L ≃ₐ[K] L)
    (v : HeightOneSpectrum (𝓞 L)),
      v ∈ S ↔ σ • v ∈ S

omit [NumberField K] [NumberField L] in
theorem IsGaloisStableFinitePlaces.smul_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L) {v : HeightOneSpectrum (𝓞 L)}
    (hv : v ∈ S) :
    σ • v ∈ S :=
  (hS σ v).mp hv

omit [NumberField K] [NumberField L] in
theorem IsGaloisStableFinitePlaces.smul_not_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L) {v : HeightOneSpectrum (𝓞 L)}
    (hv : v ∉ S) :
    σ • v ∉ S := by
  intro hmem
  exact hv ((hS σ v).mpr hmem)

omit [NumberField K] in
/-- Galois automorphisms preserve the concrete `S`-unit subgroup when
the finite-place set is stable. -/
theorem sUnit_smul_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L) (x : Lˣ)
    (hx : x ∈ SUnitGroup (K := L) S) :
    σ • x ∈ SUnitGroup (K := L) S := by
  intro v hv
  let w : HeightOneSpectrum (𝓞 L) := σ⁻¹ • v
  have hw : w ∉ S := by
    intro hwmem
    exact hv ((hS σ⁻¹ v).mpr hwmem)
  have hxw : w.valuation L (x : L) = 1 :=
    hx w hw
  have htransport :=
    valuation_finitePlaceEquiv K L σ w (x : L)
  have hvw : finitePlaceEquiv K L σ w = v := by
    change
      finitePlaceEquiv K L σ
          (finitePlaceEquiv K L σ⁻¹ v) = v
    rw [← finitePlaceEquiv_mul]
    simp
  rw [hvw] at htransport
  change v.valuation L (σ (x : L)) = 1
  exact htransport.trans hxw

/-- The actual Galois action on the `S`-unit group. -/
@[reducible]
noncomputable def sUnitMulDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup (K := L) S) :=
  stableSubgroupMulDistribMulAction
    (SUnitGroup (K := L) S)
    (sUnit_smul_mem K L hS)

omit [NumberField K] in
@[simp]
theorem sUnit_smul_coe
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (x : SUnitGroup (K := L) S) :
    letI := sUnitMulDistribMulAction K L S hS
    ((σ • x : SUnitGroup (K := L) S) : Lˣ) =
      Units.mapEquiv σ.toMulEquiv (x : Lˣ) :=
  rfl

/-- The action on the finite set `S` obtained by restricting the
finite-place permutation. -/
@[reducible]
noncomputable def stableFinitePlaceMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    MulAction (L ≃ₐ[K] L) S where
  smul σ v :=
    ⟨σ • (v : HeightOneSpectrum (𝓞 L)),
      IsGaloisStableFinitePlaces.smul_mem K L hS σ
        v.property⟩
  one_smul v := by
    apply Subtype.ext
    exact one_smul _ (v : HeightOneSpectrum (𝓞 L))
  mul_smul σ τ v := by
    apply Subtype.ext
    exact mul_smul σ τ (v : HeightOneSpectrum (𝓞 L))

/-- The permutation action on all logarithmic places
`InfinitePlace L ⊕ S`. -/
@[reducible]
noncomputable def logPlaceMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    MulAction (L ≃ₐ[K] L)
      (SUnitGroup.LogPlace (K := L) S) := by
  letI : MulAction (L ≃ₐ[K] L) S :=
    stableFinitePlaceMulAction K L S hS
  exact
    { smul := fun σ p =>
        match p with
        | Sum.inl w => Sum.inl (σ • w)
        | Sum.inr v => Sum.inr (σ • v)
      one_smul := by
        intro p
        cases p with
        | inl w =>
            change Sum.inl ((1 : L ≃ₐ[K] L) • w) =
              Sum.inl w
            rw [one_smul]
        | inr v =>
            change Sum.inr ((1 : L ≃ₐ[K] L) • v) =
              Sum.inr v
            rw [one_smul]
      mul_smul := by
        intro σ τ p
        cases p with
        | inl w =>
            change Sum.inl ((σ * τ) • w) =
              Sum.inl (σ • (τ • w))
            rw [mul_smul]
        | inr v =>
            change Sum.inr ((σ * τ) • v) =
              Sum.inr (σ • (τ • v))
            rw [mul_smul] }

/-- The additive action on the additive form of the `S`-unit group. -/
@[reducible]
noncomputable def additiveSUnitDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (Additive (SUnitGroup (K := L) S)) := by
  letI := sUnitMulDistribMulAction K L S hS
  exact
    { smul := fun σ x =>
        Additive.ofMul
          (σ • (Additive.toMul x :
            SUnitGroup (K := L) S))
      one_smul := by
        intro x
        apply Additive.toMul.injective
        exact one_smul (L ≃ₐ[K] L) (Additive.toMul x :
          SUnitGroup (K := L) S)
      mul_smul := by
        intro σ τ x
        apply Additive.toMul.injective
        exact mul_smul σ τ (Additive.toMul x :
          SUnitGroup (K := L) S)
      smul_zero := by
        intro σ
        apply Additive.toMul.injective
        change σ • (1 : SUnitGroup (K := L) S) = 1
        exact MulDistribMulAction.smul_one σ
      smul_add := by
        intro σ x y
        apply Additive.toMul.injective
        exact MulDistribMulAction.smul_mul σ
          (Additive.toMul x : SUnitGroup (K := L) S)
          (Additive.toMul y : SUnitGroup (K := L) S) }

/-- The contragredient coordinate-permutation action on the full
logarithmic coordinate space. -/
@[reducible]
noncomputable def fullLogSpaceDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup.FullLogSpace (K := L) S) := by
  letI := logPlaceMulAction K L S hS
  exact
    { smul := fun σ z p => z (σ⁻¹ • p)
      one_smul := by
        intro z
        funext p
        change z ((1 : L ≃ₐ[K] L)⁻¹ • p) = z p
        rw [inv_one, one_smul]
      mul_smul := by
        intro σ τ z
        funext p
        change z ((σ * τ)⁻¹ • p) =
          z (τ⁻¹ • (σ⁻¹ • p))
        rw [mul_inv_rev, mul_smul]
      smul_zero := by
        intro σ
        rfl
      smul_add := by
        intro σ z z'
        rfl }

omit [NumberField K] [NumberField L] in
@[simp]
theorem fullLogSpace_smul_apply
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S)
    (p : SUnitGroup.LogPlace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    (σ • z) p = z (σ⁻¹ • p) :=
  rfl

/-- The permutation representation on the set of logarithmic places. -/
noncomputable def logPlacePermutationHom
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    (L ≃ₐ[K] L) →*
      Equiv.Perm (SUnitGroup.LogPlace (K := L) S) := by
  letI := logPlaceMulAction K L S hS
  exact MulAction.toPermHom
    (L ≃ₐ[K] L) (SUnitGroup.LogPlace (K := L) S)

omit [NumberField K] [NumberField L] in
@[simp]
theorem logPlacePermutationHom_apply
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (p : SUnitGroup.LogPlace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    logPlacePermutationHom K L S hS σ p = σ • p :=
  rfl

omit [NumberField K] [NumberField L] in
/-- The concrete contragredient action is the coordinate permutation
representation associated to the action on logarithmic places. -/
theorem permutationRepresentation_logPlace
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    permutationRepresentation
        (logPlacePermutationHom K L S hS) σ z =
      σ • z := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  ext p
  rfl

omit [NumberField K] in
/-- Coordinate sum is invariant under the place permutation. -/
theorem coordinateSum_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    SUnitGroup.coordinateSum (K := L) S (σ • z) =
      SUnitGroup.coordinateSum (K := L) S z := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  change
    (∑ p : SUnitGroup.LogPlace (K := L) S,
      z (σ⁻¹ • p)) = ∑ p, z p
  exact
    Fintype.sum_equiv (MulAction.toPerm σ⁻¹)
      (fun p : SUnitGroup.LogPlace (K := L) S =>
        z (σ⁻¹ • p))
      z (fun _ => rfl)

/-- The constant vector whose coordinate sum is one. -/
noncomputable def normalizedLogDiagonal
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S :=
  fun _ =>
    (Fintype.card
      (SUnitGroup.LogPlace (K := L) S) : ℝ)⁻¹

@[simp]
theorem coordinateSum_normalizedLogDiagonal
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.coordinateSum (K := L) S
        (normalizedLogDiagonal L S) = 1 := by
  change
    (∑ _ : SUnitGroup.LogPlace (K := L) S,
      (Fintype.card
        (SUnitGroup.LogPlace (K := L) S) : ℝ)⁻¹) = 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀
    (by exact_mod_cast
      (Fintype.card_ne_zero :
        Fintype.card (SUnitGroup.LogPlace (K := L) S) ≠ 0))

/-- Splitting of the full coordinate space into the sum-zero
hyperplane and its coordinate sum. -/
noncomputable def fullLogSpaceSplit
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S →ₗ[ℝ]
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) where
  toFun z :=
    (⟨z -
        SUnitGroup.coordinateSum (K := L) S z •
          normalizedLogDiagonal L S, by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, map_smul,
        coordinateSum_normalizedLogDiagonal]
      simp⟩,
      SUnitGroup.coordinateSum (K := L) S z)
  map_add' z z' := by
    apply Prod.ext
    · ext p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, map_add,
        Prod.fst_add, Submodule.coe_add]
      module
    · exact map_add
        (SUnitGroup.coordinateSum (K := L) S) z z'
  map_smul' c z := by
    apply Prod.ext
    · ext p
      simp only [Pi.smul_apply, Pi.sub_apply, map_smul,
        Prod.smul_fst, RingHom.id_apply, Submodule.coe_smul]
      module
    · exact map_smul
        (SUnitGroup.coordinateSum (K := L) S) c z

theorem fullLogSpaceSplit_injective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Injective (fullLogSpaceSplit L S) := by
  intro z z' h
  have hfirst :
      z -
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S =
        z' -
          SUnitGroup.coordinateSum (K := L) S z' •
            normalizedLogDiagonal L S :=
    congrArg
      (fun q =>
        ((q.1 :
          SUnitGroup.LogHyperplane (K := L) S) :
            SUnitGroup.FullLogSpace (K := L) S)) h
  have hsecond :
      SUnitGroup.coordinateSum (K := L) S z =
        SUnitGroup.coordinateSum (K := L) S z' :=
    congrArg Prod.snd h
  calc
    z =
        (z -
            SUnitGroup.coordinateSum (K := L) S z •
              normalizedLogDiagonal L S) +
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S := by
              symm
              exact sub_add_cancel _ _
    _ =
        (z' -
            SUnitGroup.coordinateSum (K := L) S z' •
              normalizedLogDiagonal L S) +
          SUnitGroup.coordinateSum (K := L) S z' •
            normalizedLogDiagonal L S := by
              rw [hfirst, hsecond]
    _ = z' := sub_add_cancel _ _

theorem fullLogSpaceSplit_surjective
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Function.Surjective (fullLogSpaceSplit L S) := by
  intro q
  let z : SUnitGroup.FullLogSpace (K := L) S :=
    (q.1 : SUnitGroup.FullLogSpace (K := L) S) +
      q.2 • normalizedLogDiagonal L S
  refine ⟨z, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change
      z -
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S =
        (q.1 : SUnitGroup.FullLogSpace (K := L) S)
    have hq :
        SUnitGroup.coordinateSum (K := L) S
            (q.1 : SUnitGroup.FullLogSpace (K := L) S) = 0 :=
      LinearMap.mem_ker.mp q.1.property
    simp [z, hq, coordinateSum_normalizedLogDiagonal]
  · change
      SUnitGroup.coordinateSum (K := L) S z = q.2
    have hq :
        SUnitGroup.coordinateSum (K := L) S
            (q.1 : SUnitGroup.FullLogSpace (K := L) S) = 0 :=
      LinearMap.mem_ker.mp q.1.property
    simp [z, hq, coordinateSum_normalizedLogDiagonal]

/-- Linear coordinate splitting used to adjoin one invariant diagonal
direction to the logarithmic lattice. -/
noncomputable def fullLogSpaceEquivHyperplaneProd
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S ≃ₗ[ℝ]
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  LinearEquiv.ofBijective
    (fullLogSpaceSplit L S)
    ⟨fullLogSpaceSplit_injective L S,
      fullLogSpaceSplit_surjective L S⟩

/-- The coordinate splitting as a continuous linear equivalence. -/
noncomputable def fullLogSpaceContinuousEquivHyperplaneProd
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    SUnitGroup.FullLogSpace (K := L) S ≃L[ℝ]
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  (fullLogSpaceEquivHyperplaneProd L S).toContinuousLinearEquiv

/-- A real basis of the logarithmic hyperplane obtained from an
integral basis of the complete logarithmic lattice. -/
noncomputable def fullLogLatticeRealBasis
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Basis
      (Module.Free.ChooseBasisIndex ℤ
        (SUnitGroup.fullLogLattice (K := L) S))
      ℝ (SUnitGroup.LogHyperplane (K := L) S) :=
  (Module.Free.chooseBasis ℤ
      (SUnitGroup.fullLogLattice (K := L) S)).ofZLatticeBasis
        ℝ (SUnitGroup.fullLogLattice (K := L) S)

/-- A basis of the product of the logarithmic hyperplane with the
one-dimensional diagonal direction. -/
noncomputable def fullLogHyperplaneDiagonalBasis
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Basis
      (Module.Free.ChooseBasisIndex ℤ
          (SUnitGroup.fullLogLattice (K := L) S) ⊕ Unit)
      ℝ (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  (fullLogLatticeRealBasis L S).prod (Basis.singleton Unit ℝ)

/-- The product lattice formed from the logarithmic lattice and one
integral diagonal direction. -/
noncomputable def fullLogHyperplaneDiagonalLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Submodule ℤ
      (SUnitGroup.LogHyperplane (K := L) S × ℝ) :=
  Submodule.span ℤ
    (Set.range (fullLogHyperplaneDiagonalBasis L S))

/-- The complete lattice in the full logarithmic coordinate space
obtained by adjoining an integral invariant diagonal direction. -/
noncomputable def extendedFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    Submodule ℤ (SUnitGroup.FullLogSpace (K := L) S) :=
  ZLattice.comap ℝ
    (fullLogHyperplaneDiagonalLattice L S)
    (fullLogSpaceContinuousEquivHyperplaneProd L S).toLinearMap

instance instDiscreteTopology_extendedFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    DiscreteTopology (extendedFullLogLattice L S) := by
  let : Module.Finite ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_finite ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let : Module.Free ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_free ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let :
      DiscreteTopology
        (fullLogHyperplaneDiagonalLattice L S) := by
    unfold fullLogHyperplaneDiagonalLattice
    infer_instance
  let e := fullLogSpaceContinuousEquivHyperplaneProd L S
  change
    DiscreteTopology
      (ZLattice.comap ℝ
        (fullLogHyperplaneDiagonalLattice L S)
        e.toLinearMap)
  exact
    ZLattice.comap_discreteTopology ℝ
      (fullLogHyperplaneDiagonalLattice L S)
      e.continuous e.injective

instance instIsZLattice_extendedFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    IsZLattice ℝ (extendedFullLogLattice L S) := by
  let : Module.Finite ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_finite ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let : Module.Free ℤ
      (SUnitGroup.fullLogLattice (K := L) S) :=
    ZLattice.module_free ℝ
      (SUnitGroup.fullLogLattice (K := L) S)
  let :
      DiscreteTopology
        (fullLogHyperplaneDiagonalLattice L S) := by
    unfold fullLogHyperplaneDiagonalLattice
    infer_instance
  let :
      IsZLattice ℝ
        (fullLogHyperplaneDiagonalLattice L S) := by
    unfold fullLogHyperplaneDiagonalLattice
    infer_instance
  let e := fullLogSpaceContinuousEquivHyperplaneProd L S
  change
    IsZLattice ℝ
      (ZLattice.comap ℝ
        (fullLogHyperplaneDiagonalLattice L S)
        e.toLinearMap)
  exact inferInstance

omit [NumberField K] in
/-- The normalized all-place logarithm is equivariant for the actual
`S`-unit and place-permutation actions. -/
theorem fullLogAmbient_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (x : Additive (SUnitGroup (K := L) S)) :
    letI := sUnitMulDistribMulAction K L S hS
    letI := additiveSUnitDistribMulAction K L S hS
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    SUnitGroup.fullLogAmbient (K := L) S (σ • x) =
      σ • SUnitGroup.fullLogAmbient (K := L) S x := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let y : L :=
    (((Additive.toMul x :
      SUnitGroup (K := L) S) : Lˣ) : L)
  funext p
  cases p with
  | inl w =>
      change
        w.mult *
            Real.log (w (σ y)) =
          (σ⁻¹ • w).mult *
            Real.log ((σ⁻¹ • w) y)
      rw [infinitePlace_mult_smul]
      rfl
  | inr v =>
      change
        Real.log
            (NumberField.HeightOneSpectrum.adicAbv L
              (v : HeightOneSpectrum (𝓞 L))
              (σ y)) =
          Real.log
            (NumberField.HeightOneSpectrum.adicAbv L
              (finitePlaceEquiv K L σ⁻¹
                (v : HeightOneSpectrum (𝓞 L)))
              y)
      congr 1
      have h :=
        adicAbv_finitePlaceEquiv K L σ
          (finitePlaceEquiv K L σ⁻¹
            (v : HeightOneSpectrum (𝓞 L)))
          y
      simpa using h

/-- The coordinate-permutation action restricted to the
coordinate-sum-zero hyperplane. -/
@[reducible]
noncomputable def logHyperplaneDistribMulAction
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : IsGaloisStableFinitePlaces K L S) :
    DistribMulAction (L ≃ₐ[K] L)
      (SUnitGroup.LogHyperplane (K := L) S) := by
  letI := logPlaceMulAction K L S hS
  letI := fullLogSpaceDistribMulAction K L S hS
  exact
    { smul := fun σ z =>
        ⟨σ • (z :
            SUnitGroup.FullLogSpace (K := L) S), by
          apply LinearMap.mem_ker.mpr
          rw [coordinateSum_smul K L hS]
          exact LinearMap.mem_ker.mp z.property⟩
      one_smul := by
        intro z
        apply Subtype.ext
        exact one_smul (L ≃ₐ[K] L)
          (z : SUnitGroup.FullLogSpace (K := L) S)
      mul_smul := by
        intro σ τ z
        apply Subtype.ext
        exact mul_smul σ τ
          (z : SUnitGroup.FullLogSpace (K := L) S)
      smul_zero := by
        intro σ
        apply Subtype.ext
        exact DistribMulAction.smul_zero σ
      smul_add := by
        intro σ z z'
        apply Subtype.ext
        exact DistribMulAction.smul_add σ
          (z : SUnitGroup.FullLogSpace (K := L) S)
          (z' : SUnitGroup.FullLogSpace (K := L) S) }

omit [NumberField K] in
/-- Equivariance of the logarithmic map after restricting its codomain
to the coordinate-sum-zero hyperplane. -/
theorem fullLog_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (x : Additive (SUnitGroup (K := L) S)) :
    letI := sUnitMulDistribMulAction K L S hS
    letI := additiveSUnitDistribMulAction K L S hS
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    letI := logHyperplaneDistribMulAction K L S hS
    SUnitGroup.fullLog (K := L) S (σ • x) =
      σ • SUnitGroup.fullLog (K := L) S x := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  apply Subtype.ext
  exact fullLogAmbient_smul K L hS σ x

/-- The kernel of `fullLog`, stated as an equality of additive
subgroups. -/
theorem fullLog_ker_eq_torsion
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    (SUnitGroup.fullLog (K := L) S).ker =
      AddCommGroup.torsion
        (Additive (SUnitGroup (K := L) S)) := by
  ext x
  change
    SUnitGroup.fullLog (K := L) S x = 0 ↔
      x ∈ AddCommGroup.torsion
        (Additive (SUnitGroup (K := L) S))
  exact SUnitGroup.fullLog_eq_zero_iff (K := L) S x

/-- The first-isomorphism identification of `S`-units modulo torsion
with the actual logarithmic lattice. -/
noncomputable def
    additiveSUnitQuotientTorsionEquivFullLogLattice
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    (Additive (SUnitGroup (K := L) S) ⧸
        AddCommGroup.torsion
          (Additive (SUnitGroup (K := L) S))) ≃+
      SUnitGroup.fullLogLattice (K := L) S := by
  let f :=
    SUnitGroup.fullLog (K := L) S
  have hker :
      f.ker =
        AddCommGroup.torsion
          (Additive (SUnitGroup (K := L) S)) :=
    fullLog_ker_eq_torsion L S
  have hrange :
      f.range =
        (SUnitGroup.fullLogLattice
          (K := L) S).toAddSubgroup := by
    rw [SUnitGroup.fullLogLattice_eq_range]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  exact
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      ((QuotientAddGroup.quotientKerEquivRange f).trans
        (AddEquiv.addSubgroupCongr hrange))

omit [NumberField K] in
/-- The complete logarithmic lattice is stable under the concrete
Galois action. -/
theorem fullLogLattice_smul_mem
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.LogHyperplane (K := L) S)
    (hz : z ∈ SUnitGroup.fullLogLattice (K := L) S) :
    letI := sUnitMulDistribMulAction K L S hS
    letI := additiveSUnitDistribMulAction K L S hS
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    letI := logHyperplaneDistribMulAction K L S hS
    σ • z ∈ SUnitGroup.fullLogLattice (K := L) S := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  rw [SUnitGroup.fullLogLattice_eq_range] at hz ⊢
  obtain ⟨x, hx⟩ := hz
  change SUnitGroup.fullLog (K := L) S x = z at hx
  refine ⟨σ • x, ?_⟩
  change
    SUnitGroup.fullLog (K := L) S (σ • x) = σ • z
  rw [fullLog_smul K L hS, hx]

omit [NumberField K] in
/-- Under the coordinate splitting, the hyperplane component transforms
by the restricted Galois action. -/
theorem fullLogSpaceSplit_fst_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    letI := logHyperplaneDistribMulAction K L S hS
    (fullLogSpaceSplit L S (σ • z)).1 =
      σ • (fullLogSpaceSplit L S z).1 := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  apply Subtype.ext
  change
    σ • z -
        SUnitGroup.coordinateSum (K := L) S (σ • z) •
          normalizedLogDiagonal L S =
      σ •
        (z -
          SUnitGroup.coordinateSum (K := L) S z •
            normalizedLogDiagonal L S)
  rw [coordinateSum_smul K L hS]
  ext p
  rfl

omit [NumberField K] in
/-- Under the coordinate splitting, the diagonal coordinate is
Galois-invariant. -/
theorem fullLogSpaceSplit_snd_smul
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (z : SUnitGroup.FullLogSpace (K := L) S) :
    letI := logPlaceMulAction K L S hS
    letI := fullLogSpaceDistribMulAction K L S hS
    (fullLogSpaceSplit L S (σ • z)).2 =
      (fullLogSpaceSplit L S z).2 := by
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  exact coordinateSum_smul K L hS σ z

omit [NumberField K] in
/-- The full logarithmic lattice with its adjoined diagonal direction is
stable under the place-permutation representation. -/
theorem extendedFullLogLattice_permutation_stable
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    ∀ (σ : L ≃ₐ[K] L)
      (z : SUnitGroup.FullLogSpace (K := L) S),
      z ∈ extendedFullLogLattice L S →
        permutationRepresentation
            (logPlacePermutationHom K L S hS) σ z ∈
          extendedFullLogLattice L S := by
  let := sUnitMulDistribMulAction K L S hS
  let := additiveSUnitDistribMulAction K L S hS
  let := logPlaceMulAction K L S hS
  let := fullLogSpaceDistribMulAction K L S hS
  let := logHyperplaneDistribMulAction K L S hS
  intro σ z hz
  rw [permutationRepresentation_logPlace K L hS]
  change
    fullLogSpaceSplit L S z ∈
      fullLogHyperplaneDiagonalLattice L S at hz
  change
    fullLogSpaceSplit L S (σ • z) ∈
      fullLogHyperplaneDiagonalLattice L S
  let b :=
    fullLogHyperplaneDiagonalBasis L S
  have hzrepr :
      ∀ i, b.repr (fullLogSpaceSplit L S z) i ∈
        Set.range (algebraMap ℤ ℝ) := by
    apply (b.mem_span_iff_repr_mem ℤ _).mp
    exact hz
  apply (b.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  cases i with
  | inl j =>
      have hzfirst :
          (fullLogSpaceSplit L S z).1 ∈
            SUnitGroup.fullLogLattice (K := L) S := by
        rw [←
          (Module.Free.chooseBasis ℤ
            (SUnitGroup.fullLogLattice
              (K := L) S)).ofZLatticeBasis_span ℝ]
        apply
          ((fullLogLatticeRealBasis L S).mem_span_iff_repr_mem
            ℤ _).mpr
        intro k
        simpa only [b, fullLogHyperplaneDiagonalBasis,
          Basis.prod_repr_inl] using hzrepr (Sum.inl k)
      have hstable :=
        fullLogLattice_smul_mem K L hS σ
          (fullLogSpaceSplit L S z).1 hzfirst
      have hspanstable :
          σ • (fullLogSpaceSplit L S z).1 ∈
            Submodule.span ℤ
              (Set.range (fullLogLatticeRealBasis L S)) := by
        simpa only [fullLogLatticeRealBasis,
          (Module.Free.chooseBasis ℤ
            (SUnitGroup.fullLogLattice
              (K := L) S)).ofZLatticeBasis_span ℝ] using hstable
      have hcoord :=
        ((fullLogLatticeRealBasis L S).mem_span_iff_repr_mem
          ℤ _).mp hspanstable j
      simpa only [b, fullLogHyperplaneDiagonalBasis,
        Basis.prod_repr_inl,
        fullLogSpaceSplit_fst_smul K L hS] using hcoord
  | inr j =>
      simpa only [b, fullLogHyperplaneDiagonalBasis,
        Basis.prod_repr_inr,
        fullLogSpaceSplit_snd_smul K L hS] using
        hzrepr (Sum.inr j)

/-- The canonical complete permutation sublattice of the extended
logarithmic lattice has finite index. -/
theorem extendedFullLogPermutationSublattice_finite_quotient
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S) :
    Finite
      (extendedFullLogLattice L S ⧸
        (permutationSublattice
          (logPlacePermutationHom K L S hS)
          (extendedFullLogLattice L S)
          (extendedFullLogLattice_permutation_stable K L hS)).comap
            (extendedFullLogLattice L S).subtype) :=
  permutationSublattice_finite_quotient
    (logPlacePermutationHom K L S hS)
    (extendedFullLogLattice L S)
    (extendedFullLogLattice_permutation_stable K L hS)

/-- For the actual full logarithmic `S`-unit
lattice.  The Herbrand quotient is the product of the orders of the
stabilizers of the Galois orbits of logarithmic places. -/
theorem
    extendedFullLogLattice_herbrandQuotient_eq_stabilizerProduct
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (hS : IsGaloisStableFinitePlaces K L S)
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ) :
    let ρ :=
      logPlacePermutationHom K L S hS
    letI _indexAction :
        MulAction (L ≃ₐ[K] L)
          (SUnitGroup.LogPlace (K := L) S) :=
      permutationMulAction ρ
    letI _ambientAction :
        DistribMulAction (L ≃ₐ[K] L)
          (extendedFullLogLattice L S) :=
      completePermutationLatticeDistribMulAction
        ρ (extendedFullLogLattice L S)
        (extendedFullLogLattice_permutation_stable
          K L hS)
    letI _ambientMultiplicativeAction :
        MulDistribMulAction (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S)) :=
      multiplicativeDistribMulAction
    letI _orbitFintype :
        Fintype
          (MulAction.orbitRel.Quotient
            (L ≃ₐ[K] L)
            (SUnitGroup.LogPlace (K := L) S)) :=
      Fintype.ofFinite _
    letI _stabilizerFintype :
        ∀ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          Fintype (permutationOrbitStabilizer ω) :=
      fun _ => Fintype.ofFinite _
    ∃ h :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S)) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (Multiplicative
            (extendedFullLogLattice L S))
          _ _ _ _ σ h.1 h.2 =
        ∏ ω :
            MulAction.orbitRel.Quotient
              (L ≃ₐ[K] L)
              (SUnitGroup.LogPlace (K := L) S),
          (Fintype.card
            (permutationOrbitStabilizer ω) : ℚ) := by
  let ρ :=
    logPlacePermutationHom K L S hS
  exact
    completePermutationLattice_herbrandQuotient_eq_stabilizerProduct
      (G := L ≃ₐ[K] L)
      (ι := SUnitGroup.LogPlace (K := L) S)
      ρ (extendedFullLogLattice L S)
      (extendedFullLogLattice_permutation_stable
        K L hS) σ hgen

end FinitePlaceAction

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.ExtensionIndex
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Finite places in a number-field extension

This file supplies the finite-place index comparison needed to pass from
the relative adelic tensor product to the ordinary adeles of the extension
field.  It is deliberately independent of the restricted-product
construction.

For a finite place `W` of `L`, `finitePlaceBelow W` is its contraction to
`K`.  Conversely, an exact extension of the normalized absolute value at
`v` has a canonical centre in `𝓞 L`.  Passing through the finite normal
closure shows that the centres are precisely the finite places above `v`.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v w

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- Contraction of a finite place of `L` to a finite place of `K`. -/
noncomputable def finitePlaceBelow
    (W : HeightOneSpectrum (𝓞 L)) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := W.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot :=
    HilbertRamification.Dedekind.ringOfIntegers_under_ne_bot
      (E := K) (F := L) W.asIdeal

@[simp]
theorem finitePlaceBelow_asIdeal
    (W : HeightOneSpectrum (𝓞 L)) :
    (finitePlaceBelow (K := K) W).asIdeal =
      W.asIdeal.under (𝓞 K) :=
  rfl

/-- Contracting a finite place along the identity extension fixes it. -/
@[simp]
theorem finitePlaceBelow_self
    (W : HeightOneSpectrum (𝓞 K)) :
    finitePlaceBelow (K := K) W = W := by
  apply HeightOneSpectrum.ext
  change
    W.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K)) =
      W.asIdeal
  rw [Algebra.algebraMap_self, Ideal.comap_id]

section Tower

variable {M : Type w}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]

/-- Contraction of finite places is transitive in a tower of number
fields. -/
@[simp]
theorem finitePlaceBelow_finitePlaceBelow
    (W : HeightOneSpectrum (𝓞 L)) :
    finitePlaceBelow (K := K)
        (finitePlaceBelow (K := M) W) =
      finitePlaceBelow (K := K) W := by
  apply HeightOneSpectrum.ext
  exact
    Ideal.under_under
      (A := 𝓞 K) (B := 𝓞 M) (C := 𝓞 L) W.asIdeal

end Tower

section Centre

variable [FiniteDimensional K L]

omit [NumberField L] [FiniteDimensional K L] in
/-- Nonarchimedeanness of an exact extension of a finite
absolute value. -/
theorem finitePlaceExtension_nonarchimedean
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1 :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat w.1).1
    (absoluteValueExtension_isNonarchimedean
      (HeightOneSpectrum.adicAbv K v)
      (HeightOneSpectrum.isNonarchimedean_adicAbv K v) w)

/-- The valuation subring of `L` cut out by an exact extension of the
normalized absolute value at `v`. -/
noncomputable def finitePlaceExtensionValuationSubring
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    ValuationSubring L :=
  absoluteValueValuationSubring w.1
    (finitePlaceExtension_nonarchimedean
      (K := K) (L := L) v w)

omit [NumberField L] [FiniteDimensional K L] in
/-- Every algebraic integer of `L` belongs to the valuation subring
defined by a finite-place extension. -/
theorem ringOfIntegers_mem_finitePlaceExtensionValuationSubring
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L)
    (x : 𝓞 L) :
    (x : L) ∈
      finitePlaceExtensionValuationSubring
        (K := K) (L := L) v w := by
  rw [finitePlaceExtensionValuationSubring,
    mem_absoluteValueValuationSubring_iff]
  exact
    absoluteValue_le_one_of_isIntegral w.1
      (absoluteValueExtension_isNonarchimedean
        (HeightOneSpectrum.adicAbv K v)
        (HeightOneSpectrum.isNonarchimedean_adicAbv K v) w)
      x.property

/-- The canonical map from algebraic integers to the valuation subring
of an exact finite-place extension. -/
noncomputable def ringOfIntegersToFinitePlaceExtensionValuationSubring
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    𝓞 L →+*
      finitePlaceExtensionValuationSubring
        (K := K) (L := L) v w :=
  RingHom.codRestrict (algebraMap (𝓞 L) L)
    (finitePlaceExtensionValuationSubring
      (K := K) (L := L) v w).toSubring
    (ringOfIntegers_mem_finitePlaceExtensionValuationSubring
      (K := K) (L := L) v w)

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem ringOfIntegersToFinitePlaceExtensionValuationSubring_coe
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L)
    (x : 𝓞 L) :
    ((ringOfIntegersToFinitePlaceExtensionValuationSubring
        (K := K) (L := L) v w x :
      finitePlaceExtensionValuationSubring
        (K := K) (L := L) v w) : L) = (x : L) :=
  rfl

/-- The centre in `𝓞 L` of an exact extension of the absolute value at
`v`. -/
noncomputable def finitePlaceExtensionCentreIdeal
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    Ideal (𝓞 L) :=
  (IsLocalRing.maximalIdeal
      (finitePlaceExtensionValuationSubring
        (K := K) (L := L) v w)).comap
    (ringOfIntegersToFinitePlaceExtensionValuationSubring
      (K := K) (L := L) v w)

omit [NumberField L] [FiniteDimensional K L] in
/-- Membership in the centre is the strict-unit-ball condition. -/
theorem mem_finitePlaceExtensionCentreIdeal_iff
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L)
    (x : 𝓞 L) :
    x ∈ finitePlaceExtensionCentreIdeal
        (K := K) (L := L) v w ↔
      w.1 (x : L) < 1 := by
  let A :=
    finitePlaceExtensionValuationSubring
      (K := K) (L := L) v w
  let f :=
    ringOfIntegersToFinitePlaceExtensionValuationSubring
      (K := K) (L := L) v w
  change
    f x ∈ IsLocalRing.maximalIdeal A ↔
      w.1 (((f x : A) : L)) < 1
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact
    not_isUnit_iff_abs_lt_one_of_mem_iff_le_one
      w.1 A
      (fun y => by
        change
          y ∈ finitePlaceExtensionValuationSubring
              (K := K) (L := L) v w ↔
            w.1 y ≤ 1
        rw [finitePlaceExtensionValuationSubring,
          mem_absoluteValueValuationSubring_iff])
      (f x)

omit [NumberField L] [FiniteDimensional K L] in
theorem finitePlaceExtensionCentreIdeal_isPrime
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceExtensionCentreIdeal
      (K := K) (L := L) v w).IsPrime := by
  unfold finitePlaceExtensionCentreIdeal
  exact Ideal.comap_isPrime _ _

omit [NumberField L] [FiniteDimensional K L] in
/-- The centre contracts to the original finite place. -/
theorem finitePlaceExtensionCentreIdeal_under
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceExtensionCentreIdeal
        (K := K) (L := L) v w).under (𝓞 K) =
      v.asIdeal := by
  ext x
  change
    algebraMap (𝓞 K) (𝓞 L) x ∈
        finitePlaceExtensionCentreIdeal
          (K := K) (L := L) v w ↔
      x ∈ v.asIdeal
  rw [mem_finitePlaceExtensionCentreIdeal_iff]
  have hcoe :
      ((algebraMap (𝓞 K) (𝓞 L) x : 𝓞 L) : L) =
        algebraMap K L (x : K) := by
    rfl
  rw [hcoe, w.2]
  rw [← FinitePlace.norm_embedding]
  exact FinitePlace.norm_lt_one_iff_mem (K := K) v x

omit [NumberField L] [FiniteDimensional K L] in
theorem finitePlaceExtensionCentreIdeal_ne_bot
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    finitePlaceExtensionCentreIdeal
        (K := K) (L := L) v w ≠ ⊥ := by
  intro hbot
  apply v.ne_bot
  rw [← finitePlaceExtensionCentreIdeal_under
    (K := K) (L := L) v w, hbot]
  simp

/-- The finite place of `L` centred at an exact extension of the
absolute value at `v`. -/
noncomputable def finitePlaceExtensionCentre
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    HeightOneSpectrum (𝓞 L) where
  asIdeal :=
    finitePlaceExtensionCentreIdeal
      (K := K) (L := L) v w
  isPrime :=
    finitePlaceExtensionCentreIdeal_isPrime
      (K := K) (L := L) v w
  ne_bot :=
    finitePlaceExtensionCentreIdeal_ne_bot
      (K := K) (L := L) v w

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
theorem finitePlaceExtensionCentre_asIdeal
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceExtensionCentre
      (K := K) (L := L) v w).asIdeal =
      finitePlaceExtensionCentreIdeal
        (K := K) (L := L) v w :=
  rfl

omit [FiniteDimensional K L] in
@[simp]
theorem finitePlaceBelow_finitePlaceExtensionCentre
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    finitePlaceBelow (K := K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v w) =
      v := by
  apply HeightOneSpectrum.ext
  exact
    finitePlaceExtensionCentreIdeal_under
      (K := K) (L := L) v w

omit [FiniteDimensional K L] in
/-- The centre of an exact extension of the normalized absolute value
lies over the original finite place. -/
theorem finitePlaceExtensionCentre_liesOver
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceExtensionCentre
      (K := K) (L := L) v w).asIdeal.LiesOver v.asIdeal := by
  constructor
  exact congrArg HeightOneSpectrum.asIdeal
    (finitePlaceBelow_finitePlaceExtensionCentre
      (K := K) (L := L) v w).symm

omit [FiniteDimensional K L] in
/-- The valuation subring defined by an exact extension is the
localization of `𝓞 L` at its centre. -/
theorem finitePlaceExtensionValuationSubring_eq_localization
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    finitePlaceExtensionValuationSubring
        (K := K) (L := L) v w =
      (finitePlaceExtensionCentre
        (K := K) (L := L) v w).valuationSubringAtPrime L := by
  let P :=
    finitePlaceExtensionCentreIdeal
      (K := K) (L := L) v w
  let : P.IsPrime :=
    finitePlaceExtensionCentreIdeal_isPrime
      (K := K) (L := L) v w
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let V := W.valuationSubringAtPrime L
  let A :=
    finitePlaceExtensionValuationSubring
      (K := K) (L := L) v w
  have hVA : V ≤ A := by
    rintro x ⟨a, s, hs, rfl⟩
    have haA : (a : L) ∈ A :=
      ringOfIntegers_mem_finitePlaceExtensionValuationSubring
        (K := K) (L := L) v w a
    have hsA : (s : L) ∈ A :=
      ringOfIntegers_mem_finitePlaceExtensionValuationSubring
        (K := K) (L := L) v w s
    have haLe : w.1 (a : L) ≤ 1 := by
      change (a : L) ∈
        finitePlaceExtensionValuationSubring
          (K := K) (L := L) v w at haA
      rw [finitePlaceExtensionValuationSubring,
        mem_absoluteValueValuationSubring_iff] at haA
      exact haA
    have hsLe : w.1 (s : L) ≤ 1 := by
      change (s : L) ∈
        finitePlaceExtensionValuationSubring
          (K := K) (L := L) v w at hsA
      rw [finitePlaceExtensionValuationSubring,
        mem_absoluteValueValuationSubring_iff] at hsA
      exact hsA
    have hsNotLt : ¬ w.1 (s : L) < 1 := by
      intro hlt
      apply hs
      exact
        (mem_finitePlaceExtensionCentreIdeal_iff
          (K := K) (L := L) v w s).2 hlt
    have hsEq : w.1 (s : L) = 1 :=
      le_antisymm hsLe (not_lt.mp hsNotLt)
    change
      (a : L) * (s : L)⁻¹ ∈
        finitePlaceExtensionValuationSubring
          (K := K) (L := L) v w
    rw [finitePlaceExtensionValuationSubring,
      mem_absoluteValueValuationSubring_iff,
      map_mul, map_inv₀, hsEq, inv_one, mul_one]
    exact haLe
  have hAne : A ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx0, hx1⟩ :=
      RayClass.adicAbv_isNontrivial v
    let y : L := algebraMap K L x
    have hy0 : y ≠ 0 := by
      change algebraMap K L x ≠ 0
      simpa only [map_zero] using
        (algebraMap K L).injective.ne hx0
    have hy1 : w.1 y ≠ 1 := by
      change w.1 (algebraMap K L x) ≠ 1
      rw [w.2]
      exact hx1
    have hle (z : L) : w.1 z ≤ 1 := by
      have hzA : z ∈ A := by
        rw [htop]
        trivial
      change
        z ∈ finitePlaceExtensionValuationSubring
          (K := K) (L := L) v w at hzA
      rw [finitePlaceExtensionValuationSubring,
        mem_absoluteValueValuationSubring_iff] at hzA
      exact hzA
    have honeLe : 1 ≤ w.1 y := by
      calc
        1 = w.1 y * w.1 y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
        _ ≤ w.1 y * 1 :=
          mul_le_mul_of_nonneg_left (hle y⁻¹) (w.1.nonneg y)
        _ = w.1 y := mul_one _
    exact hy1 (le_antisymm (hle y) honeLe)
  exact (V.eq_of_le_of_ne_top hVA hAne).symm

section CrossBaseEquivalence

variable {F M : Type*}
    [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Algebra F L] [Algebra M L]

omit [Algebra K L] [FiniteDimensional K L] in
/-- Exact finite-place extensions, even over different intermediate
base fields, define equivalent top-field valuations when their centres
coincide. -/
theorem finitePlaceExtensions_isEquiv_of_centres_eq
    (vF : HeightOneSpectrum (𝓞 F))
    (vM : HeightOneSpectrum (𝓞 M))
    (wF :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv F vF) L)
    (wM :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv M vM) L)
    (hcentre :
      finitePlaceExtensionCentre
          (K := F) (L := L) vF wF =
        finitePlaceExtensionCentre
          (K := M) (L := L) vM wM) :
    wF.1.IsEquiv wM.1 := by
  have hsubring :
      finitePlaceExtensionValuationSubring
          (K := F) (L := L) vF wF =
        finitePlaceExtensionValuationSubring
          (K := M) (L := L) vM wM := by
    rw [finitePlaceExtensionValuationSubring_eq_localization,
      finitePlaceExtensionValuationSubring_eq_localization,
      hcentre]
  have hle (x : L) :
      wF.1 x ≤ 1 ↔ wM.1 x ≤ 1 := by
    change
      x ∈
          finitePlaceExtensionValuationSubring
            (K := F) (L := L) vF wF ↔
        x ∈
          finitePlaceExtensionValuationSubring
            (K := M) (L := L) vM wM
    rw [hsubring]
  apply AbsoluteValue.isEquiv_iff_lt_one_iff.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  calc
    wF.1 x < 1 ↔ 1 < (wF.1 x)⁻¹ :=
      (one_lt_inv₀ (wF.1.pos hx)).symm
    _ ↔ 1 < wF.1 x⁻¹ := by
      rw [map_inv₀]
    _ ↔ ¬ wF.1 x⁻¹ ≤ 1 := not_le.symm
    _ ↔ ¬ wM.1 x⁻¹ ≤ 1 :=
      not_congr (hle x⁻¹)
    _ ↔ 1 < wM.1 x⁻¹ := not_le
    _ ↔ 1 < (wM.1 x)⁻¹ := by
      rw [map_inv₀]
    _ ↔ wM.1 x < 1 :=
      one_lt_inv₀ (wM.1.pos hx)

end CrossBaseEquivalence

omit [FiniteDimensional K L] in
/-- An exact extension of the normalized finite absolute value is
determined by its centre in `𝓞 L`. -/
theorem finitePlaceExtensionCentre_injective
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Injective
      (finitePlaceExtensionCentre
        (K := K) (L := L) v) := by
  intro w w' hcentre
  have hequiv : w.1.IsEquiv w'.1 :=
    finitePlaceExtensions_isEquiv_of_centres_eq
      (F := K) (M := K) v v w w' hcentre
  exact
    equivalent_exactExtensions_eq
      (HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) w w'
      ((LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv
        w.1 w'.1).2 hequiv)

omit [NumberField L] [FiniteDimensional K L] in
/-- Pulling an exact extension back by `σ` carries its centre by the
inverse prime permutation. -/
theorem finitePlaceExtensionCentre_conjugate
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L)
    (σ : L ≃ₐ[K] L) :
    finitePlaceExtensionCentre
        (K := K) (L := L) v
        (absoluteValueExtensionConjugate
          (HeightOneSpectrum.adicAbv K v) w σ) =
      finitePlaceEquiv K L σ⁻¹
        (finitePlaceExtensionCentre
          (K := K) (L := L) v w) := by
  apply HeightOneSpectrum.ext
  ext x
  change
    x ∈ finitePlaceExtensionCentreIdeal
        (K := K) (L := L) v
        (absoluteValueExtensionConjugate
          (HeightOneSpectrum.adicAbv K v) w σ) ↔
      NumberField.RingOfIntegers.mapRingHom
          σ.toRingHom x ∈
        finitePlaceExtensionCentreIdeal
          (K := K) (L := L) v w
  rw [mem_finitePlaceExtensionCentreIdeal_iff,
    mem_finitePlaceExtensionCentreIdeal_iff]
  rfl

/-- An exact extension of the absolute value at `v`, regarded as a finite
place of `L` lying above `v`. -/
noncomputable def finitePlaceExtensionCentreInFibre
    (v : HeightOneSpectrum (𝓞 K)) :
    AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v) L →
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v} :=
  fun w =>
    ⟨finitePlaceExtensionCentre (K := K) (L := L) v w,
      finitePlaceBelow_finitePlaceExtensionCentre
        (K := K) (L := L) v w⟩

omit [FiniteDimensional K L] in
@[simp]
theorem finitePlaceExtensionCentreInFibre_coe
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceExtensionCentreInFibre
        (K := K) (L := L) v w :
      HeightOneSpectrum (𝓞 L)) =
      finitePlaceExtensionCentre (K := K) (L := L) v w :=
  rfl

omit [FiniteDimensional K L] in
theorem finitePlaceExtensionCentreInFibre_injective
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Injective
      (finitePlaceExtensionCentreInFibre
        (K := K) (L := L) v) := by
  intro w w' h
  apply finitePlaceExtensionCentre_injective
    (K := K) (L := L) v
  exact congrArg Subtype.val h

private theorem
    finitePlaceExtensionCentreInFibre_surjective_of_isGalois
    [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective
      (finitePlaceExtensionCentreInFibre
        (K := K) (L := L) v) := by
  let w₀ : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L :=
    pullbackAbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v)
      IsAlgClosed.lift
  let W₀ :=
    finitePlaceExtensionCentre (K := K) (L := L) v w₀
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  intro W
  let : W₀.asIdeal.LiesOver v.asIdeal :=
    ⟨(finitePlaceExtensionCentreIdeal_under
      (K := K) (L := L) v w₀).symm⟩
  let : W.1.asIdeal.LiesOver v.asIdeal := ⟨by
    have h := congrArg HeightOneSpectrum.asIdeal W.2
    simpa only [finitePlaceBelow_asIdeal] using h.symm⟩
  obtain ⟨σ, hσ⟩ :=
    HilbertRamification.Dedekind.exists_smul_eq_of_isGaloisGroup
      v.asIdeal W₀.asIdeal W.1.asIdeal (L ≃ₐ[K] L)
  have hplace :
      finitePlaceEquiv K L σ W₀ = W.1 := by
    apply HeightOneSpectrum.ext
    rw [finitePlaceEquiv_asIdeal]
    exact hσ
  refine ⟨absoluteValueExtensionConjugate
      (HeightOneSpectrum.adicAbv K v) w₀ σ⁻¹, ?_⟩
  apply Subtype.ext
  rw [finitePlaceExtensionCentreInFibre_coe,
    finitePlaceExtensionCentre_conjugate]
  simpa only [inv_inv] using hplace

/-- Every finite place of `L` above `v` is the centre of an exact extension
of the normalized absolute value at `v`. -/
theorem finitePlaceExtensionCentreInFibre_surjective
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective
      (finitePlaceExtensionCentreInFibre
        (K := K) (L := L) v) := by
  intro W
  let M := finiteNormalClosure K L
  let e : L →ₐ[K] M :=
    finiteNormalClosureEmbedding K L
  let : Algebra L M :=
    e.toRingHom.toAlgebra
  let : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq'
      e.comp_algebraMap.symm
  let : FiniteDimensional L M :=
    FiniteDimensional.right K L M
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 M) W.1.asIdeal
  let : Q.IsMaximal :=
    hQmax
  let U : HeightOneSpectrum (𝓞 M) :=
    { asIdeal := Q
      isPrime := hQmax.isPrime
      ne_bot :=
        Ideal.IsMaximal.ne_bot_of_isIntegral_int Q }
  have hUbelowL :
      finitePlaceBelow (K := L) U = W.1 := by
    apply HeightOneSpectrum.ext
    exact hQover.over.symm
  have hUbelowK :
      finitePlaceBelow (K := K) U = v := by
    have htrans :
        finitePlaceBelow (K := K)
            (finitePlaceBelow (K := L) U) =
          finitePlaceBelow (K := K) U := by
      apply HeightOneSpectrum.ext
      exact
        Ideal.under_under
          (A := 𝓞 K) (B := 𝓞 L) (C := 𝓞 M) Q
    rw [← htrans, hUbelowL, W.2]
  let Uv :
      {U : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) U = v} :=
    ⟨U, hUbelowK⟩
  obtain ⟨uM, huM⟩ :=
    finitePlaceExtensionCentreInFibre_surjective_of_isGalois
      (K := K) (L := M) v Uv
  have hcentreM :
      finitePlaceExtensionCentre
          (K := K) (L := M) v uM = U :=
    congrArg Subtype.val huM
  have hcentreIdealM :
      finitePlaceExtensionCentreIdeal
          (K := K) (L := M) v uM = Q := by
    simpa only [finitePlaceExtensionCentre_asIdeal] using
      congrArg HeightOneSpectrum.asIdeal hcentreM
  let uL :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v) L :=
    { val :=
        uM.1.comp (f := algebraMap L M)
          (algebraMap L M).injective
      property := by
        intro x
        change
          uM.1
              (algebraMap L M
                (algebraMap K L x)) =
            HeightOneSpectrum.adicAbv K v x
        rw [← IsScalarTower.algebraMap_apply K L M]
        exact uM.2 x }
  refine ⟨uL, ?_⟩
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  ext x
  change
    x ∈ finitePlaceExtensionCentreIdeal
        (K := K) (L := L) v uL ↔
      x ∈ W.1.asIdeal
  rw [mem_finitePlaceExtensionCentreIdeal_iff]
  change
    uM.1 (algebraMap L M (x : L)) < 1 ↔
      x ∈ W.1.asIdeal
  have hmap :
      ((algebraMap (𝓞 L) (𝓞 M) x : 𝓞 M) : M) =
        algebraMap L M (x : L) :=
    rfl
  rw [← hmap]
  rw [← mem_finitePlaceExtensionCentreIdeal_iff
      (K := K) (L := M) v uM
      (algebraMap (𝓞 L) (𝓞 M) x),
    hcentreIdealM, hQover.over]
  rfl

/-- The exact normalized extensions of the finite absolute value at `v`
are canonically indexed by the finite places of `L` above `v`. -/
noncomputable def finitePlaceExtensionEquivAbove
    (v : HeightOneSpectrum (𝓞 K)) :
    AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v) L ≃
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v} :=
  Equiv.ofBijective
    (finitePlaceExtensionCentreInFibre
      (K := K) (L := L) v)
    ⟨finitePlaceExtensionCentreInFibre_injective
        (K := K) (L := L) v,
      finitePlaceExtensionCentreInFibre_surjective
        (K := K) (L := L) v⟩

@[simp]
theorem finitePlaceExtensionEquivAbove_coe
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceExtensionEquivAbove
        (K := K) (L := L) v w :
      HeightOneSpectrum (𝓞 L)) =
      finitePlaceExtensionCentre (K := K) (L := L) v w :=
  rfl

end Centre

end

end
