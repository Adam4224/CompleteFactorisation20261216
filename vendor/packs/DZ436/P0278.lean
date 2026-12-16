-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import DZ436.P0276
public import DZ436.P0273
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import DZ436.P0277
public import DZ436.P0265
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.RingTheory.Length

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Algebra.Units.LocalHomomorphismsAndPowers
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/Algebra/GroupWithZero/Units/Basic.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

namespace DedekindZetaZeroFree.TauCeti

theorem pow_mul_inv_pow_eq_zpow₀ {G₀ : Type*} [GroupWithZero G₀] {a : G₀} (ha : a ≠ 0) {i n : ℕ}
    (hi : i ≤ n) : a ^ i * a⁻¹ ^ (n - i) = a ^ (2 * (i : ℤ) - n) := by

  have hexp : 2 * (i : ℤ) - n = (i : ℤ) - ((n - i : ℕ) : ℤ) := by omega
  rw [hexp, zpow_sub₀ ha, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.SymmetricPower
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/SU2/SymmetricPower.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open Finset Matrix
open scoped TensorProduct

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

def toGL : SU2 →* GL (Fin 2) ℂ :=
  (Units.map (Submonoid.subtype _)).comp toUnits.toMonoidHom

@[simp]
theorem coe_toGL (g : SU2) :
    (toGL g : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)

theorem toGL_torusHom (z : Circle) :
    toGL (torusHom z) = diagGL ![Circle.toUnits z, (Circle.toUnits z)⁻¹] := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [coe_toGL, coe_torusHom, diagGL_coe]
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix_apply_zero_zero, torusMatrix_apply_zero_one, torusMatrix_apply_one_zero,
      torusMatrix_apply_one_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      Units.val_inv_eq_inv_val]

variable (d : ℕ)

noncomputable def symPower : Representation ℂ SU2 (Sym[ℂ]^d (Fin 2 → ℂ)) :=
  (symPowerRep ℂ 2 d).comp toGL

@[simp]
theorem symPower_apply (g : SU2) : symPower d g = symPowerRep ℂ 2 d (toGL g) := (rfl)

theorem symPower_apply_tprod (g : SU2) (v : Fin d → (Fin 2 → ℂ)) :
    symPower d g (⨂ₛ[ℂ] i, v i) = ⨂ₛ[ℂ] i, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v i := by
  simp only [symPower_apply, symPowerRep, Representation.symmetricPower_apply_tprod,
    stdRep_apply_apply, coe_toGL]

@[simp]
theorem finrank_symPower : Module.finrank ℂ (Sym[ℂ]^d (Fin 2 → ℂ)) = d + 1 := by
  rw [SymmetricPower.finrank_eq, Module.finrank_fin_fun, Nat.multichoose_two]

theorem character_symPower_torusHom (z : Circle) :
    (symPower d).character (torusHom z)
      = ∑ i ∈ range (d + 1), (z : ℂ) ^ i * ((z : ℂ)⁻¹) ^ (d - i) := by
  rw [Representation.character, symPower_apply, toGL_torusHom, ← Representation.character,
    char_symPowerRep_diagonal, eval_hsymm_fin_two]
  refine sum_congr rfl fun i _ => ?_
  simp

theorem character_symPower_torusHom_zpow (z : Circle) :
    (symPower d).character (torusHom z)
      = ∑ i ∈ range (d + 1), (z : ℂ) ^ (2 * (i : ℤ) - d) := by
  rw [character_symPower_torusHom]

  exact sum_congr rfl fun i hi =>
    pow_mul_inv_pow_eq_zpow₀ (Circle.coe_ne_zero z) (Nat.lt_succ_iff.mp (mem_range.mp hi))

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.Weights
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/SU2/Weight.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open Finset Matrix
open scoped TensorProduct

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

variable (d : ℕ)

noncomputable def weightBasis : Module.Basis (Fin (d + 1)) ℂ (Sym[ℂ]^d(Fin 2 → ℂ)) :=
  ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).reindex (symFinTwoEquiv d)

theorem weightBasis_apply (i : Fin (d + 1)) :
    weightBasis d i =
      (Pi.basisFun ℂ (Fin 2)).symmetricPower d ((symFinTwoEquiv d).symm i) :=
  Module.Basis.reindex_apply _ _ _

theorem exists_weightBasis_eq_tprod (i : Fin (d + 1)) :
    ∃ f : Fin d → Fin 2, weightBasis d i = ⨂ₛ[ℂ] j, Pi.basisFun ℂ (Fin 2) (f j) := by
  obtain ⟨f, hf⟩ := DedekindZetaZeroFree.TauCeti.Sym.ofFn_surjective ((symFinTwoEquiv d).symm i)
  exact ⟨f, by rw [weightBasis_apply, ← hf, Module.Basis.symmetricPower_apply,
    SymmetricPower.tprodOfSym_ofFn]⟩

def weight (i : Fin (d + 1)) : ℤ := 2 * (i : ℕ) - (d : ℤ)

theorem weight_def (i : Fin (d + 1)) : weight d i = 2 * (i : ℕ) - (d : ℤ) := (rfl)

@[simp]
theorem weight_zero : weight d 0 = -(d : ℤ) := by simp [weight_def]

@[simp]
theorem weight_last : weight d (Fin.last d) = (d : ℤ) := by
  rw [weight_def, Fin.val_last]
  ring

theorem weight_injective : Function.Injective (weight d) := by
  intro i j hij
  rw [weight_def, weight_def] at hij
  exact Fin.ext (by omega)

theorem symPower_torusHom_weightBasis (z : Circle) (i : Fin (d + 1)) :
    symPower d (torusHom z) (weightBasis d i) = (z : ℂ) ^ weight d i • weightBasis d i := by
  have hi : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
  rw [weightBasis_apply, symPower_apply, toGL_torusHom,
    Representation.symmetricPower_apply,
    Module.Basis.map_symmetricPower_of_apply (Pi.basisFun ℂ (Fin 2)) _
      (fun j => ((![Circle.toUnits z, (Circle.toUnits z)⁻¹] j : ℂˣ) : ℂ))
      (stdRep_diagGL_apply_basisFun _)]
  congr 1

  rw [weight_def, ← pow_mul_inv_pow_eq_zpow₀ (Circle.coe_ne_zero z) hi]
  simp [coe_symFinTwoEquiv_symm_apply]

noncomputable def genericTorus : Circle := Circle.exp 1

private theorem coe_genericTorus_zpow_injective :
    Function.Injective fun m : ℤ => (genericTorus : ℂ) ^ m := by
  intro m n hmn
  have h : (genericTorus ^ m : Circle) = genericTorus ^ n :=
    Subtype.ext (by simpa only [Circle.coe_zpow] using hmn)
  rw [genericTorus, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, mul_one, mul_one] at h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  rcases eq_or_ne k 0 with rfl | hk0
  · have hmn' : (m : ℝ) = (n : ℝ) := by simpa using hk
    exact_mod_cast hmn'
  · refine absurd ?_ ((irrational_pi.intCast_mul (m := 2 * k) (by omega)).ne_int (m - n))
    push_cast
    linear_combination -hk

private theorem coe_genericTorus_zpow_weight_injective :
    Function.Injective fun i : Fin (d + 1) => (genericTorus : ℂ) ^ weight d i :=
  fun _ _ h => weight_injective d (coe_genericTorus_zpow_injective h)

variable {d}

theorem weightBasis_mem_of_repr_ne_zero {W : Submodule ℂ (Sym[ℂ]^d(Fin 2 → ℂ))}
    (hW : ∀ (z : Circle) (v : Sym[ℂ]^d(Fin 2 → ℂ)), v ∈ W → symPower d (torusHom z) v ∈ W)
    {w : Sym[ℂ]^d(Fin 2 → ℂ)} (hw : w ∈ W) {i : Fin (d + 1)}
    (hi : (weightBasis d).repr w i ≠ 0) : weightBasis d i ∈ W :=
  (weightBasis d).self_mem_of_repr_ne_zero (symPower_torusHom_weightBasis d genericTorus)
    (coe_genericTorus_zpow_weight_injective d) (hW genericTorus) hw hi

theorem eq_span_weightBasis_mem {W : Submodule ℂ (Sym[ℂ]^d(Fin 2 → ℂ))}
    (hW : ∀ (z : Circle) (v : Sym[ℂ]^d(Fin 2 → ℂ)), v ∈ W → symPower d (torusHom z) v ∈ W) :
    W = Submodule.span ℂ {v | ∃ i : Fin (d + 1), weightBasis d i = v ∧ v ∈ W} :=
  (weightBasis d).eq_span_self_mem (symPower_torusHom_weightBasis d genericTorus)
    (coe_genericTorus_zpow_weight_injective d) (hW genericTorus)

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.CharacterDensity
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/Completeness.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open Matrix Polynomial

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

private theorem trace_mul_character_symPower_torusHom (d : ℕ) (z : Circle) :
    Matrix.trace ((torusHom z : SU2) : Matrix (Fin 2) (Fin 2) ℂ)
        * (symPower (d + 1)).character (torusHom z)
      = (symPower (d + 2)).character (torusHom z) + (symPower d).character (torusHom z) := by
  have hz : (z : ℂ) ≠ 0 := z.coe_ne_zero
  have hstep : ∀ i : ℕ, ((z : ℂ) + ((z : ℂ))⁻¹) * (z : ℂ) ^ (2 * (i : ℤ) - ((d : ℤ) + 1))
      = (z : ℂ) ^ (2 * (i : ℤ) - (d : ℤ)) + (z : ℂ) ^ (2 * (i : ℤ) - ((d : ℤ) + 2)) := by
    intro i
    have hsucc : 2 * (i : ℤ) - (d : ℤ) = (2 * (i : ℤ) - ((d : ℤ) + 1)) + 1 := by ring
    have hpred : 2 * (i : ℤ) - ((d : ℤ) + 2) = (2 * (i : ℤ) - ((d : ℤ) + 1)) - 1 := by ring
    rw [hsucc, hpred, zpow_add_one₀ hz, zpow_sub_one₀ hz]
    field_simp
  rw [coe_torusHom, trace_torusMatrix, character_symPower_torusHom_zpow,
    character_symPower_torusHom_zpow, character_symPower_torusHom_zpow]
  push_cast
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun i : ℕ => (z : ℂ) ^ (2 * (i : ℤ) - (d : ℤ))) (d + 1),
    Finset.sum_range_succ (fun i : ℕ => (z : ℂ) ^ (2 * (i : ℤ) - ((d : ℤ) + 2))) (d + 2)]
  push_cast

  have hlast : 2 * ((d : ℤ) + 1) - (d : ℤ) = (d : ℤ) + 2 := by ring
  have hlast' : 2 * ((d : ℤ) + 2) - ((d : ℤ) + 2) = (d : ℤ) + 2 := by ring
  rw [hlast, hlast']
  ring

theorem trace_mul_character_symPower (d : ℕ) (g : SU2) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) * (symPower (d + 1)).character g
      = (symPower (d + 2)).character g + (symPower d).character g := by
  have h : (fun g : SU2 => Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
        * (symPower (d + 1)).character g)
      = fun g : SU2 => (symPower (d + 2)).character g + (symPower d).character g := by
    refine eq_of_conjInvariant_of_eqOn_torus (fun u g => ?_) (fun u g => ?_) fun x hx => ?_
    · rw [(trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩)).symm, Representation.char_conj]
    · rw [Representation.char_conj, Representation.char_conj]
    · obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hx
      exact trace_mul_character_symPower_torusHom d z
  exact congrFun h g

@[simp]
theorem character_symPower_zero (g : SU2) : (symPower 0).character g = 1 := by
  have h : (fun g : SU2 => (symPower 0).character g) = fun _ : SU2 => (1 : ℂ) := by
    refine eq_of_conjInvariant_of_eqOn_torus (fun u g => Representation.char_conj _ g u)
      (fun _ _ => rfl) fun x hx => ?_
    obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hx
    simp [character_symPower_torusHom]
  exact congrFun h g

@[simp]
theorem character_symPower_one_eq_trace (g : SU2) :
    (symPower 1).character g = Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : (fun g : SU2 => (symPower 1).character g)
      = fun g : SU2 => Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine eq_of_conjInvariant_of_eqOn_torus (fun u g => Representation.char_conj _ g u)
      (fun u g => (trace_eq_of_isConj (isConj_iff.mpr ⟨u, rfl⟩)).symm) fun x hx => ?_
    obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hx
    rw [character_symPower_torusHom_zpow, coe_torusHom, trace_torusMatrix,
      Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [_root_.zpow_neg_one, zpow_one]
    ring
  exact congrFun h g

theorem character_symPower_eq_chebyshevU_eval (d : ℕ) (g : SU2) :
    (symPower d).character g
      = (Chebyshev.U ℂ d).eval (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [character_symPower_zero]
  | one => simp [character_symPower_one_eq_trace, Chebyshev.U_one]; ring
  | more n ihn ihn1 =>
    have hrec := trace_mul_character_symPower n g
    have hU : (Chebyshev.U ℂ ((n : ℤ) + 2))
        = 2 * X * Chebyshev.U ℂ ((n : ℤ) + 1) - Chebyshev.U ℂ (n : ℤ) :=
      Chebyshev.U_add_two ℂ (n : ℤ)
    have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast, hU, ← hcast1]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [← ihn, ← ihn1]
    linear_combination -hrec

private theorem continuous_trace :
    Continuous fun g : SU2 => Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  Continuous.matrix_trace continuous_subtype_val

theorem continuous_character_symPower (d : ℕ) :
    Continuous fun g : SU2 => (symPower d).character g := by
  have h : (fun g : SU2 => (symPower d).character g)
      = fun g : SU2 => (Chebyshev.U ℂ d).eval (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) :=
    funext (character_symPower_eq_chebyshevU_eval d)
  rw [h]
  exact (Chebyshev.U ℂ d).continuous.comp (continuous_trace.div_const 2)

noncomputable def symPowerCharacter (d : ℕ) : C(SU2, ℂ) :=
  ⟨fun g => (symPower d).character g, continuous_character_symPower d⟩

@[simp]
theorem symPowerCharacter_apply (d : ℕ) (g : SU2) :
    symPowerCharacter d g = (symPower d).character g := (rfl)

@[simp]
theorem symPowerCharacter_zero : symPowerCharacter 0 = 1 :=
  ContinuousMap.ext fun g => character_symPower_zero g

noncomputable def characterSpan : Submodule ℂ C(SU2, ℂ) :=
  Submodule.span ℂ (Set.range symPowerCharacter)

theorem symPowerCharacter_mem_characterSpan (d : ℕ) :
    symPowerCharacter d ∈ characterSpan :=
  Submodule.subset_span ⟨d, rfl⟩

theorem characterSpan_le_iff {p : Submodule ℂ C(SU2, ℂ)} :
    characterSpan ≤ p ↔ ∀ d : ℕ, symPowerCharacter d ∈ p := by
  rw [characterSpan, Submodule.span_le, Set.range_subset_iff]
  rfl

private theorem symPowerCharacter_one_mul_symPowerCharacter_mem (d : ℕ) :
    symPowerCharacter 1 * symPowerCharacter d ∈ characterSpan := by
  match d with
  | 0 =>
    rw [symPowerCharacter_zero, mul_one]
    exact symPowerCharacter_mem_characterSpan 1
  | (e + 1) =>
    have : symPowerCharacter 1 * symPowerCharacter (e + 1)
        = symPowerCharacter (e + 2) + symPowerCharacter e := by
      refine ContinuousMap.ext fun g => ?_
      simpa [character_symPower_one_eq_trace] using trace_mul_character_symPower e g
    rw [this]
    exact Submodule.add_mem _ (symPowerCharacter_mem_characterSpan _)
      (symPowerCharacter_mem_characterSpan _)

private theorem symPowerCharacter_one_mul_mem {f : C(SU2, ℂ)} (hf : f ∈ characterSpan) :
    symPowerCharacter 1 * f ∈ characterSpan := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    exact symPowerCharacter_one_mul_symPowerCharacter_mem d
  | zero => simp
  | add x y _ _ hx hy => simpa [mul_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa [mul_smul_comm] using Submodule.smul_mem _ a hx

theorem pow_symPowerCharacter_one_mem_characterSpan (n : ℕ) :
    symPowerCharacter 1 ^ n ∈ characterSpan := by
  induction n with
  | zero => simpa [← symPowerCharacter_zero] using symPowerCharacter_mem_characterSpan 0
  | succ n ih => rw [pow_succ']; exact symPowerCharacter_one_mul_mem ih

noncomputable def polyTrace (p : Polynomial ℝ) : C(SU2, ℂ) :=
  aeval (symPowerCharacter 1) p

private theorem polyTrace_mem_characterSpan (p : Polynomial ℝ) :
    polyTrace p ∈ characterSpan := by
  rw [polyTrace, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_of_tower_mem _ _ (pow_symPowerCharacter_one_mem_characterSpan i)

private theorem polyTrace_apply (p : Polynomial ℝ) {g : SU2} {t : ℝ}
    (ht : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) = (t : ℂ)) :
    polyTrace p g = ((p.eval t : ℝ) : ℂ) := by
  rw [polyTrace, aeval_eq_sum_range, p.eval_eq_sum_range]
  push_cast
  simp [ContinuousMap.sum_apply, ht, Complex.real_smul]

theorem exists_mem_characterSpan_norm_sub_lt {f : C(SU2, ℂ)}
    (hf : ∀ u g : SU2, f (u * g * u⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ characterSpan, ‖f - h‖ < ε := by

  set F : ℝ → ℂ := fun t => f (torusExp (Real.arccos (t / 2))) with hF
  have hFc : Continuous F :=
    f.continuous.comp (continuous_torusExp.comp
      (Real.continuous_arccos.comp (continuous_id.div_const 2)))
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn (-2) 2 (fun t => (F t).re)
    (Complex.continuous_re.comp hFc).continuousOn (ε / 3) (by positivity)
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn (-2) 2 (fun t => (F t).im)
    (Complex.continuous_im.comp hFc).continuousOn (ε / 3) (by positivity)
  refine ⟨polyTrace p₁ + Complex.I • polyTrace p₂,
    Submodule.add_mem _ (polyTrace_mem_characterSpan p₁)
      (Submodule.smul_mem _ _ (polyTrace_mem_characterSpan p₂)), ?_⟩
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun g => ?_

  obtain ⟨θ, hθ, hconj⟩ := exists_isConj_torusExp_mem_Icc g
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have harc : Real.arccos (2 * Real.cos θ / 2) = θ := by
    have hhalf : (2 : ℝ) * Real.cos θ / 2 = Real.cos θ := by ring
    rw [hhalf, Real.arccos_cos hθ.1 hθ.2]
  have hfg : f g = F (2 * Real.cos θ) := by
    rw [hF]
    simp only [harc]
    rw [← hu, hf]
  have htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [trace_eq_of_isConj hconj, trace_torusExp]
    push_cast
    ring
  have hmem : (2 * Real.cos θ) ∈ Set.Icc (-2 : ℝ) 2 := by
    constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have h₁ := hp₁ _ hmem
  have h₂ := hp₂ _ hmem

  have hval : (polyTrace p₁ + Complex.I • polyTrace p₂) g
      = ((p₁.eval (2 * Real.cos θ) : ℝ) : ℂ)
        + Complex.I * ((p₂.eval (2 * Real.cos θ) : ℝ) : ℂ) := by
    simp [polyTrace_apply p₁ htr, polyTrace_apply p₂ htr]
  rw [ContinuousMap.sub_apply, hfg, hval]
  have hsplit : F (2 * Real.cos θ)
        - (((p₁.eval (2 * Real.cos θ) : ℝ) : ℂ)
          + Complex.I * ((p₂.eval (2 * Real.cos θ) : ℝ) : ℂ))
      = ((((F (2 * Real.cos θ)).re - p₁.eval (2 * Real.cos θ) : ℝ)) : ℂ)
        + Complex.I * ((((F (2 * Real.cos θ)).im - p₂.eval (2 * Real.cos θ) : ℝ)) : ℂ) := by
    push_cast
    linear_combination -Complex.re_add_im (F (2 * Real.cos θ))
  have h₁' : |(F (2 * Real.cos θ)).re - p₁.eval (2 * Real.cos θ)| < ε / 3 := by
    rw [abs_sub_comm]; exact h₁
  have h₂' : |(F (2 * Real.cos θ)).im - p₂.eval (2 * Real.cos θ)| < ε / 3 := by
    rw [abs_sub_comm]; exact h₂
  rw [hsplit]
  calc ‖((((F (2 * Real.cos θ)).re - p₁.eval (2 * Real.cos θ) : ℝ)) : ℂ)
          + Complex.I * ((((F (2 * Real.cos θ)).im - p₂.eval (2 * Real.cos θ) : ℝ)) : ℂ)‖
      ≤ |(F (2 * Real.cos θ)).re - p₁.eval (2 * Real.cos θ)|
        + |(F (2 * Real.cos θ)).im - p₂.eval (2 * Real.cos θ)| := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε := by linarith

theorem mem_topologicalClosure_characterSpan_iff {f : C(SU2, ℂ)} :
    f ∈ characterSpan.topologicalClosure ↔ ∀ u g : SU2, f (u * g * u⁻¹) = f g := by
  constructor
  · intro hf u g
    have hspan : Set.EqOn (fun h : C(SU2, ℂ) => h (u * g * u⁻¹)) (fun h : C(SU2, ℂ) => h g)
        (characterSpan : Set C(SU2, ℂ)) := by
      intro h hh
      induction hh using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨d, rfl⟩ := hx
        exact Representation.char_conj _ g u
      | zero => rfl
      | add x y _ _ hx hy => simpa using congrArg₂ (· + ·) hx hy
      | smul a x _ hx => simpa using congrArg (a * ·) hx
    refine hspan.closure (continuous_eval_const _) (continuous_eval_const _) ?_
    rwa [← Submodule.topologicalClosure_coe]
  · intro hf
    have hclosure : f ∈ closure (characterSpan : Set C(SU2, ℂ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨h, hh, hlt⟩ := exists_mem_characterSpan_norm_sub_lt hf hε
      exact ⟨h, hh, by rwa [dist_eq_norm]⟩
    rwa [← Submodule.topologicalClosure_coe] at hclosure

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.WeylCharacterFormula
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/Weyl/Character.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open Finset

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

variable (d : ℕ)

theorem sub_inv_mul_character_symPower_torusHom (z : Circle) :
    ((z : ℂ) - (z : ℂ)⁻¹) * (symPower d).character (torusHom z)
      = (z : ℂ) ^ (d + 1) - ((z : ℂ)⁻¹) ^ (d + 1) := by
  have hz : (z : ℂ) ≠ 0 := z.coe_ne_zero
  rw [character_symPower_torusHom_zpow, mul_sum]
  have key : ∀ i ∈ range (d + 1),
      ((z : ℂ) - (z : ℂ)⁻¹) * (z : ℂ) ^ (2 * (i : ℤ) - d)
        = (z : ℂ) ^ (2 * ((i + 1 : ℕ) : ℤ) - d - 1) - (z : ℂ) ^ (2 * (i : ℤ) - d - 1) := by
    intro i _
    have hsplit : (z : ℂ) - (z : ℂ)⁻¹ = (z : ℂ) ^ (1 : ℤ) - (z : ℂ) ^ (-1 : ℤ) := by
      simp
    rw [hsplit, sub_mul, ← zpow_add₀ hz, ← zpow_add₀ hz]
    congr 2 <;> push_cast <;> ring
  rw [sum_congr rfl key, sum_range_sub (fun j : ℕ => (z : ℂ) ^ (2 * (j : ℤ) - d - 1)) (d + 1),
    inv_pow, ← zpow_natCast (z : ℂ) (d + 1)]
  have hbot : (0 : ℤ) - (d : ℤ) - 1 = -((d : ℤ) + 1) := by ring
  have htop : 2 * ((d : ℤ) + 1) - (d : ℤ) - 1 = (d : ℤ) + 1 := by ring
  push_cast
  rw [hbot, zpow_neg, htop]

theorem character_symPower_torusHom_of_sq_eq_one {z : Circle} (hz : (z : ℂ) ^ 2 = 1) :
    (symPower d).character (torusHom z) = ((d : ℂ) + 1) * (z : ℂ) ^ d := by
  have hz0 : (z : ℂ) ≠ 0 := z.coe_ne_zero
  have hpow : ((z : ℂ) ^ d) * ((z : ℂ) ^ d) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, hz, one_pow]
  rw [character_symPower_torusHom_zpow]
  have hterm : ∀ i ∈ range (d + 1), (z : ℂ) ^ (2 * (i : ℤ) - d) = (z : ℂ) ^ d := by
    intro i _
    have hsq : (z : ℂ) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, ← pow_two]
      exact hz
    have h2 : (z : ℂ) ^ (2 * (i : ℤ)) = 1 := by
      rw [zpow_mul, hsq, one_zpow]
    rw [zpow_sub₀ hz0, h2, zpow_natCast, one_div, eq_comm]
    exact eq_inv_of_mul_eq_one_left hpow
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

private theorem exp_sub_exp_neg_mul_I (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-((t : ℂ) * Complex.I))
      = 2 * Complex.I * (Real.sin t : ℂ) := by
  have h := exp_mul_I_sub_exp_mul_I t (-t)
  simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, add_self_div_two, add_neg_cancel,
    zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h]
  ring

theorem sin_mul_character_symPower_torusExp (θ : ℝ) :
    (Real.sin θ : ℂ) * (symPower d).character (torusExp θ)
      = (Real.sin (((d : ℝ) + 1) * θ) : ℂ) := by
  have hI : (2 : ℂ) * Complex.I ≠ 0 := by
    simp [Complex.I_ne_zero]
  refine mul_left_cancel₀ hI ?_
  have hz : ((Circle.exp θ : Circle) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) :=
    Circle.coe_exp θ
  have hden : ((Circle.exp θ : Circle) : ℂ) - ((Circle.exp θ : Circle) : ℂ)⁻¹
      = 2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [hz, ← Complex.exp_neg, exp_sub_exp_neg_mul_I]
  have h₁ : ((d : ℂ) + 1) * ((θ : ℂ) * Complex.I)
      = ((((d : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h₂ : ((d : ℂ) + 1) * -((θ : ℂ) * Complex.I)
      = -(((((d : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hnum : ((Circle.exp θ : Circle) : ℂ) ^ (d + 1)
      - (((Circle.exp θ : Circle) : ℂ)⁻¹) ^ (d + 1)
      = 2 * Complex.I * (Real.sin (((d : ℝ) + 1) * θ) : ℂ) := by
    rw [hz, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_add,
      Nat.cast_one, h₁, h₂, exp_sub_exp_neg_mul_I]
  rw [torusExp_def, ← mul_assoc, ← hden, sub_inv_mul_character_symPower_torusHom d (Circle.exp θ)]
  exact hnum

theorem character_symPower_torusExp_eq_sin_div_sin {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (symPower d).character (torusExp θ)
      = ((Real.sin (((d : ℝ) + 1) * θ) / Real.sin θ : ℝ) : ℂ) := by
  have hθ' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  rw [Complex.ofReal_div, eq_div_iff hθ', mul_comm]
  exact sin_mul_character_symPower_torusExp d θ

theorem character_symPower_torusExp_of_sin_eq_zero {θ : ℝ} (hθ : Real.sin θ = 0) :
    (symPower d).character (torusExp θ) = ((d : ℂ) + 1) * (Real.cos θ : ℂ) ^ d := by
  have hz : ((Circle.exp θ : Circle) : ℂ) = (Real.cos θ : ℂ) := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hθ]
    simp
  have hcos : Real.cos θ ^ 2 = 1 := by
    have hpyth := Real.sin_sq_add_cos_sq θ
    rw [hθ] at hpyth
    simpa using hpyth
  have hsq : ((Circle.exp θ : Circle) : ℂ) ^ 2 = 1 := by
    rw [hz, ← Complex.ofReal_pow, hcos, Complex.ofReal_one]
  rw [torusExp_def, character_symPower_torusHom_of_sq_eq_one d hsq, hz]

@[simp]
theorem conj_character_symPower_torusExp (θ : ℝ) :
    (starRingEnd ℂ) ((symPower d).character (torusExp θ))
      = (symPower d).character (torusExp θ) := by
  rcases eq_or_ne (Real.sin θ) 0 with hθ | hθ
  · rw [character_symPower_torusExp_of_sin_eq_zero d hθ]
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, Complex.conj_ofReal]
  · rw [character_symPower_torusExp_eq_sin_div_sin d hθ, Complex.conj_ofReal]

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.SymmetricPowerIrreducibility
section








/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/SU2/Irreducible.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: import/module surface and TauCeti-owned namespace references only;
root Mathlib extensions are retained. Proof bodies otherwise unchanged.
License: vendor root LICENSE.
-/

open Finset Matrix Module
open scoped TensorProduct

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

variable (d : ℕ)

noncomputable def mixMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

private theorem mixMatrix_apply_ne_zero (i j : Fin 2) : mixMatrix i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [mixMatrix]

theorem mixMatrix_mem : mixMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mixMatrix, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  · rw [mixMatrix, Matrix.det_fin_two_of]
    norm_num

noncomputable def mixElement : SU2 := ⟨mixMatrix, mixMatrix_mem⟩

private theorem coe_mixElement :
    (mixElement : Matrix (Fin 2) (Fin 2) ℂ) = mixMatrix := (rfl)

private theorem repr_mulVec_basisFun (A : Matrix (Fin 2) (Fin 2) ℂ) (k l : Fin 2) :
    (Pi.basisFun ℂ (Fin 2)).repr (A *ᵥ Pi.basisFun ℂ (Fin 2) k) l = A l k := by
  simp [Matrix.mulVec_single]

private theorem weightBasis_eq_reindex :
    weightBasis d = ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).reindex (symFinTwoEquiv d) :=
  DFunLike.coe_injective (funext fun i => (weightBasis_apply d i).trans
    (Basis.reindex_apply _ _ i).symm)

private theorem symFinTwoEquiv_symm_last :
    (symFinTwoEquiv d).symm (Fin.last d) = DedekindZetaZeroFree.TauCeti.Sym.ofFn fun _ : Fin d => (0 : Fin 2) := by
  refine Sym.coe_injective ?_
  rw [coe_symFinTwoEquiv_symm_apply, DedekindZetaZeroFree.TauCeti.Sym.coe_ofFn, List.ofFn_const, Multiset.coe_replicate]
  simp

private theorem repr_symPower_mixElement_weightBasis_last_ne_zero (i : Fin (d + 1)) :
    (weightBasis d).repr (symPower d mixElement (weightBasis d i)) (Fin.last d) ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_weightBasis_eq_tprod d i
  rw [hf, weightBasis_eq_reindex, Basis.repr_reindex_apply, symFinTwoEquiv_symm_last,
    symPower_apply_tprod, coe_mixElement, SymmetricPower.repr_basis_symmetricPower_tprod_ofFn_const]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [repr_mulVec_basisFun]; exact mixMatrix_apply_ne_zero 0 (f j)

private theorem repr_symPower_mixElement_weightBasis_last_ne_zero' (i : Fin (d + 1)) :
    (weightBasis d).repr (symPower d mixElement (weightBasis d (Fin.last d))) i ≠ 0 := by
  have hf : weightBasis d (Fin.last d) =
      ⨂ₛ[ℂ] (_ : Fin d), Pi.basisFun ℂ (Fin 2) 0 := by
    rw [weightBasis_apply, symFinTwoEquiv_symm_last, Basis.symmetricPower_apply,
      SymmetricPower.tprodOfSym_ofFn]
  rw [hf, weightBasis_eq_reindex, Basis.repr_reindex_apply, symPower_apply_tprod, coe_mixElement]
  exact SymmetricPower.repr_basis_symmetricPower_tprod_const_ne_zero _
    (fun l => by rw [repr_mulVec_basisFun]; exact mixMatrix_apply_ne_zero l 0) _

theorem isIrreducible_symPower : Representation.IsIrreducible (symPower d) := by
  have hnt : Nontrivial (Sym[ℂ]^d(Fin 2 → ℂ)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_symPower]; omega)
  refine { eq_bot_or_eq_top := fun σ => ?_ }
  rcases eq_or_ne σ ⊥ with hσ | hσ
  · exact Or.inl hσ
  refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
  rw [Subrepresentation.toSubmodule_top]
  have hW : ∀ (z : Circle) (v : Sym[ℂ]^d(Fin 2 → ℂ)), v ∈ σ.toSubmodule →
      symPower d (torusHom z) v ∈ σ.toSubmodule :=
    fun z _ hv => σ.apply_mem_toSubmodule (torusHom z) hv

  have hex : ∃ i, weightBasis d i ∈ σ.toSubmodule := by
    by_contra hcon

    have hempty : {v : Sym[ℂ]^d(Fin 2 → ℂ) | ∃ i, weightBasis d i = v ∧ v ∈ σ.toSubmodule} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 (by rintro v ⟨i, rfl, hv⟩; exact hcon ⟨i, hv⟩)
    refine hσ (Subrepresentation.toSubmodule_injective ?_)
    rw [Subrepresentation.toSubmodule_bot, eq_span_weightBasis_mem hW, hempty,
      Submodule.span_empty]

  obtain ⟨i, hi⟩ := hex
  have hlast : weightBasis d (Fin.last d) ∈ σ.toSubmodule :=
    weightBasis_mem_of_repr_ne_zero hW (σ.apply_mem_toSubmodule mixElement hi)
      (repr_symPower_mixElement_weightBasis_last_ne_zero d i)
  have hall : ∀ i, weightBasis d i ∈ σ.toSubmodule := fun i =>
    weightBasis_mem_of_repr_ne_zero hW (σ.apply_mem_toSubmodule mixElement hlast)
      (repr_symPower_mixElement_weightBasis_last_ne_zero' d i)
  rw [eq_top_iff, ← (weightBasis d).span_eq]
  exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hall i)

@[simp]
theorem nonempty_equiv_symPower_iff (e : ℕ) :
    Nonempty ((symPower d).Equiv (symPower e)) ↔ d = e := by
  refine ⟨fun ⟨f⟩ => ?_, fun h => h ▸ ⟨Representation.Equiv.refl _⟩⟩
  have hrank : Module.finrank ℂ (Sym[ℂ]^d(Fin 2 → ℂ)) = Module.finrank ℂ (Sym[ℂ]^e(Fin 2 → ℂ)) :=
    f.toLinearEquiv.finrank_eq
  rw [finrank_symPower, finrank_symPower] at hrank
  omega

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SU2.IrreducibleClassification
section












/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/Exhaustion.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open Matrix
open scoped InnerProductSpace TensorProduct

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

variable (d : ℕ)

noncomputable def weightEquiv : Sym[ℂ]^d(Fin 2 → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  (weightBasis d).equiv (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis (Equiv.refl _)

noncomputable def symPowerModel : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d + 1))) :=
  .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap ((weightEquiv d).conj (symPower d g))
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' g h := by ext x; simp [LinearEquiv.conj_apply] }

@[simp]
theorem weightEquiv_weightBasis (i : Fin (d + 1)) :
    weightEquiv d (weightBasis d i) = EuclideanSpace.single i 1 := by
  rw [weightEquiv, Module.Basis.equiv_apply, OrthonormalBasis.coe_toBasis,
    Equiv.refl_apply, EuclideanSpace.basisFun_apply]

@[simp]
theorem weightEquiv_symm_single (i : Fin (d + 1)) :
    (weightEquiv d).symm (EuclideanSpace.single i 1) = weightBasis d i :=
  (LinearEquiv.symm_apply_eq _).2 (weightEquiv_weightBasis d i).symm

@[simp]
theorem symPowerModel_apply (g : SU2) (x : EuclideanSpace ℂ (Fin (d + 1))) :
    symPowerModel d g x = weightEquiv d (symPower d g ((weightEquiv d).symm x)) := (rfl)

private theorem continuous_mulVec (w : Fin 2 → ℂ) :
    Continuous fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ continuous_const
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_weightEquiv_symPower_tprod (v : Fin d → (Fin 2 → ℂ)) :
    Continuous fun g : SU2 ↦ weightEquiv d (symPower d g (⨂ₛ[ℂ] j, v j)) := by
  have hΦ : Continuous
      ((weightEquiv d).toLinearMap.compMultilinearMap (SymmetricPower.tprod ℂ)) :=
    MultilinearMap.continuous_of_finiteDimensional _
  have hv : Continuous fun g : SU2 ↦ fun j ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v j :=
    continuous_pi fun j ↦ continuous_mulVec (v j)
  exact (hΦ.comp hv).congr fun g ↦ by simp

private theorem continuous_weightEquiv_symPower (x : Sym[ℂ]^d(Fin 2 → ℂ)) :
    Continuous fun g : SU2 ↦ weightEquiv d (symPower d g x) := by
  have hb : ∀ i : Fin (d + 1),
      Continuous fun g : SU2 ↦ weightEquiv d (symPower d g (weightBasis d i)) := fun i ↦ by
    obtain ⟨f, hf⟩ := exists_weightBasis_eq_tprod d i
    rw [hf]
    exact continuous_weightEquiv_symPower_tprod d _
  have hx : (fun g : SU2 ↦ weightEquiv d (symPower d g x)) =
      fun g : SU2 ↦ ∑ i, (weightBasis d).repr x i •
        weightEquiv d (symPower d g (weightBasis d i)) := by
    funext g
    calc weightEquiv d (symPower d g x)
        = weightEquiv d (symPower d g (∑ i, (weightBasis d).repr x i • weightBasis d i)) := by
          rw [(weightBasis d).sum_repr x]
      _ = ∑ i, (weightBasis d).repr x i • weightEquiv d (symPower d g (weightBasis d i)) := by
          simp only [map_sum, map_smul]
  rw [hx]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const_smul ((weightBasis d).repr x i)).comp (hb i)

theorem continuous_symPowerModel : Continuous (symPowerModel d) :=
  continuous_clm_apply.2 fun y ↦ by
    simpa using continuous_weightEquiv_symPower d ((weightEquiv d).symm y)

noncomputable def symPowerModelEquiv : (symPower d).Equiv (symPowerModel d).toRepresentation :=
  Representation.Equiv.mk (weightEquiv d) fun g ↦ LinearMap.ext fun v ↦ by
    simp [_root_.ContRepresentation.toMonoidHom_apply]

@[simp]
theorem symPowerModelEquiv_toLinearEquiv :
    (symPowerModelEquiv d).toLinearEquiv = weightEquiv d := by
  rw [symPowerModelEquiv, Representation.Equiv.toLinearEquiv_mk']

@[simp]
theorem symPowerModelEquiv_apply (x : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerModelEquiv d x = weightEquiv d x := by
  rw [symPowerModelEquiv, Representation.Equiv.mk_apply]

@[simp]
theorem character_symPowerModel :
    ContRepresentation.character (symPowerModel d) (continuous_symPowerModel d) =
      symPowerCharacter d :=
  ContinuousMap.ext fun g ↦ by
    rw [symPowerCharacter_apply, Representation.char_iso (symPowerModelEquiv d)]
    exact congrFun (ContRepresentation.coe_character _ _) g

theorem isIrreducible_symPowerModel :
    Representation.IsIrreducible (symPowerModel d).toRepresentation :=
  Representation.isIrreducible_of_linearEquiv (weightEquiv d)
    (fun g v ↦ by simp [_root_.ContRepresentation.toMonoidHom_apply])
    (isIrreducible_symPower d)

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Algebra.IntegerGeometricTails
section







namespace DedekindZetaZeroFree.KPRankOneMellinShellReassembly

open scoped Topology

set_option maxHeartbeats 800000 in

theorem finite_geometric_tail (c : ℤ → ℂ) (C r : ℂ)
    (hr : r ≠ 0) (hrnorm : ‖r‖ < 1) (nmin n₀ : ℤ) (hle : nmin ≤ n₀)
    (htail : ∀ j : ℤ, n₀ ≤ j → c j = C) :
    HasSum (fun k : ℕ => c (nmin + (k : ℤ)) * r ^ (nmin + (k : ℤ)))
      ((∑ j ∈ Finset.Ico nmin n₀, c j * r ^ j) +
        C * r ^ n₀ / (1 - r)) := by
  let d : ℕ := (n₀ - nmin).toNat
  have hd : nmin + (d : ℤ) = n₀ := by
    dsimp [d]
    omega
  have hgeom : HasSum (fun k : ℕ => C * r ^ n₀ * r ^ k)
      (C * r ^ n₀ / (1 - r)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hrnorm).mul_left (C * r ^ n₀)
  have hshift : HasSum
      (fun k : ℕ => c (nmin + ((k + d : ℕ) : ℤ)) *
        r ^ (nmin + ((k + d : ℕ) : ℤ)))
      (C * r ^ n₀ / (1 - r)) := by
    apply hgeom.congr_fun
    intro k
    have he : nmin + ((k + d : ℕ) : ℤ) = n₀ + (k : ℤ) := by
      push_cast
      omega
    rw [he, htail _ (by omega), zpow_add₀ hr, zpow_natCast]
    ring
  have hfinite :
      (∑ k ∈ Finset.range d, c (nmin + (k : ℤ)) * r ^ (nmin + (k : ℤ))) =
      ∑ j ∈ Finset.Ico nmin n₀, c j * r ^ j := by
    apply Finset.sum_bij (fun (k : ℕ) _ => nmin + (k : ℤ))
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Ico]
      omega
    · intro k hk l hl he
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨(j - nmin).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · omega
    · intro k hk
      rfl
  simpa only [hfinite] using
    hshift.sum_range_add (f := fun k : ℕ =>
      c (nmin + (k : ℤ)) * r ^ (nmin + (k : ℤ))) (k := d)

end DedekindZetaZeroFree.KPRankOneMellinShellReassembly

end

-- Begin source: DedekindZetaZeroFree.Algebra.Matrices.DependentBlockDeterminant
section




/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/LinearAlgebra/Matrix/Block.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



namespace Matrix

@[simp]
public theorem det_blockDiagonal' {o R : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by

  let _ : LinearOrder o := Equiv.linearOrder (Fintype.equivFin o)
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← det_reindex_self (Equiv.sigmaSubtype i)]
  congr 1
  ext j k

  simp [toSquareBlock_def, Equiv.sigmaSubtype]

end Matrix

end

-- Begin source: DedekindZetaZeroFree.Algebra.LinearAlgebra.CoordinateVectorSeparation
section





/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/LinearAlgebra/Pi.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



namespace LinearMap

public theorem toMatrix_piMap {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {κ κ' : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [∀ i, Finite (κ' i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (c : ∀ i, Module.Basis (κ' i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    toMatrix (Pi.basis b) (Pi.basis c) (piMap f) =
      Matrix.blockDiagonal' fun i ↦ toMatrix (b i) (c i) (f i) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [toMatrix_apply', Pi.basis_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

@[simp]
public theorem det_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    (piMap f).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← det_toMatrix (Pi.basis b), toMatrix_piMap b b, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ det_toMatrix (b i) (f i)

end LinearMap

end

-- Begin source: DedekindZetaZeroFree.Algebra.LinearAlgebra.ProductTrace
section





/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/LinearAlgebra/Trace/Pi.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



namespace DedekindZetaZeroFree.TauCeti

universe u v w

variable {k : Type u} {ι : Type v} {M : Type w}
  [CommRing k] [Fintype ι]
  [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M]

@[simp]
theorem _root_.LinearMap.trace_piMap {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module.Free k (M i)]
    [∀ i, Module.Finite k (M i)] (f : ∀ i, M i →ₗ[k] M i) :
    LinearMap.trace k ((i : ι) → M i) (LinearMap.piMap f) =
      ∑ i, LinearMap.trace k (M i) (f i) := by
  classical
  let b (i : ι) := Module.Free.chooseBasis k (M i)
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basis b), LinearMap.toMatrix_piMap b b,
    Matrix.trace_blockDiagonal']
  simp_rw [LinearMap.trace_eq_matrix_trace k (b _)]

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.GroupAlgebra.ModuleRepresentations
section





/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/OfModule.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



namespace DedekindZetaZeroFree.TauCeti

namespace Representation

open scoped MonoidAlgebra

section Semiring

variable {k G : Type*} [CommSemiring k] [Monoid G]

variable (M : Type*) [AddCommMonoid M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

@[simp]
theorem ofModule'_apply (g : G) (x : M) :
    _root_.Representation.ofModule' (k := k) (G := G) M g x = MonoidAlgebra.single g (1 : k) • x :=
  rfl

theorem asAlgebraHom_ofModule' :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asAlgebraHom = Algebra.lsmul k k M := by
  rw [_root_.Representation.asAlgebraHom_def, _root_.Representation.ofModule']
  exact (MonoidAlgebra.lift k (Module.End k M) G).apply_symm_apply _

@[simp]
theorem asAlgebraHom_ofModule'_apply (r : k[G]) (x : M) :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asAlgebraHom r x = r • x := by
  rw [asAlgebraHom_ofModule']
  rfl

noncomputable def ofModule'AsModuleEquiv :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asModule ≃ₗ[k[G]] M where
  toFun := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv
  invFun := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.symm
  map_add' := map_add _
  map_smul' r x := by
    rw [RingHom.id_apply, _root_.Representation.asModuleEquiv_map_smul,
      asAlgebraHom_ofModule'_apply]
  left_inv := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.left_inv
  right_inv := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.right_inv

@[simp]
theorem ofModule'AsModuleEquiv_apply
    (x : (_root_.Representation.ofModule' (k := k) (G := G) M).asModule) :
    ofModule'AsModuleEquiv M x = x :=
  (rfl)

end Semiring

section Character

variable {k G : Type*} [Field k] [Monoid G]

@[simp]
theorem char_ofModule'_pi {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] [∀ i, Module k[G] (M i)] [∀ i, IsScalarTower k k[G] (M i)]
    [∀ i, FiniteDimensional k (M i)] (g : G) :
    (_root_.Representation.ofModule' (k := k) (G := G) ((i : ι) → M i)).character g =
      ∑ i, (_root_.Representation.ofModule' (k := k) (G := G) (M i)).character g :=
  LinearMap.trace_piMap fun i ↦ _root_.Representation.ofModule' (k := k) (G := G) (M i) g

@[simp]
theorem _root_.Representation.char_ofModule'_asModule {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : _root_.Representation k G V) (g : G) :
    (_root_.Representation.ofModule' (k := k) (G := G) ρ.asModule).character g = ρ.character g := by
  have h : _root_.Representation.ofModule' (k := k) (G := G) ρ.asModule g =
      ρ.asModuleEquiv.symm.conj (ρ g) := by
    ext x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      _root_.Representation.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply,
      ofModule'_apply, MonoidAlgebra.of_apply]
  rw [_root_.Representation.character, h, LinearMap.trace_conj', _root_.Representation.character]

end Character

end Representation

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.Algebra.ShiftedLegendrePolynomialUniqueness
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke.CircleAverage

open Polynomial

def Lc (ℓ k : ℕ) : ℤ := (-1) ^ k * (ℓ.choose k : ℤ) * ((ℓ + k).choose ℓ : ℤ)

private lemma Lc_rec (ℓ k : ℕ) :
    ((k + 1 : ℤ) ^ 2) * Lc ℓ (k + 1)
      = ((k : ℤ) * ((k + 1 : ℕ) : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1)) * Lc ℓ k := by
  by_cases hk : k < ℓ
  · have h1 : (ℓ.choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ)
        = (ℓ.choose k : ℤ) * ((ℓ - k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.choose_succ_right_eq ℓ k)
    have h2 : ((ℓ + (k + 1)).choose ℓ : ℤ) * ((k + 1 : ℕ) : ℤ)
        = ((ℓ + k).choose ℓ : ℤ) * ((ℓ + (k + 1) : ℕ) : ℤ) := by
      have h := Nat.choose_mul_succ_eq (ℓ + k) ℓ
      have e2 : ℓ + k + 1 - ℓ = k + 1 := by omega
      rw [e2] at h
      have e1 : ℓ + k + 1 = ℓ + (k + 1) := by omega
      rw [e1] at h
      exact_mod_cast h.symm
    have hkey : (k : ℤ) * ((k + 1 : ℕ) : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1)
        = -(((ℓ - k : ℕ) : ℤ) * ((ℓ + (k + 1) : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (le_of_lt hk)]
      push_cast
      ring
    have hXY : ((k + 1 : ℤ) ^ 2) * ((ℓ.choose (k + 1) : ℤ) * ((ℓ + (k + 1)).choose ℓ : ℤ))
        = (ℓ.choose k : ℤ) * ((ℓ + k).choose ℓ : ℤ)
          * (((ℓ - k : ℕ) : ℤ) * ((ℓ + (k + 1) : ℕ) : ℤ)) := by
      rw [show ((k + 1 : ℤ) ^ 2) * ((ℓ.choose (k + 1) : ℤ) * ((ℓ + (k + 1)).choose ℓ : ℤ))
            = ((ℓ.choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ))
              * (((ℓ + (k + 1)).choose ℓ : ℤ) * ((k + 1 : ℕ) : ℤ)) by push_cast; ring,
        h1, h2]
      ring
    have hp : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
    simp only [Lc]
    rw [show ((k + 1 : ℤ) ^ 2)
            * ((-1) ^ (k + 1) * (ℓ.choose (k + 1) : ℤ) * ((ℓ + (k + 1)).choose ℓ : ℤ))
          = (-1) ^ (k + 1)
            * (((k + 1 : ℤ) ^ 2) * ((ℓ.choose (k + 1) : ℤ) * ((ℓ + (k + 1)).choose ℓ : ℤ)))
          by ring,
      hXY, hp, hkey]
    ring
  · have hA1 : Lc ℓ (k + 1) = 0 := by
      simp only [Lc]
      have : ℓ.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    rw [hA1, mul_zero]
    rcases eq_or_lt_of_le (not_lt.mp hk) with h | h
    · subst h
      simp only [Lc]
      push_cast
      ring
    · have : ℓ.choose k = 0 := Nat.choose_eq_zero_of_lt h
      simp [Lc, this]

private lemma coeff_op {K : Type*} [Field K] (c : K) (R : Polynomial K) (k : ℕ) :
    (Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * R.derivative) +
      Polynomial.C c * R).coeff k
    = ((k + 1 : ℕ) : K) ^ 2 * R.coeff (k + 1)
      - (((k : ℕ) : K) * ((k + 1 : ℕ) : K) - c) * R.coeff k := by
  rcases k with _ | m
  · have e : Polynomial.X * (1 - Polynomial.X) * R.derivative
        = Polynomial.X * R.derivative - Polynomial.X ^ 2 * R.derivative := by ring
    rw [e]
    simp only [coeff_add, coeff_sub, coeff_derivative, coeff_C_mul, pow_two, mul_assoc,
      coeff_X_mul, coeff_X_mul_zero, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, mul_one,
      mul_zero, sub_zero, zero_add]
    ring
  · have e : Polynomial.X * (1 - Polynomial.X) * R.derivative
        = Polynomial.X * R.derivative - Polynomial.X ^ 2 * R.derivative := by ring
    rw [e]
    simp only [coeff_add, coeff_sub, coeff_derivative, coeff_C_mul, pow_two, mul_assoc,
      coeff_X_mul, Nat.cast_add, Nat.cast_one, add_mul, mul_add]
    ring

theorem polynomial_shiftedLegendre_ode_unique {K : Type*} [Field K] [CharZero K]
    (ℓ : ℕ) (Q : Polynomial K)
    (hQ : Polynomial.X * (1 - Polynomial.X) * Q.derivative.derivative +
      (1 - 2 * Polynomial.X) * Q.derivative +
      Polynomial.C ((ℓ : K) * ((ℓ : K) + 1)) * Q = 0) :
    Q = Polynomial.C (Q.eval 0) *
      (Polynomial.shiftedLegendre ℓ).map (Int.castRingHom K) := by
  set P : Polynomial K := (Polynomial.shiftedLegendre ℓ).map (Int.castRingHom K) with hP
  have hop : Polynomial.X * (1 - Polynomial.X) * Q.derivative.derivative +
        (1 - 2 * Polynomial.X) * Q.derivative
      = Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * Q.derivative) := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_C]
    ring
  have hQrec : ∀ k, ((k + 1 : ℕ) : K) ^ 2 * Q.coeff (k + 1)
      = (((k : ℕ) : K) * ((k + 1 : ℕ) : K) - (ℓ : K) * ((ℓ : K) + 1)) * Q.coeff k := by
    intro k
    have h := congrArg (fun p : Polynomial K => p.coeff k) hQ
    rw [hop] at h
    simp only [coeff_zero] at h
    rw [coeff_op] at h
    exact sub_eq_zero.mp h
  have hPcoeff : ∀ j, P.coeff j = (Lc ℓ j : K) := by
    intro j
    rw [hP, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
    simp only [Lc, Int.coe_castRingHom]
  have hPrec : ∀ k, ((k + 1 : ℕ) : K) ^ 2 * P.coeff (k + 1)
      = (((k : ℕ) : K) * ((k + 1 : ℕ) : K) - (ℓ : K) * ((ℓ : K) + 1)) * P.coeff k := by
    intro k
    rw [hPcoeff (k + 1), hPcoeff k]
    exact_mod_cast Lc_rec ℓ k
  have hcoeff : ∀ k, Q.coeff k = Q.coeff 0 * P.coeff k := by
    intro k
    induction k with
    | zero => rw [hPcoeff 0]; simp [Lc]
    | succ n ih =>
      have h1 := hQrec n
      have h2 := hPrec n
      rw [ih] at h1
      have hne : (((n + 1 : ℕ)) : K) ^ 2 ≠ 0 := by
        have : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        positivity
      have key : (((n + 1 : ℕ)) : K) ^ 2 * Q.coeff (n + 1)
          = (((n + 1 : ℕ)) : K) ^ 2 * (Q.coeff 0 * P.coeff (n + 1)) := by
        have e1 : (((n + 1 : ℕ)) : K) ^ 2 * (Q.coeff 0 * P.coeff (n + 1))
            = Q.coeff 0 * ((((n + 1 : ℕ)) : K) ^ 2 * P.coeff (n + 1)) := by ring
        rw [e1, h2, h1]
        ring
      exact mul_left_cancel₀ hne key
  have hQeq : Q = Polynomial.C (Q.coeff 0) * P := by
    ext k
    rw [hcoeff k]
    simp [Polynomial.coeff_C_mul]
  exact hQeq.trans (by rw [Polynomial.coeff_zero_eq_eval_zero])

end DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke.CircleAverage

end

-- Begin source: DedekindZetaZeroFree.Algebra.CompositionLengthBySubmoduleOrder
section






namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps

theorem length_le_of_strictMono_submodules
    {R S M N : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : Submodule R M → Submodule S N) (hf : StrictMono f) :
    Module.length R M ≤ Module.length S N := by
  rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
  exact Order.krullDim_le_of_strictMono f hf

end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps

end
