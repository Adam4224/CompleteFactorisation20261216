-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0183
public import DZ436.P0033
public import DZ436.P0052
public import DZ436.P0025
public import DZ436.P0023
public import DZ436.P0022
public import DZ436.P0027
public import DZ436.P0017
public import DZ436.P0086
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import DZ436.P0061
public import DZ436.P0141
public import DZ436.P0055
public import DZ436.P0068
public import DZ436.P0074
public import DZ436.P0099
public import DZ436.P0038
public import DZ436.P0106
public import DZ436.P0185
public import DZ436.P0046

@[expose] public section

-- Begin source: ClassFieldTheory.LocalFieldTheory.Padic.Cyclotomic.Unramified.CanonicalExtension
section
























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





















set_option autoImplicit false

/-!
# The canonical valuation on the unramified extension of `ℚ_p`

The unramified cyclotomic construction is proved for the additive exponential
valuation.  This file identifies that presentation, for
`ℚ_[p]`, with the concrete complete-DVF valuation used by the local class
field theory files.  It also specializes the least-exponent degree formula
to roots of unity of order `p ^ f - 1`.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open scoped WithZero

/-- A prime is coprime to one less than a positive power of itself. -/
theorem prime_coprime_pow_sub_one (p f : ℕ) [hp : Fact p.Prime]
    (hf : 0 < f) :
    p.Coprime (p ^ f - 1) := by
  rw [hp.out.coprime_iff_not_dvd]
  intro hdiv
  have hpow : p ∣ p ^ f := dvd_pow_self p hf.ne'
  have hpf : 1 ≤ p ^ f := one_le_pow₀ hp.out.one_le
  have hdiff : p ^ f - (p ^ f - 1) = 1 := by omega
  have hone : p ∣ 1 := by
    rw [← hdiff]
    exact Nat.dvd_sub hpow hdiv
  exact hp.out.ne_one ((Nat.dvd_one.mp hone))

/-- For `m = p^f - 1`, the least positive exponent with `p^d = 1 mod m`
is exactly `f`.  This is the arithmetic specialization used in
the unramified branch of local cyclotomic reciprocity. -/
theorem padicCyclotomicUnramifiedResidueDegree_prime_pow_sub_one
    (p f : ℕ) [hp : Fact p.Prime] (hf : 0 < f) :
    padicCyclotomicUnramifiedResidueDegree (p ^ f - 1) p
        (prime_coprime_pow_sub_one p f hf) = f := by
  let m := p ^ f - 1
  let hcop : p.Coprime m := prime_coprime_pow_sub_one p f hf
  let d := padicCyclotomicUnramifiedResidueDegree m p hcop
  have hp1 : 1 < p := hp.out.one_lt
  have hpf1 : 1 ≤ p ^ f := one_le_pow₀ hp.out.one_le
  have hmodf : p ^ f ≡ 1 [MOD m] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hpf1).2
    exact dvd_rfl
  have hdf : d ≤ f :=
    padicCyclotomicUnramifiedResidueDegree_le_of_modEq_one m p hcop hf hmodf
  have hdpos : 0 < d := padicCyclotomicUnramifiedResidueDegree_pos m p hcop
  have hdmod : p ^ d ≡ 1 [MOD m] :=
    padicCyclotomicUnramifiedResidueDegree_modEq_one m p hcop
  have hpd1 : 1 ≤ p ^ d := one_le_pow₀ hp.out.one_le
  have hmdiv : m ∣ p ^ d - 1 :=
    (Nat.modEq_iff_dvd' hpd1).1 hdmod.symm
  have hfd : f ≤ d := by
    by_contra hnot
    have hdf' : d < f := Nat.lt_of_not_ge hnot
    have hpdgt : 1 < p ^ d := Nat.one_lt_pow hdpos.ne' hp1
    have hmle : m ≤ p ^ d - 1 := Nat.le_of_dvd (by omega) hmdiv
    have hpowlt : p ^ d < p ^ f := Nat.pow_lt_pow_right hp1 hdf'
    dsimp [m] at hmle
    omega
  exact le_antisymm hdf hfd

/-! ## The canonical exponential valuation on `ℚ_p` -/

/-- The norm absolute value on `ℚ_p` is nonarchimedean in the literal sense
used in the unramified-extension construction. -/
theorem padicFieldAbsoluteValue_nonarchimedean
    (p : ℕ) [Fact p.Prime] :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (NormedField.toAbsoluteValue ℚ_[p]) := by
  apply LubinTate.Valuations.nonarchimedean_of_strong_triangle
  intro x y
  exact Padic.nonarchimedean x y

/-- The norm absolute value on `ℚ_p` is complete. -/
theorem padicFieldAbsoluteValue_complete
    (p : ℕ) [Fact p.Prime] :
    IsCompleteForAbsoluteValue (NormedField.toAbsoluteValue ℚ_[p]) := by
  rw [IsCompleteForAbsoluteValue]
  have huniform :
      (NormedField.toAbsoluteValue ℚ_[p]).uniformSpace =
        (inferInstance : UniformSpace ℚ_[p]) := by
    ext s
    rw [(AbsoluteValue.hasBasis_uniformity
      (NormedField.toAbsoluteValue ℚ_[p])).mem_iff,
      Metric.uniformity_basis_dist.mem_iff]
    have hdist : ∀ q : ℚ_[p] × ℚ_[p],
        dist q.1 q.2 =
          (NormedField.toAbsoluteValue ℚ_[p]) (q.1 - q.2) := by
      intro q
      rw [dist_eq_norm]
      rfl
    simp [hdist, AbsoluteValue.map_sub]
  rw [huniform]
  exact @Padic.instCompleteSpace p (inferInstance : Fact p.Prime)

/-- The norm absolute value on `ℚ_p` is nontrivial. -/
theorem padicFieldAbsoluteValue_isNontrivial
    (p : ℕ) [Fact p.Prime] :
    (NormedField.toAbsoluteValue ℚ_[p]).IsNontrivial := by
  refine ⟨(p : ℚ_[p]), ?_, ?_⟩
  · exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  · apply ne_of_lt
    exact Padic.norm_p_lt_one

/-- The canonical additive exponential valuation on `ℚ_p`, obtained from
the standard norm by the conversion `v(x) = -log |x|`. -/
noncomputable def padicFieldExponentialValuation
    (p : ℕ) [Fact p.Prime] :
    LubinTate.Valuations.ExponentialValuation ℚ_[p] :=
  absoluteValueExponentialValuation
    (NormedField.toAbsoluteValue ℚ_[p])
    (padicFieldAbsoluteValue_nonarchimedean p)

/-- The valuation ring of the preceding exponential valuation is literally the
valuation ring of the concrete complete-DVF package on `ℚ_p`. -/
theorem padicFieldExponentialValuationSubring_eq_completeDVF
    (p : ℕ) [Fact p.Prime] :
    LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
        (padicFieldExponentialValuation p) =
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.valuationSubring := by
  let a : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]
  let hn : LubinTate.Valuations.NonarchimedeanAbsoluteValue a :=
    padicFieldAbsoluteValue_nonarchimedean p
  let v : LubinTate.Valuations.ExponentialValuation ℚ_[p] :=
    padicFieldExponentialValuation p
  have hva :
      LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v =
        absoluteValueValuationSubring a hn := by
    exact associatedAbsoluteValue_valuationSubring_eq
      v (Real.exp 1) a hn
        (absoluteValueExponentialValuation_associated a hn)
  rw [hva]
  ext x
  rw [mem_absoluteValueValuationSubring_iff]
  change ‖x‖ ≤ 1 ↔
    x ∈ (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring
  let e : ℤ_[p] ≃+*
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p
  constructor
  · intro hx
    let z : ℤ_[p] := ⟨x, hx⟩
    have he : ((e z :
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring) :
          ℚ_[p]) = x := rfl
    rw [← he]
    exact (e z).property
  · intro hx
    let y : (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring :=
      ⟨x, hx⟩
    let z : ℤ_[p] := e.symm y
    have hez : e z = y := e.apply_symm_apply y
    have hcoe : (z : ℚ_[p]) = x := by
      calc
        (z : ℚ_[p]) = ((e z :
            (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring) :
              ℚ_[p]) := rfl
        _ = (y : ℚ_[p]) := congrArg
          (fun w : (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring =>
            (w : ℚ_[p])) hez
        _ = x := rfl
    have hz := PadicInt.norm_le_one z
    change ‖(z : ℚ_[p])‖ ≤ 1 at hz
    rw [hcoe] at hz
    exact hz

/-- The concrete complete `ℚ_p` valuation is Henselian, expressed through
the exponential valuation required by the unramified cyclotomic construction. -/
theorem padicCyclotomicUnramified_padicExponentialValuation_henselian
    (p : ℕ) [Fact p.Prime] :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
        (padicFieldExponentialValuation p)).valuation := by
  let a : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]
  let hn : LubinTate.Valuations.NonarchimedeanAbsoluteValue a :=
    padicFieldAbsoluteValue_nonarchimedean p
  have hva :
      LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
          (padicFieldExponentialValuation p) =
        absoluteValueValuationSubring a hn := by
    exact associatedAbsoluteValue_valuationSubring_eq
      (padicFieldExponentialValuation p)
      (Real.exp 1) a hn
      (absoluteValueExponentialValuation_associated a hn)
  rw [hva]
  intro f gbar hbar hne hfac hcop
  exact henselianValuation_of_complete a
    (padicFieldAbsoluteValue_complete p) hn hne hfac hcop

/-! ## Residue field and the `p ^ f - 1` cyclotomic degree -/

/-- The residue field of the exponential valuation on `ℚ_p` is canonically `ZMod p`.
The construction passes through the same valuation-subring equivalence used
by the concrete complete-DVF package. -/
noncomputable def padicCyclotomicUnramified_padicExponentialResidueFieldEquivZMod
    (p : ℕ) [Fact p.Prime] :
    padicCyclotomicUnramifiedResidueField
        (padicFieldExponentialValuation p) ≃+* ZMod p := by
  let v := padicFieldExponentialValuation p
  let C := (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation
  have hV : LubinTate.Valuations.exponentialValuationSubring v = C.valuationSubring.toSubring := by
    exact congrArg ValuationSubring.toSubring
      (padicFieldExponentialValuationSubring_eq_completeDVF p)
  let eVC : LubinTate.Valuations.exponentialValuationSubring v ≃+* C.valuationSubring :=
    { toFun := fun x => ⟨x, by
          change (x : ℚ_[p]) ∈ C.valuationSubring.toSubring
          rw [← hV]
          exact x.property⟩
      invFun := fun x => ⟨x, by
          rw [hV]
          exact x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  change IsLocalRing.ResidueField (LubinTate.Valuations.exponentialValuationSubring v) ≃+* ZMod p
  exact ((IsLocalRing.ResidueField.mapEquiv eVC).trans
    (IsLocalRing.ResidueField.mapEquiv
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p)).symm).trans
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntResidueFieldEquivZMod p)

/-- The residue field used by the unramified cyclotomic theorem has cardinality `p`. -/
theorem padicCyclotomicUnramified_padicExponentialResidueField_card
    (p : ℕ) [Fact p.Prime]
    [Fintype (padicCyclotomicUnramifiedResidueField
      (padicFieldExponentialValuation p))] :
    Fintype.card (padicCyclotomicUnramifiedResidueField
      (padicFieldExponentialValuation p)) = p := by
  calc
    Fintype.card (padicCyclotomicUnramifiedResidueField
        (padicFieldExponentialValuation p)) =
        Fintype.card (ZMod p) :=
      Fintype.card_congr
        (padicCyclotomicUnramified_padicExponentialResidueFieldEquivZMod p).toEquiv
    _ = p := ZMod.card p

/-- the unramified cyclotomic theorem on the canonical `ℚ_p` valuation, specialized to
the unramified cyclotomic level of order `p ^ f - 1`: a field generated by a
primitive root of that exact order has degree `f`. -/
theorem padicCyclotomic_finrank_prime_pow_sub_one
    (p f : ℕ) [hp : Fact p.Prime] (hf : 0 < f)
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ f - 1))
    (hζgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Module.finrank ℚ_[p] L = f := by
  let v := padicFieldExponentialValuation p
  let e := padicCyclotomicUnramified_padicExponentialResidueFieldEquivZMod p
  let : Finite (padicCyclotomicUnramifiedResidueField v) :=
    Finite.of_equiv (ZMod p) e.symm.toEquiv
  let : Fintype (padicCyclotomicUnramifiedResidueField v) := Fintype.ofFinite _
  have hk : Fintype.card (padicCyclotomicUnramifiedResidueField v) = p ^ 1 := by
    simpa [v] using padicCyclotomicUnramified_padicExponentialResidueField_card p
  let hcop : p.Coprime (p ^ f - 1) := prime_coprime_pow_sub_one p f hf
  calc
    Module.finrank ℚ_[p] L =
        padicCyclotomicUnramifiedResidueDegree (p ^ f - 1) (p ^ 1)
          (hcop.pow_left 1) :=
      padicCyclotomicUnramified_finrank_eq_residueDegree v
        (padicCyclotomicUnramified_padicExponentialValuation_henselian p)
        hk hcop hζ hζgen
    _ = f := by
      simpa using padicCyclotomicUnramifiedResidueDegree_prime_pow_sub_one p f hf

/-! ## The actual finite-extension valuation and unramified conclusion -/

/-- The unique nonarchimedean absolute value on a finite extension of `ℚ_p`,
constructed by the norm formula in the norm-formula theorem. -/
noncomputable def padicFiniteExtensionAbsoluteValue
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    AbsoluteValue L ℝ := by
  let a : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]
  let hn : LubinTate.Valuations.NonarchimedeanAbsoluteValue a :=
    padicFieldAbsoluteValue_nonarchimedean p
  let hh : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring a hn).valuation := by
    intro f gbar hbar hne hfac hcop
    exact henselianValuation_of_complete a
      (padicFieldAbsoluteValue_complete p) hn hne hfac hcop
  let hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring a hn) :=
    (henselianValuation_iff_henselFactorization a hn).1 hh
  exact normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
    (K := ℚ_[p]) (L := L) a hn hv

/-- The norm-formula absolute value is nonarchimedean. -/
theorem padicFiniteExtensionAbsoluteValue_nonarchimedean
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (padicFiniteExtensionAbsoluteValue p L) := by
  let a : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]
  let hn : LubinTate.Valuations.NonarchimedeanAbsoluteValue a :=
    padicFieldAbsoluteValue_nonarchimedean p
  let hh : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring a hn).valuation := by
    intro f gbar hbar hne hfac hcop
    exact henselianValuation_of_complete a
      (padicFieldAbsoluteValue_complete p) hn hne hfac hcop
  simpa [padicFiniteExtensionAbsoluteValue, a, hn, hh] using
    (normFormula_finite_extension_norm_formula
      (K := ℚ_[p]) (L := L) a hn hh).1

/-- The norm-formula absolute value extends the standard `ℚ_p` absolute
value exactly. -/
theorem padicFiniteExtensionAbsoluteValue_extends
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (x : ℚ_[p]) :
    padicFiniteExtensionAbsoluteValue p L
        (algebraMap ℚ_[p] L x) =
      NormedField.toAbsoluteValue ℚ_[p] x := by
  let a : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]
  let hn : LubinTate.Valuations.NonarchimedeanAbsoluteValue a :=
    padicFieldAbsoluteValue_nonarchimedean p
  let hh : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring a hn).valuation := by
    intro f gbar hbar hne hfac hcop
    exact henselianValuation_of_complete a
      (padicFieldAbsoluteValue_complete p) hn hne hfac hcop
  simpa [padicFiniteExtensionAbsoluteValue, a, hn, hh] using
    (normFormula_finite_extension_norm_formula
      (K := ℚ_[p]) (L := L) a hn hh).2.1 x

/-- The canonical norm-formula absolute value on every finite extension of
`ℚ_p` is complete. -/
theorem padicFiniteExtensionAbsoluteValue_complete
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    IsCompleteForAbsoluteValue
      (padicFiniteExtensionAbsoluteValue p L) := by
  let v : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]
  let R := finiteNormExtension_nonarchimedean_finite_extension
    (K := ℚ_[p]) (L := L) v
      (padicFieldAbsoluteValue_complete p)
      (padicFieldAbsoluteValue_nonarchimedean p)
      (padicFieldAbsoluteValue_isNontrivial p)
  have hEq :
      padicFiniteExtensionAbsoluteValue p L = R.extension :=
    R.unique _ (padicFiniteExtensionAbsoluteValue_extends p L)
  rw [hEq]
  exact R.complete_extension

/-- The canonical norm-formula absolute values on finite extensions of
`ℚ_p` are functorial for `ℚ_p`-algebra embeddings.  This is the valued-field
tower bridge used in the global Kronecker--Weber argument: no compatibility
hypothesis has to be carried by the embedding. -/
theorem padicCyclotomicUnramified_padicFiniteExtensionAbsoluteValue_comp_algHom
    (p : ℕ) [Fact p.Prime]
    {E D : Type*} [Field E] [Field D]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] D]
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] D]
    (i : E →ₐ[ℚ_[p]] D) :
    (padicFiniteExtensionAbsoluteValue p D).comp
        (f := i.toRingHom) i.injective =
      padicFiniteExtensionAbsoluteValue p E := by
  let v : AbsoluteValue ℚ_[p] ℝ := NormedField.toAbsoluteValue ℚ_[p]
  let w : AbsoluteValue E ℝ :=
    (padicFiniteExtensionAbsoluteValue p D).comp
      (f := i.toRingHom) i.injective
  let : Algebra.IsAlgebraic ℚ_[p] E :=
    Algebra.IsAlgebraic.of_finite ℚ_[p] E
  have hwExt : ∀ x : ℚ_[p], w (algebraMap ℚ_[p] E x) = v x := by
    intro x
    change padicFiniteExtensionAbsoluteValue p D
        (i (algebraMap ℚ_[p] E x)) =
      NormedField.toAbsoluteValue ℚ_[p] x
    rw [i.commutes]
    exact padicFiniteExtensionAbsoluteValue_extends p D x
  have hvComplete : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v
      (padicFieldAbsoluteValue_complete p)
  have hvNonarch : IsNonarchimedean (v : ℚ_[p] → ℝ) :=
    (LubinTate.Valuations.strong_triangle_iff_isNonarchimedean v).1
      (LubinTate.Valuations.strong_triangle_of_nonarchimedean v
        (padicFieldAbsoluteValue_nonarchimedean p))
  have hw := AbsoluteValue.eq_spectralExtension_of_extends
    v hvComplete hvNonarch
      (padicFieldAbsoluteValue_isNontrivial p) w hwExt
  have hE := AbsoluteValue.eq_spectralExtension_of_extends
    v hvComplete hvNonarch
      (padicFieldAbsoluteValue_isNontrivial p)
      (padicFiniteExtensionAbsoluteValue p E)
      (padicFiniteExtensionAbsoluteValue_extends p E)
  exact hw.trans hE.symm

/-- Pointwise form of
`padicCyclotomicUnramified_padicFiniteExtensionAbsoluteValue_comp_algHom`. -/
theorem padicFiniteExtensionAbsoluteValue_algHom
    (p : ℕ) [Fact p.Prime]
    {E D : Type*} [Field E] [Field D]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] D]
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] D]
    (i : E →ₐ[ℚ_[p]] D) (x : E) :
    padicFiniteExtensionAbsoluteValue p D (i x) =
      padicFiniteExtensionAbsoluteValue p E x := by
  exact congrArg (fun a : AbsoluteValue E ℝ => a x)
    (padicCyclotomicUnramified_padicFiniteExtensionAbsoluteValue_comp_algHom p i)

/-- Pulling the canonical valuation ring of a finite `ℚ_p`-extension back
along a `ℚ_p`-algebra embedding gives the canonical valuation ring of the
source.  This is the valuation-subring form of the preceding functoriality
theorem, suitable for inertia maps. -/
theorem padicCyclotomicUnramified_padicFiniteExtensionValuationSubring_comap_algHom
    (p : ℕ) [Fact p.Prime]
    {E D : Type*} [Field E] [Field D]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] D]
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] D]
    (i : E →ₐ[ℚ_[p]] D) :
    (absoluteValueUnitBallSubring
        (padicFiniteExtensionAbsoluteValue p D)
        (padicFiniteExtensionAbsoluteValue_nonarchimedean p D)).comap
          i.toRingHom =
      absoluteValueUnitBallSubring
        (padicFiniteExtensionAbsoluteValue p E)
        (padicFiniteExtensionAbsoluteValue_nonarchimedean p E) := by
  let iAlg : Algebra E D := i.toRingHom.toAlgebra
  let : Algebra E D := iAlg
  have hExt : ∀ x : E,
      padicFiniteExtensionAbsoluteValue p D
          (algebraMap E D x) =
        padicFiniteExtensionAbsoluteValue p E x := by
    intro x
    change padicFiniteExtensionAbsoluteValue p D (i x) =
      padicFiniteExtensionAbsoluteValue p E x
    exact padicFiniteExtensionAbsoluteValue_algHom p i x
  exact comap_absoluteValueUnitBallSubring_eq_of_extends
    (padicFiniteExtensionAbsoluteValue p E)
    (padicFiniteExtensionAbsoluteValue p D)
    (padicFiniteExtensionAbsoluteValue_nonarchimedean p E)
    (padicFiniteExtensionAbsoluteValue_nonarchimedean p D)
    hExt

/-- The preceding absolute value in the additive exponential presentation
used by the unramified cyclotomic theorem. -/
noncomputable def padicFiniteExtensionExponentialValuation
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    LubinTate.Valuations.ExponentialValuation L :=
  absoluteValueExponentialValuation
    (padicFiniteExtensionAbsoluteValue p L)
    (padicFiniteExtensionAbsoluteValue_nonarchimedean p L)

/-- The finite-extension exponential valuation restricts exactly to the canonical
exponential valuation of `ℚ_p`. -/
theorem padicFiniteExtensionExponentialValuation_extends
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (x : ℚ_[p]) :
    padicFiniteExtensionExponentialValuation p L
        (algebraMap ℚ_[p] L x) =
      padicFieldExponentialValuation p x := by
  exact absoluteValueExponentialValuation_extends
    (NormedField.toAbsoluteValue ℚ_[p])
    (padicFiniteExtensionAbsoluteValue p L)
    (padicFieldAbsoluteValue_nonarchimedean p)
    (padicFiniteExtensionAbsoluteValue_nonarchimedean p L)
    (padicFiniteExtensionAbsoluteValue_extends p L) x

/-- The canonical exponential valuations on finite extensions of `ℚ_p` are
functorial under `ℚ_p`-algebra embeddings. -/
theorem padicFiniteExtensionExponentialValuation_algHom
    (p : ℕ) [Fact p.Prime]
    {E D : Type} [Field E] [Field D]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] D]
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] D]
    (i : E →ₐ[ℚ_[p]] D) (x : E) :
    padicFiniteExtensionExponentialValuation p D (i x) =
      padicFiniteExtensionExponentialValuation p E x := by
  by_cases hx : x = 0
  · subst x
    simp [padicFiniteExtensionExponentialValuation,
      absoluteValueExponentialValuation]
  · have hix : i x ≠ 0 := by simpa using i.injective.ne hx
    simp [padicFiniteExtensionExponentialValuation,
      absoluteValueExponentialValuation, hx, hix,
      padicFiniteExtensionAbsoluteValue_algHom p i]

/-- Ramification index is monotone under an embedding of finite extensions
of `ℚ_p`.  The larger field's canonical valuation pulls back exactly to the
smaller field's canonical valuation, and multiplicativity in the resulting
valued-field tower gives the inequality. -/
theorem padicFiniteExtension_exponentialRamificationIndex_le_of_algHom
    (p : ℕ) [Fact p.Prime]
    {E D : Type} [Field E] [Field D]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] D]
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] D]
    (i : E →ₐ[ℚ_[p]] D) :
    exponentialRamificationIndex
        (padicFieldExponentialValuation p)
        (padicFiniteExtensionExponentialValuation p E) ≤
      exponentialRamificationIndex
        (padicFieldExponentialValuation p)
        (padicFiniteExtensionExponentialValuation p D) := by
  apply exponentialRamificationIndex_le_of_algHom i
  · exact padicFiniteExtensionExponentialValuation_extends p E
  · intro x
    exact padicFiniteExtensionExponentialValuation_algHom p i x

/-- The valuation ring selected by the norm-formula extension is the actual
integral closure of the standard complete-DVF valuation ring of `ℚ_p`.
This is the ring-level uniqueness bridge between the exponential valuation and the
canonical finite-extension construction. -/
theorem padicCyclotomicUnramified_padicFiniteExtensionValuationSubring_eq_integralClosure
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
        (padicFiniteExtensionExponentialValuation p L)).toSubring =
      (integralClosure
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring
        L).toSubring := by
  let : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  have hclosure :=
    exponentialValuationSubring_eq_integralClosure_of_henselian
      (padicFieldExponentialValuation p)
      (padicFiniteExtensionExponentialValuation p L)
      (padicFiniteExtensionExponentialValuation_extends p L)
      (padicCyclotomicUnramified_padicExponentialValuation_henselian p)
  rw [padicFieldExponentialValuationSubring_eq_completeDVF p] at hclosure
  exact hclosure

/-- An integral-closure valuation ring is equal, as a subring of the field,
to the usual `integralClosure` subring. -/
 theorem padicCyclotomicUnramified_valuationSubring_eq_integralClosure
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [IsIntegralClosure W V L] :
    W.toSubring = (integralClosure V L).toSubring := by
  ext x
  constructor
  · intro hx
    exact (IsIntegralClosure.isIntegral_iff (A := W)).2 ⟨⟨x, hx⟩, rfl⟩
  · intro hx
    obtain ⟨y, hy⟩ :=
      (IsIntegralClosure.isIntegral_iff (A := W)).1 hx
    rw [← hy]
    exact y.property

/-- Identity-on-elements equivalence between the exponential valuation ring of
`ℚ_p` and the standard complete-DVF valuation ring. -/
noncomputable def padicCyclotomicUnramified_padicExponentialValuationSubringEquivCompleteDVF
    (p : ℕ) [Fact p.Prime] :
    LubinTate.Valuations.exponentialValuationSubring
        (padicFieldExponentialValuation p) ≃+*
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring := by
  let V := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
    (padicFieldExponentialValuation p)
  let C : ValuationSubring ℚ_[p] :=
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.valuationSubring
  have hVC : V = C :=
    padicFieldExponentialValuationSubring_eq_completeDVF p
  exact
    { toFun := fun x => ⟨x, by
          change (x : ℚ_[p]) ∈ C
          rw [← hVC]
          exact x.property⟩
      invFun := fun x => ⟨x, by
          change (x : ℚ_[p]) ∈ V
          rw [hVC]
          exact x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }

/-- If a complete-DVF target is the actual integral closure, its valuation
ring is identity-equivalent to the norm-formula valuation ring. -/
noncomputable def padicCyclotomicUnramified_padicFiniteExtensionValuationSubringEquiv
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (target : ValuationTheory.DiscreteValuationField.CompleteDVF L)
    [IsIntegralClosure target.valuationSubring
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring L] :
    LubinTate.Valuations.exponentialValuationSubring
        (padicFiniteExtensionExponentialValuation p L) ≃+*
      target.valuationSubring := by
  let W := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
    (padicFiniteExtensionExponentialValuation p L)
  let T : ValuationSubring L := target.valuation.valuationSubring
  have hW : W.toSubring =
      (integralClosure
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring
        L).toSubring :=
    padicCyclotomicUnramified_padicFiniteExtensionValuationSubring_eq_integralClosure p L
  have hT : T.toSubring =
      (integralClosure
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring
        L).toSubring :=
    by
      let : IsIntegralClosure T
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.valuationSubring L := by
        change IsIntegralClosure target.valuationSubring
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring L
        infer_instance
      exact padicCyclotomicUnramified_valuationSubring_eq_integralClosure
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.valuationSubring T
  exact
    { toFun := fun x => ⟨x, by
          change (x : L) ∈ T.toSubring
          rw [hT, ← hW]
          exact x.property⟩
      invFun := fun x => ⟨x, by
          change (x : L) ∈ W.toSubring
          rw [hW, ← hT]
          exact x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }

/-- The norm-formula valuation ring on a finite extension of `ℚ_p` is the
valuation ring of any complete-DVF model given by the integral closure. -/
theorem padicFiniteExtensionExponentialValuationSubring_eq_completeDVF
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (target : ValuationTheory.DiscreteValuationField.CompleteDVF L)
    [IsIntegralClosure target.valuationSubring
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring L] :
    LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
        (padicFiniteExtensionExponentialValuation p L) =
      target.valuation.valuationSubring := by
  let e :=
    padicCyclotomicUnramified_padicFiniteExtensionValuationSubringEquiv p L target
  ext y
  constructor
  · intro hy
    exact (e ⟨y, hy⟩).property
  · intro hy
    exact (e.symm ⟨y, hy⟩).property

/-- the unramified cyclotomic theorem(i), specialized to the actual `ℚ_p` valuation:
adjoining roots of unity of any order prime to `p` is unramified in the
degree/residue-degree sense. -/
theorem padicCyclotomic_finiteUnramified_of_coprime
    (p r : ℕ) [hp : Fact p.Prime] (hpr : p.Coprime r)
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ r)
    (hζgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    FiniteUnramifiedExtension
      (padicFieldExponentialValuation p)
      (padicFiniteExtensionExponentialValuation p L)
      (padicFiniteExtensionExponentialValuation_extends p L) := by
  let v := padicFieldExponentialValuation p
  let e := padicCyclotomicUnramified_padicExponentialResidueFieldEquivZMod p
  let : Finite (padicCyclotomicUnramifiedResidueField v) :=
    Finite.of_equiv (ZMod p) e.symm.toEquiv
  let : Fintype (padicCyclotomicUnramifiedResidueField v) := Fintype.ofFinite _
  have hk : Fintype.card (padicCyclotomicUnramifiedResidueField v) = p ^ 1 := by
    simpa [v] using padicCyclotomicUnramified_padicExponentialResidueField_card p
  exact padicCyclotomicUnramified_finiteUnramifiedExtension
    v (padicFiniteExtensionExponentialValuation p L)
    (padicFiniteExtensionExponentialValuation_extends p L)
    (padicCyclotomicUnramified_padicExponentialValuation_henselian p)
    hk hpr hζ hζgen

/-- The `p ^ f - 1` form of
`padicCyclotomic_finiteUnramified_of_coprime`. -/
theorem padicCyclotomicUnramified_padic_finiteUnramified_prime_pow_sub_one
    (p f : ℕ) [hp : Fact p.Prime] (hf : 0 < f)
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ f - 1))
    (hζgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    FiniteUnramifiedExtension
      (padicFieldExponentialValuation p)
      (padicFiniteExtensionExponentialValuation p L)
      (padicFiniteExtensionExponentialValuation_extends p L) := by
  exact padicCyclotomic_finiteUnramified_of_coprime
    p (p ^ f - 1) (prime_coprime_pow_sub_one p f hf) hζ hζgen

/-- The canonical ramification index of the integral-closure
complete-DVF extension is one.  This is the valuation-ring form of the
unramified conclusion, independent of the chosen valuation presentation. -/
theorem padicCyclotomic_ramificationIndex_eq_one_prime_pow_sub_one
    (p f : ℕ) [hp : Fact p.Prime] (hf : 0 < f)
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ f - 1))
    (hζgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤)
    (target : ValuationTheory.DiscreteValuationField.CompleteDVF L)
    [hExt :
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.HasExtension
        target.valuation]
    [IsIntegralClosure target.valuationSubring
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).toDVF
      target.toDVF = 1 := by
  let base := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let v := padicFieldExponentialValuation p
  let w := padicFiniteExtensionExponentialValuation p L
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let iExponential := exponentialValuationRingMap v w
    (padicFiniteExtensionExponentialValuation_extends p L)
  let iCanonical : base.valuationSubring →+* target.valuationSubring :=
    algebraMap base.valuationSubring target.valuationSubring
  let eBase : V ≃+* base.valuationSubring :=
    padicCyclotomicUnramified_padicExponentialValuationSubringEquivCompleteDVF p
  let eTarget : W ≃+* target.valuationSubring :=
    padicCyclotomicUnramified_padicFiniteExtensionValuationSubringEquiv p L target
  let : IsDiscreteValuationRing base.valuationSubring :=
    base.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing target.valuationSubring :=
    target.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing V :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eBase.symm
  let : IsDiscreteValuationRing W :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eTarget.symm
  let : IsLocalHom iExponential :=
    exponentialValuationRingMap_isLocalHom v w
      (padicFiniteExtensionExponentialValuation_extends p L)
  let : Algebra V W := iExponential.toAlgebra
  have hvdisc : LubinTate.Valuations.DiscreteExponentialValuation v :=
    discreteExponentialValuation_of_isDiscreteValuationRing v
  have hUnramified : FiniteUnramifiedExtension v w
      (padicFiniteExtensionExponentialValuation_extends p L) := by
    simpa [v, w] using
      padicCyclotomicUnramified_padic_finiteUnramified_prime_pow_sub_one
        p f hf hζ hζgen
  have hRamification : exponentialRamificationIndex v w = 1 :=
    exponentialRamificationIndex_eq_one_of_finiteUnramifiedExtension
      v w (padicFiniteExtensionExponentialValuation_extends p L)
      hUnramified
  have hidealExponential :
      Ideal.ramificationIdx'
        (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W) = 1 := by
    have hcompare := exponentialRamificationIndex_eq_ideal_ramificationIdx
      v w (padicFiniteExtensionExponentialValuation_extends p L) hvdisc
    change exponentialRamificationIndex v w =
      Ideal.ramificationIdx'
        (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W) at hcompare
    rw [← hcompare]
    exact hRamification
  have hiExponential : Function.Injective iExponential := by
    intro x y hxy
    apply Subtype.ext
    exact (algebraMap ℚ_[p] L).injective (congrArg Subtype.val hxy)
  have hmapExponential :
      Ideal.map iExponential (IsLocalRing.maximalIdeal V) =
        IsLocalRing.maximalIdeal W := by
    have hmap :=
      ValuationTheory.map_maximalIdeal_eq_pow_ramificationIdx hiExponential
    rw [hidealExponential, pow_one] at hmap
    exact hmap
  have hmapBase :
      Ideal.map eBase (IsLocalRing.maximalIdeal V) =
        IsLocalRing.maximalIdeal base.valuationSubring :=
    ValuationTheory.ringEquiv_map_maximalIdeal eBase
  have hmapTarget :
      Ideal.map eTarget (IsLocalRing.maximalIdeal W) =
        IsLocalRing.maximalIdeal target.valuationSubring :=
    ValuationTheory.ringEquiv_map_maximalIdeal eTarget
  have hcommute :
      eTarget.toRingHom.comp iExponential = iCanonical.comp eBase.toRingHom := by
    ext x
    rfl
  have hmapCanonical :
      Ideal.map iCanonical (IsLocalRing.maximalIdeal base.valuationSubring) =
        IsLocalRing.maximalIdeal target.valuationSubring := by
    calc
      Ideal.map iCanonical (IsLocalRing.maximalIdeal base.valuationSubring) =
          Ideal.map iCanonical
            (Ideal.map eBase (IsLocalRing.maximalIdeal V)) := by rw [hmapBase]
      _ = Ideal.map (iCanonical.comp eBase.toRingHom)
          (IsLocalRing.maximalIdeal V) :=
        Ideal.map_map eBase.toRingHom iCanonical
      _ = Ideal.map (eTarget.toRingHom.comp iExponential)
          (IsLocalRing.maximalIdeal V) := by rw [hcommute]
      _ = Ideal.map eTarget
          (Ideal.map iExponential (IsLocalRing.maximalIdeal V)) :=
        (Ideal.map_map iExponential eTarget.toRingHom).symm
      _ = Ideal.map eTarget (IsLocalRing.maximalIdeal W) := by rw [hmapExponential]
      _ = IsLocalRing.maximalIdeal target.valuationSubring := hmapTarget
  have hmapCanonicalAlg :
      Ideal.map
          (algebraMap base.valuationSubring target.valuationSubring)
          (IsLocalRing.maximalIdeal base.valuationSubring) =
        IsLocalRing.maximalIdeal target.valuationSubring := by
    simpa only [iCanonical] using hmapCanonical
  change Ideal.ramificationIdx'
    (IsLocalRing.maximalIdeal base.valuationSubring)
    (IsLocalRing.maximalIdeal target.valuationSubring) = 1
  apply Ideal.ramificationIdx'_spec
  · rw [hmapCanonicalAlg, pow_one]
  · rw [hmapCanonicalAlg]
    simpa using not_le_of_gt (Ideal.pow_succ_lt_pow
      (IsDiscreteValuationRing.not_a_field target.valuationSubring) 1)

/-- Complete-DVF form of the unramified cyclotomic theorem(i): the canonical
integral-closure extension is finite unramified. -/
theorem padicCyclotomicUnramified_padic_isFiniteUnramified_prime_pow_sub_one
    (p f : ℕ) [hp : Fact p.Prime] (hf : 0 < f)
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ f - 1))
    (hζgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤)
    (target : ValuationTheory.DiscreteValuationField.CompleteDVF L)
    [hExt :
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.HasExtension
        target.valuation]
    [IsIntegralClosure target.valuationSubring
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.IsFiniteUnramified
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).toDVF
      target.toDVF := by
  let base := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let : Algebra.IsSeparable ℚ_[p] L := by infer_instance
  let : IsScalarTower base.valuationSubring target.valuationSubring L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      base target
  let : FiniteDimensional base.residueField target.residueField :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueField_finiteDimensional_of_moduleFinite
      base target
  let : Finite base.residueField := by
    simpa [base] using
      LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_finite p
  let : PerfectField base.residueField := by infer_instance
  have hresidueSeparable :
      Algebra.IsSeparable base.residueField target.residueField := by
    infer_instance
  refine ⟨hresidueSeparable, ?_⟩
  exact
    ((LocalFieldTheory.DiscreteValuationField.ValuedExtension.ramificationIndex_eq_one_iff_residueDegree_eq_degree_of_finite_separable
        base target).1
      (padicCyclotomic_ramificationIndex_eq_one_prime_pow_sub_one
        p f hf hζ hζgen target)).symm

/-- Canonical unramified cyclotomic endpoint over `ℚ_p`: the actual integral closure
supplies a complete-DVF extension which is finite unramified and has degree
exactly `f`. -/
theorem exists_padicCyclotomic_completeDVF_isFiniteUnramified_degree_eq
    (p f : ℕ) [hp : Fact p.Prime] (hf : 0 < f)
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ f - 1))
    (hζgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    ∃ target : ValuationTheory.DiscreteValuationField.CompleteDVF.{_, 0} L,
      ∃ hExt :
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.HasExtension
          target.valuation,
        letI :
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuation.HasExtension
            target.valuation := hExt
        IsIntegralClosure target.valuationSubring
            (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring L ∧
          ValuationTheory.DiscreteValuationField.ValuedExtension.IsFiniteUnramified
              (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).toDVF
              target.toDVF ∧
            ValuationTheory.DiscreteValuationField.ValuedExtension.degree
              (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).toDVF
              target.toDVF = f := by
  let : Algebra.IsSeparable ℚ_[p] L := by infer_instance
  let base := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  obtain ⟨target, hExt, hTarget, _hfundamental⟩ :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := ℚ_[p]) (L := L) base
  let : base.valuation.HasExtension target.valuation := hExt
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L := hTarget
  refine ⟨target, hExt, hTarget, ?_, ?_⟩
  · exact padicCyclotomicUnramified_padic_isFiniteUnramified_prime_pow_sub_one
      p f hf hζ hζgen target
  · exact
      (ValuationTheory.DiscreteValuationField.ValuedExtension.degree_eq_finrank
        base.toDVF target.toDVF).trans
        (padicCyclotomic_finrank_prime_pow_sub_one
          p f hf hζ hζgen)

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.PadicLocalizationCanonicalValuation
section



















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
















set_option autoImplicit false

/-!
# The valuation on the p-adic localization in the global cyclotomic inertia argument

The localization constructed in is transported from the absolute
value completion of `ℚ` to the concrete field `ℚ_p`.  Uniqueness of the
absolute-value extension identifies its valuation ring with the canonical
norm-formula valuation ring used in the unramified cyclotomic extension theorem.
-/

noncomputable section

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

variable (p : ℕ) [Fact p.Prime]
variable (L : Type) [Field L] [Algebra ℚ L]
  [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L]

/-- The absolute-value comparison statement for the raw algebraic localization,
with the transported `ℚ_p` structure kept internal. -/
noncomputable def globalPadicLocalizationCanonicalAbsoluteValueProperty
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) L) : Prop := by
  let vK := Rat.AbsoluteValue.padic p
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
  letI : SMul ℚ w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  letI hE : Field E := inferInstance
  letI hBaseE : Algebra vK.Completion E := inferInstance
  let e := padicAbsoluteValueCompletionRingEquiv p
  letI : Algebra ℚ_[p] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e
  letI : Module.Finite vK.Completion E :=
    globalPadicLocalizationModuleFinite p L w
  letI : Algebra ℚ_[p] vK.Completion := e.symm.toRingHom.toAlgebra
  letI : IsScalarTower ℚ_[p] vK.Completion E :=
    IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  letI : Module.Finite ℚ_[p] vK.Completion :=
    FiniteDimensional.of_surjective
      (Algebra.linearMap ℚ_[p] vK.Completion) e.symm.surjective
  letI : Module.Finite ℚ_[p] E := Module.Finite.trans vK.Completion E
  exact AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 =
    padicFiniteExtensionAbsoluteValue p E

/-- The algebraic-localization absolute value is exactly the canonical
norm-formula absolute value on its transported finite `ℚ_p`-extension. -/
theorem globalPadicLocalizationAbsoluteValue_eq_canonical
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) L) :
    globalPadicLocalizationCanonicalAbsoluteValueProperty p L w := by
  let vK := Rat.AbsoluteValue.padic p
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
  let : SMul ℚ w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let hE : Field E := inferInstance
  let hBaseE : Algebra vK.Completion E := inferInstance
  let e := padicAbsoluteValueCompletionRingEquiv p
  let hQpE : Algebra ℚ_[p] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e
  let : Module.Finite vK.Completion E :=
    globalPadicLocalizationModuleFinite p L w
  let : Algebra ℚ_[p] vK.Completion := e.symm.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] vK.Completion E :=
    IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  let : Module.Finite ℚ_[p] vK.Completion :=
    FiniteDimensional.of_surjective
      (Algebra.linearMap ℚ_[p] vK.Completion) e.symm.surjective
  let : Module.Finite ℚ_[p] E := Module.Finite.trans vK.Completion E
  change AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 =
    padicFiniteExtensionAbsoluteValue p E
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  have hQpExt : ∀ x : ℚ_[p],
      aE (algebraMap ℚ_[p] E x) =
        NormedField.toAbsoluteValue ℚ_[p] x := by
    intro x
    change aE (algebraMap vK.Completion E (e.symm x)) = ‖x‖
    rw [AbsoluteValue.algebraicLocalizationAbsoluteValue_extends]
    change ‖e.symm x‖ = ‖x‖
    have hnorm :=
      (padicAbsoluteValueCompletionRingHom_isometry p).norm_map_of_map_zero
        (map_zero (padicAbsoluteValueCompletionRingHom p)) (e.symm x)
    calc
      ‖e.symm x‖ =
          ‖padicAbsoluteValueCompletionRingHom p (e.symm x)‖ := hnorm.symm
      _ = ‖e (e.symm x)‖ := rfl
      _ = ‖x‖ := by rw [e.apply_symm_apply]
  have hLocalUnique :=
    AbsoluteValue.eq_spectralExtension_of_extends
      (NormedField.toAbsoluteValue ℚ_[p])
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue _
        (padicFieldAbsoluteValue_complete p))
      ((LubinTate.Valuations.strong_triangle_iff_isNonarchimedean _).1
        (LubinTate.Valuations.strong_triangle_of_nonarchimedean _
          (padicFieldAbsoluteValue_nonarchimedean p)))
      (padicFieldAbsoluteValue_isNontrivial p)
      aE hQpExt
  have hCanonicalUnique :=
    AbsoluteValue.eq_spectralExtension_of_extends
      (NormedField.toAbsoluteValue ℚ_[p])
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue _
        (padicFieldAbsoluteValue_complete p))
      ((LubinTate.Valuations.strong_triangle_iff_isNonarchimedean _).1
        (LubinTate.Valuations.strong_triangle_of_nonarchimedean _
          (padicFieldAbsoluteValue_nonarchimedean p)))
      (padicFieldAbsoluteValue_isNontrivial p)
      (padicFiniteExtensionAbsoluteValue p E)
      (padicFiniteExtensionAbsoluteValue_extends p E)
  exact hLocalUnique.trans hCanonicalUnique.symm

/-- The valuation-ring comparison statement for the raw algebraic localization,
with all transported local instances kept internal. -/
noncomputable def globalPadicLocalizationCanonicalValuationProperty
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) L) : Prop := by
  let vK := Rat.AbsoluteValue.padic p
  let hv := rationalPadicAbsoluteValue_nonarchimedean p
  let hw := HilbertRamification.absoluteValueExtension_nonarchimedean_of_base vK w hv
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
  letI : SMul ℚ w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  letI hE : Field E := inferInstance
  letI hBaseE : Algebra vK.Completion E := inferInstance
  let e := padicAbsoluteValueCompletionRingEquiv p
  letI hQpE : Algebra ℚ_[p] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e
  letI : Module.Finite vK.Completion E :=
    globalPadicLocalizationModuleFinite p L w
  letI : Algebra ℚ_[p] vK.Completion := e.symm.toRingHom.toAlgebra
  letI : IsScalarTower ℚ_[p] vK.Completion E :=
    IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  letI : Module.Finite ℚ_[p] vK.Completion :=
    FiniteDimensional.of_surjective
      (Algebra.linearMap ℚ_[p] vK.Completion) e.symm.surjective
  letI : Module.Finite ℚ_[p] E := Module.Finite.trans vK.Completion E
  exact
    HilbertRamification.algebraicLocalizationValuationSubring vK w hw =
      absoluteValueValuationSubring
        (padicFiniteExtensionAbsoluteValue p E)
        (padicFiniteExtensionAbsoluteValue_nonarchimedean p E)

/-- The algebraic-localization valuation ring is the canonical valuation
ring on the transported finite extension of `ℚ_p`. -/
theorem globalPadicLocalizationValuationSubring_eq_canonical
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) L) :
    globalPadicLocalizationCanonicalValuationProperty p L w := by
  let vK := Rat.AbsoluteValue.padic p
  let hv := rationalPadicAbsoluteValue_nonarchimedean p
  let hw := HilbertRamification.absoluteValueExtension_nonarchimedean_of_base vK w hv
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
  let : SMul ℚ w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let hE : Field E := inferInstance
  let hBaseE : Algebra vK.Completion E := inferInstance
  let e := padicAbsoluteValueCompletionRingEquiv p
  let hQpE : Algebra ℚ_[p] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e
  let : Module.Finite vK.Completion E :=
    globalPadicLocalizationModuleFinite p L w
  let : Algebra ℚ_[p] vK.Completion := e.symm.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] vK.Completion E :=
    IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  let : Module.Finite ℚ_[p] vK.Completion :=
    FiniteDimensional.of_surjective
      (Algebra.linearMap ℚ_[p] vK.Completion) e.symm.surjective
  let : Module.Finite ℚ_[p] E := Module.Finite.trans vK.Completion E
  change
    HilbertRamification.algebraicLocalizationValuationSubring vK w hw =
      absoluteValueValuationSubring
        (padicFiniteExtensionAbsoluteValue p E)
        (padicFiniteExtensionAbsoluteValue_nonarchimedean p E)
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  have hQpExt : ∀ x : ℚ_[p],
      aE (algebraMap ℚ_[p] E x) =
        NormedField.toAbsoluteValue ℚ_[p] x := by
    intro x
    change aE (algebraMap vK.Completion E (e.symm x)) = ‖x‖
    rw [AbsoluteValue.algebraicLocalizationAbsoluteValue_extends]
    change ‖e.symm x‖ = ‖x‖
    have hnorm :=
      (padicAbsoluteValueCompletionRingHom_isometry p).norm_map_of_map_zero
        (map_zero (padicAbsoluteValueCompletionRingHom p)) (e.symm x)
    calc
      ‖e.symm x‖ =
          ‖padicAbsoluteValueCompletionRingHom p (e.symm x)‖ := hnorm.symm
      _ = ‖e (e.symm x)‖ := rfl
      _ = ‖x‖ := by rw [e.apply_symm_apply]
  have hLocalUnique :=
    AbsoluteValue.eq_spectralExtension_of_extends
      (NormedField.toAbsoluteValue ℚ_[p])
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue _
        (padicFieldAbsoluteValue_complete p))
      ((LubinTate.Valuations.strong_triangle_iff_isNonarchimedean _).1
        (LubinTate.Valuations.strong_triangle_of_nonarchimedean _
          (padicFieldAbsoluteValue_nonarchimedean p)))
      (padicFieldAbsoluteValue_isNontrivial p)
      aE hQpExt
  have hCanonicalUnique :=
    AbsoluteValue.eq_spectralExtension_of_extends
      (NormedField.toAbsoluteValue ℚ_[p])
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue _
        (padicFieldAbsoluteValue_complete p))
      ((LubinTate.Valuations.strong_triangle_iff_isNonarchimedean _).1
        (LubinTate.Valuations.strong_triangle_of_nonarchimedean _
          (padicFieldAbsoluteValue_nonarchimedean p)))
      (padicFieldAbsoluteValue_isNontrivial p)
      (padicFiniteExtensionAbsoluteValue p E)
      (padicFiniteExtensionAbsoluteValue_extends p E)
  have hAbsolute :
      aE = padicFiniteExtensionAbsoluteValue p E :=
    hLocalUnique.trans hCanonicalUnique.symm
  change absoluteValueValuationSubring aE _ = _
  ext x
  simp only [mem_absoluteValueValuationSubring_iff,
    hAbsolute]

end HilbertRamification

end

end

-- Begin source: ClassFieldTheory.LocalFieldTheory.Padic.Cyclotomic.Unramified.All
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Unramified p-adic cyclotomic extensions

The prime-to-`p` cyclotomic construction and its arithmetic Frobenius.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.CyclotomicNorm.Unramified
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# The unramified cyclotomic norm subgroup over `ℚ_p`

This file joins the canonical-valuation form of the unramified cyclotomic theorem to the
unramified norm computation. For a field generated by a
primitive root of order `p ^ f - 1`, that theorem supplies the
unramified extension of degree `f`; the result below expresses its norm
subgroup in the spectral-norm presentation used by local class field theory.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory.Padic
open ValuationTheory

open scoped NNReal ValuativeRel

/-- Let `L/ℚ_p` be generated by a primitive root of order `p ^ f - 1`.
The unramified cyclotomic theorem identifies `L` with the unramified extension of degree
`f`; consequently its norm subgroup is `⟨p ^ f⟩ × U¹`.

The proof compares the complete-DVF valuation with the spectral valuation
used by the unramified norm theorem.  Uniqueness of the
extended valuation on the finite separable extension transports
ramification index one between the two presentations. -/
theorem normSubgroup_eq_unramifiedNormSubgroup_padic_prime_pow_sub_one
    (p f : ℕ) [Fact p.Prime] (hf : 0 < f)
    (L : Type) [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] [IsGalois ℚ_[p] L]
    [IsNonarchimedeanLocalField ℚ_[p]]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ f - 1))
    (hζgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    LocalFieldTheory.localNormSubgroup ℚ_[p] L = unramifiedNormSubgroup ℚ_[p] f := by
  let : NontriviallyNormedField L :=
    spectralNorm.nontriviallyNormedField ℚ_[p] L
  let : NormedSpace ℚ_[p] L := spectralNorm.normedSpace ℚ_[p] L
  let : CompleteSpace L := spectralNorm.completeSpace ℚ_[p] L
  let : LocallyCompactSpace L :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℚ_[p] L
  let : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := ℚ_[p]) (L := L) (x - y) (y - z)⟩
  let : Valued L ℝ≥0 := NormedField.toValued
  let vL : Valuation L ℝ≥0 := Valued.v
  let : vL.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := L)).IsNontrivial)
  let : ValuativeRel L := ValuativeRel.ofValuation vL
  let : vL.Compatible := Valuation.Compatible.ofValuation vL
  let : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
  let : IsValuativeTopology L :=
    LocalFieldTheory.isValuativeTopology_of_valued_ofValuation L ℝ≥0
  let : IsNonarchimedeanLocalField L :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

  let : (ValuativeRel.valuation ℚ_[p]).HasExtension
      (ValuativeRel.valuation L) := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change ValuativeRel.valuation L (algebraMap ℚ_[p] L x) ≤ 1 ↔
      ValuativeRel.valuation ℚ_[p] x ≤ 1
    rw [← (ValuativeRel.valuation L).vle_one_iff, vL.vle_one_iff]
    change spectralNorm ℚ_[p] L (algebraMap ℚ_[p] L x) ≤ 1 ↔
      ValuativeRel.valuation ℚ_[p] x ≤ 1
    rw [spectralNorm_extends]
    rw [← integer_mem_iff_norm_le_one p x,
      Valuation.mem_integer_iff]

  let base := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let : base.valuation.HasExtension vL := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change vL (algebraMap ℚ_[p] L x) ≤ 1 ↔ base.valuation x ≤ 1
    change spectralNorm ℚ_[p] L (algebraMap ℚ_[p] L x) ≤ 1 ↔
      x ∈ base.valuation.valuationSubring
    rw [spectralNorm_extends]
    constructor
    · intro hx
      let u : 𝒪[ℚ_[p]] :=
        ⟨x, (integer_mem_iff_norm_le_one p x).2 hx⟩
      exact (integerRingEquivPadicDVRValuationSubring p u).property
    · intro hx
      let y : base.valuationSubring := ⟨x, hx⟩
      let u : 𝒪[ℚ_[p]] :=
        (integerRingEquivPadicDVRValuationSubring p).symm y
      have hu : (u : ℚ_[p]) = x := by
        calc
          (u : ℚ_[p]) =
              ((integerRingEquivPadicDVRValuationSubring p u :
                base.valuationSubring) : ℚ_[p]) := by rfl
          _ = (y : ℚ_[p]) := congrArg Subtype.val
            ((integerRingEquivPadicDVRValuationSubring p).apply_symm_apply y)
          _ = x := rfl
      have humem :
          (u : ℚ_[p]) ∈ (ValuativeRel.valuation ℚ_[p]).integer := u.property
      have hunorm :=
        (integer_mem_iff_norm_le_one p (u : ℚ_[p])).1 humem
      simpa [hu] using hunorm

  let : Algebra.IsIntegral 𝒪[ℚ_[p]] 𝒪[L] := ⟨by
    intro y
    apply IsIntegral.tower_bot
      (R := 𝒪[ℚ_[p]]) (A := 𝒪[L]) (B := L)
      (Subring.subtype_injective (ValuativeRel.valuation L).integer)
    have hyv : vL (y : L) ≤ 1 := by
      apply (vL.vle_one_iff).1
      apply ((ValuativeRel.valuation L).vle_one_iff).2
      exact y.property
    have hynorm : ‖(y : L)‖ ≤ 1 := by
      have hynormNN : ‖(y : L)‖₊ ≤ 1 := by
        simpa [vL, NormedField.valuation_apply] using hyv
      exact_mod_cast hynormNN
    change spectralNorm ℚ_[p] L (y : L) ≤ 1 at hynorm
    have hcoeffNorm :
        ∀ n : ℕ, ‖(minpoly ℚ_[p] (y : L)).coeff n‖ ≤ 1 :=
      (spectralValue_le_one_iff
        (minpoly.monic (Algebra.IsIntegral.isIntegral (y : L)))).1
        (by simpa [spectralNorm] using hynorm)
    have hcoeff :
        (↑(minpoly ℚ_[p] (y : L)).coeffs : Set ℚ_[p]) ⊆
          (ValuativeRel.valuation ℚ_[p]).integer := by
      intro c hc
      obtain ⟨n, _hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact (integer_mem_iff_norm_le_one p _).2 (hcoeffNorm n)
    let q : Polynomial 𝒪[ℚ_[p]] :=
      (minpoly ℚ_[p] (y : L)).toSubring
        (ValuativeRel.valuation ℚ_[p]).integer hcoeff
    refine ⟨q, ?_, ?_⟩
    · exact (Polynomial.monic_toSubring
        (minpoly ℚ_[p] (y : L))
        (ValuativeRel.valuation ℚ_[p]).integer hcoeff).2
          (minpoly.monic (Algebra.IsIntegral.isIntegral (y : L)))
    · have hmaproot :
          Polynomial.aeval (y : L)
            (q.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])) = 0 := by
        dsimp only [q]
        rw [show algebraMap 𝒪[ℚ_[p]] ℚ_[p] =
          (ValuativeRel.valuation ℚ_[p]).integer.subtype from rfl,
          Polynomial.map_toSubring]
        exact minpoly.aeval ℚ_[p] (y : L)
      rwa [Polynomial.aeval_map_algebraMap ℚ_[p] (y : L) q] at hmaproot⟩

  let : Algebra.IsIntegral
      (ValuativeRel.valuation ℚ_[p]).valuationSubring
      (ValuativeRel.valuation L).valuationSubring := by
    change Algebra.IsIntegral 𝒪[ℚ_[p]] 𝒪[L]
    infer_instance
  let hIntegralClosure : IsIntegralClosure 𝒪[L] 𝒪[ℚ_[p]] L :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isIntegralClosure_of_isIntegral
      (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation L)
  let : IsIntegralClosure 𝒪[L] 𝒪[ℚ_[p]] L := hIntegralClosure
  let : Module.Finite 𝒪[ℚ_[p]] 𝒪[L] :=
    LocalFieldTheory.integerRing_moduleFinite_of_isIntegralClosure ℚ_[p] L

  obtain ⟨target, hExt, hTarget, _hUnram, _hdegree⟩ :=
    AlgebraicNumberTheory.Valuations.exists_padicCyclotomic_completeDVF_isFiniteUnramified_degree_eq
      p f hf hζ hζgen
  let : base.valuation.HasExtension target.valuation := hExt
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L := hTarget
  let : base.valuation.HasExtension vL.valuationSubring.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change vL (algebraMap ℚ_[p] L x) ≤ 1 ↔ base.valuation x ≤ 1
    exact _root_.Valuation.HasExtension.val_map_le_one_iff base.valuation vL x
  have hTargetEq : target.valuation.valuationSubring = vL.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
        (base := base) (target := target) vL.valuationSubring
  let eBase : 𝒪[ℚ_[p]] ≃+* base.valuationSubring :=
    integerRingEquivPadicDVRValuationSubring p
  let eTarget : target.valuationSubring ≃+* 𝒪[L] :=
    { toFun := fun x => ⟨x, by
          change ValuativeRel.valuation L (x : L) ≤ 1
          apply ((ValuativeRel.valuation L).vle_one_iff).1
          apply (vL.vle_one_iff).2
          change (x : L) ∈ vL.valuationSubring
          rw [← hTargetEq]
          exact x.property⟩
      invFun := fun x => ⟨x, by
          change target.valuation (x : L) ≤ 1
          change (x : L) ∈ target.valuation.valuationSubring
          rw [hTargetEq]
          apply (vL.vle_one_iff).1
          apply ((ValuativeRel.valuation L).vle_one_iff).2
          exact x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let iCanonical : base.valuationSubring →+* target.valuationSubring :=
    algebraMap base.valuationSubring target.valuationSubring
  let iLocal : 𝒪[ℚ_[p]] →+* 𝒪[L] := algebraMap 𝒪[ℚ_[p]] 𝒪[L]
  let : IsDiscreteValuationRing base.valuationSubring :=
    base.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing target.valuationSubring :=
    target.valuationSubring_isDiscreteValuationRing
  have hramCanonical :
      Ideal.ramificationIdx'
        (IsLocalRing.maximalIdeal base.valuationSubring)
        (IsLocalRing.maximalIdeal target.valuationSubring) = 1 := by
    have h :=
      AlgebraicNumberTheory.Valuations.padicCyclotomic_ramificationIndex_eq_one_prime_pow_sub_one
        p f hf hζ hζgen target
    change Ideal.ramificationIdx'
      (IsLocalRing.maximalIdeal base.valuationSubring)
      (IsLocalRing.maximalIdeal target.valuationSubring) = 1 at h
    exact h
  have hiCanonical : Function.Injective iCanonical := by
    intro x y hxy
    apply Subtype.ext
    exact (algebraMap ℚ_[p] L).injective (congrArg Subtype.val hxy)
  have hiCanonicalAlg :
      Function.Injective
        (algebraMap base.valuationSubring target.valuationSubring) := by
    simpa only [iCanonical] using hiCanonical
  have hmapCanonical :
      Ideal.map iCanonical (IsLocalRing.maximalIdeal base.valuationSubring) =
        IsLocalRing.maximalIdeal target.valuationSubring := by
    have hmap :
        Ideal.map (algebraMap base.valuationSubring target.valuationSubring)
            (IsLocalRing.maximalIdeal base.valuationSubring) =
          IsLocalRing.maximalIdeal target.valuationSubring ^
            Ideal.ramificationIdx'
              (IsLocalRing.maximalIdeal base.valuationSubring)
              (IsLocalRing.maximalIdeal target.valuationSubring) := by
      exact map_maximalIdeal_eq_pow_ramificationIdx hiCanonicalAlg
    rw [hramCanonical, pow_one] at hmap
    simpa only [iCanonical] using hmap
  have hmapBase :
      Ideal.map eBase (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) =
        IsLocalRing.maximalIdeal base.valuationSubring :=
    ringEquiv_map_maximalIdeal eBase
  have hmapTarget :
      Ideal.map eTarget (IsLocalRing.maximalIdeal target.valuationSubring) =
        IsLocalRing.maximalIdeal 𝒪[L] :=
    ringEquiv_map_maximalIdeal eTarget
  have hcommute :
      eTarget.toRingHom.comp (iCanonical.comp eBase.toRingHom) = iLocal := by
    ext x
    rfl
  have hmapLocal :
      Ideal.map iLocal (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) =
        IsLocalRing.maximalIdeal 𝒪[L] := by
    calc
      Ideal.map iLocal (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) =
          Ideal.map (eTarget.toRingHom.comp (iCanonical.comp eBase.toRingHom))
            (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) := by rw [hcommute]
      _ = Ideal.map eTarget
          (Ideal.map (iCanonical.comp eBase.toRingHom)
            (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])) :=
        (Ideal.map_map (iCanonical.comp eBase.toRingHom) eTarget.toRingHom).symm
      _ = Ideal.map eTarget
          (Ideal.map iCanonical
            (Ideal.map eBase (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]))) := by
        congr 1
        exact (Ideal.map_map eBase.toRingHom iCanonical).symm
      _ = IsLocalRing.maximalIdeal 𝒪[L] := by
        rw [hmapBase, hmapCanonical, hmapTarget]
  have hmapLocalAlg :
      Ideal.map (algebraMap 𝒪[ℚ_[p]] 𝒪[L])
          (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) =
        IsLocalRing.maximalIdeal 𝒪[L] := by
    simpa only [iLocal] using hmapLocal
  let : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      ℚ_[p] L := ⟨by
    have hp : (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) ≠ ⊥ :=
      IsDiscreteValuationRing.not_a_field 𝒪[ℚ_[p]]
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx
      (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])
      (IsLocalRing.maximalIdeal 𝒪[L]) hp]
    apply Ideal.ramificationIdx'_spec
    · rw [hmapLocalAlg, pow_one]
    · rw [hmapLocalAlg]
      simpa using not_le_of_gt (Ideal.pow_succ_lt_pow
        (IsDiscreteValuationRing.not_a_field 𝒪[L]) 1)⟩
  calc
    LocalFieldTheory.localNormSubgroup ℚ_[p] L =
        unramifiedNormSubgroup ℚ_[p] (Module.finrank ℚ_[p] L) :=
      normSubgroup_eq_unramifiedNormSubgroup_of_isIntegralClosure ℚ_[p] L
    _ = unramifiedNormSubgroup ℚ_[p] f := by
      rw [AlgebraicNumberTheory.Valuations.padicCyclotomic_finrank_prime_pow_sub_one
        p f hf hζ hζgen]

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.PadicCyclotomicRamificationIndexBound
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# A p-primary ramification bound for p-adic cyclotomic fields

A cyclotomic field of order `r * p ^ n`, with `r` prime to `p`, splits into
an unramified prime-to-`p` branch and a `p`-power branch. This file records
that only the latter contributes to the local ramification index.
-/

noncomputable section

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open Polynomial

/-- If `r` is prime to `p`, the local ramification index of the cyclotomic
field of order `r * p ^ n` is controlled only by its `p`-power factor. -/
theorem coprimeLocalCyclotomic_exponentialRamificationIndex_le_totient_primePow
    (p r n : ℕ) [Fact p.Prime] (hpr : p.Coprime r) :
    let a := r
    let b := p ^ n
    let m := a * b
    letI : NeZero m := ⟨(mul_pos
      (Nat.pos_of_ne_zero (fun hr =>
        (Fact.out : Nat.Prime p).ne_one
          ((Nat.coprime_zero_right p).mp (hr ▸ hpr))))
      (pow_pos (Fact.out : Nat.Prime p).pos n)).ne'⟩
    let D := CyclotomicField m ℚ_[p]
    letI : IsCyclotomicExtension {m} ℚ_[p] D :=
      CyclotomicField.isCyclotomicExtension m ℚ_[p]
    letI : FiniteDimensional ℚ_[p] D :=
      IsCyclotomicExtension.finiteDimensional {m} ℚ_[p] D
    exponentialRamificationIndex
        (padicFieldExponentialValuation p)
      (padicFiniteExtensionExponentialValuation p D) ≤
      Nat.totient (p ^ n) := by
  dsimp only
  let a := r
  let b := p ^ n
  let m := a * b
  have ha : 0 < a := by
    exact Nat.pos_of_ne_zero (fun hr =>
      (Fact.out : Nat.Prime p).ne_one
        ((Nat.coprime_zero_right p).mp (hr ▸ hpr)))
  have hb : 0 < b := by
    exact pow_pos (Fact.out : Nat.Prime p).pos n
  have hm : 0 < m := mul_pos ha hb
  have hab : a.Coprime b := by
    dsimp [a, b]
    exact (hpr.pow_left n).symm
  let : NeZero a := ⟨ha.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  let D := CyclotomicField m ℚ_[p]
  let hDcyclo : IsCyclotomicExtension {m} ℚ_[p] D :=
    CyclotomicField.isCyclotomicExtension m ℚ_[p]
  let : FiniteDimensional ℚ_[p] D :=
    IsCyclotomicExtension.finiteDimensional {m} ℚ_[p] D
  obtain ⟨ζ, hζ⟩ := hDcyclo.exists_isPrimitiveRoot (Set.mem_singleton m) hm.ne'
  have hζa : IsPrimitiveRoot (ζ ^ b) a :=
    hζ.pow (NeZero.pos _) (a := b) (b := a) (by simp [m, mul_comm])
  have hζb : IsPrimitiveRoot (ζ ^ a) b :=
    hζ.pow (NeZero.pos _) (a := a) (b := b) (by simp [m])
  let U : IntermediateField ℚ_[p] D :=
    IntermediateField.adjoin ℚ_[p] {ζ ^ b}
  let C : IntermediateField ℚ_[p] D :=
    IntermediateField.adjoin ℚ_[p] {ζ ^ a}
  let hUcyclo : IsCyclotomicExtension {a} ℚ_[p] U := by
    simpa [U] using hζa.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  let hCcyclo : IsCyclotomicExtension {b} ℚ_[p] C := by
    simpa [C] using hζb.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
  let : FiniteDimensional ℚ_[p] U :=
    IsCyclotomicExtension.finiteDimensional {a} ℚ_[p] U
  let : FiniteDimensional ℚ_[p] C :=
    IsCyclotomicExtension.finiteDimensional {b} ℚ_[p] C
  let algUD : Algebra U D := U.val.toRingHom.toAlgebra
  let : Algebra U D := algUD
  let : SMul U D := algUD.toSMul
  let : Module U D := algUD.toModule
  let : IsScalarTower ℚ_[p] U D := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional U D := FiniteDimensional.right ℚ_[p] U D
  let hTopCyclo : IsCyclotomicExtension {m} ℚ_[p]
      (⊤ : IntermediateField ℚ_[p] D) :=
    IsCyclotomicExtension.equiv {m} ℚ_[p] D IntermediateField.topEquiv.symm
  let hSupCyclo : IsCyclotomicExtension {m} ℚ_[p]
      (U ⊔ C : IntermediateField ℚ_[p] D) := by
    have h := IntermediateField.isCyclotomicExtension_lcm_sup
      ℚ_[p] D a b U C
    simpa [m, hab.lcm_eq_mul] using h
  have hTop : U ⊔ C = (⊤ : IntermediateField ℚ_[p] D) :=
    IntermediateField.isCyclotomicExtension_eq {m} ℚ_[p] D _ _
  let algUSup : Algebra U (U ⊔ C : IntermediateField ℚ_[p] D) :=
    (IntermediateField.inclusion (show U ≤ U ⊔ C from le_sup_left)).toRingHom.toAlgebra
  let : Algebra U (U ⊔ C : IntermediateField ℚ_[p] D) := algUSup
  let : SMul U (U ⊔ C : IntermediateField ℚ_[p] D) := algUSup.toSMul
  let : Module U (U ⊔ C : IntermediateField ℚ_[p] D) := algUSup.toModule
  let : IsScalarTower ℚ_[p] U
      (U ⊔ C : IntermediateField ℚ_[p] D) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ_[p]
      (U ⊔ C : IntermediateField ℚ_[p] D) :=
    IntermediateField.finiteDimensional_sup U C
  let : FiniteDimensional U
      (U ⊔ C : IntermediateField ℚ_[p] D) :=
    FiniteDimensional.right ℚ_[p] U (U ⊔ C : IntermediateField ℚ_[p] D)
  have hDegreeUD : Module.finrank U D ≤ Module.finrank ℚ_[p] C := by
    let eTop : (U ⊔ C : IntermediateField ℚ_[p] D) ≃+* D :=
      ((IntermediateField.equivOfEq hTop).trans
        IntermediateField.topEquiv).toRingEquiv
    have htransport :
        Module.finrank U (U ⊔ C : IntermediateField ℚ_[p] D) =
          Module.finrank U D := by
      apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl U) eTop
      ext x
      rfl
    calc
      Module.finrank U D =
          Module.finrank U (U ⊔ C : IntermediateField ℚ_[p] D) :=
        htransport.symm
      _ ≤ Module.finrank ℚ_[p] C :=
        DiscreteValuationField.FieldCompositum.sup_finrank_over_left_le_right U C
  let eC : C ≃ₐ[ℚ_[p]] CyclotomicField b ℚ_[p] :=
    IsCyclotomicExtension.algEquiv {b} ℚ_[p] C (CyclotomicField b ℚ_[p])
  have hDegreeC : Module.finrank ℚ_[p] C ≤ Nat.totient b := by
    calc
      Module.finrank ℚ_[p] C =
          Module.finrank ℚ_[p] (CyclotomicField b ℚ_[p]) :=
        eC.toLinearEquiv.finrank_eq
      _ ≤ Nat.totient b := cyclotomicField_finrank_le_totient ℚ_[p] b hb
  let v := padicFieldExponentialValuation p
  let u := padicFiniteExtensionExponentialValuation p U
  let w := padicFiniteExtensionExponentialValuation p D
  have hQU : ∀ x : ℚ_[p], u (algebraMap ℚ_[p] U x) = v x :=
    padicFiniteExtensionExponentialValuation_extends p U
  have hUD : ∀ x : U, w (algebraMap U D x) = u x := by
    intro x
    exact padicFiniteExtensionExponentialValuation_algHom p U.val x
  let ζU : U :=
    ⟨ζ ^ b, IntermediateField.subset_adjoin
      (F := ℚ_[p]) (S := {ζ ^ b}) (Set.mem_singleton (ζ ^ b))⟩
  have hζU : IsPrimitiveRoot ζU a :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζa
  have hUgen : Algebra.adjoin ℚ_[p] ({ζU} : Set U) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζU
  have hUunramified : FiniteUnramifiedExtension v u hQU := by
    exact padicCyclotomic_finiteUnramified_of_coprime
      p r hpr hζU hUgen
  have hUram : exponentialRamificationIndex v u = 1 :=
    exponentialRamificationIndex_eq_one_of_finiteUnramifiedExtension
      v u hQU hUunramified
  have hTower := exponentialRamificationIndex_mul_in_tower v u w hQU hUD
  have hRamEq : exponentialRamificationIndex v w = exponentialRamificationIndex u w := by
    calc
      exponentialRamificationIndex v w =
          exponentialRamificationIndex v u * exponentialRamificationIndex u w := hTower.symm
      _ = exponentialRamificationIndex u w := by rw [hUram, one_mul]
  have hRamDegree : exponentialRamificationIndex v w ≤ Module.finrank U D := by
    rw [hRamEq]
    exact exponentialRamificationIndex_le_finrank u w hUD
  simpa [a, b, m, D, v, w] using
    hRamDegree.trans (hDegreeUD.trans hDegreeC)

end HilbertRamification

end

end

-- Begin source: ClassFieldTheory.LocalFieldTheory.Padic.Cyclotomic.All
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Cyclotomic extensions of p-adic fields

Aggregate for the totally ramified and unramified cyclotomic constructions.
-/

end

-- Begin source: ClassFieldTheory.LocalFieldTheory.Padic.All
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# P-adic local field theory

Aggregate for p-adic additive subgroups, units, local-field instances, and
cyclotomic extensions.
-/

end

-- Begin source: ClassFieldTheory.LocalFieldTheory.All
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Local field theory

Public root for reusable local-field infrastructure. This layer may depend on `ValuationTheory`,
but not on `RamificationTheory`, `ClassFormation`, or `LocalClassFieldTheory`.
-/

end
