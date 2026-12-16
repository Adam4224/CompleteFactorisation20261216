-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0228
public import DZ436.P0239
public import DZ436.P0238
public import DZ436.P0208
public import DZ436.P0201
public import DZ436.P0231
public import Mathlib

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.RootsOfUnityAndPowerClasses
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F]

def IsLocalRootOrder (n : ℕ) : Prop := n = 2 ∨ n = 3 ∨ n = 6

theorem primitive_root (A : SArithmeticData F) (n : ℕ) (hn : IsLocalRootOrder n) :
    IsPrimitiveRoot (A.zeta12 ^ (12 / n)) n := by
  rcases hn with rfl | rfl | rfl
  · exact A.primitive_zeta12.pow (by decide) (by decide : 12 = 12 / 2 * 2)
  · exact A.primitive_zeta12.pow (by decide) (by decide : 12 = 12 / 3 * 3)
  · exact A.primitive_zeta12.pow (by decide) (by decide : 12 = 12 / 6 * 6)

theorem finite_primitive_root (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (hn : IsLocalRootOrder n) :
    IsPrimitiveRoot ((algebraMap F (v.adicCompletion F)) (A.zeta12 ^ (12 / n))) n :=
  (A.primitive_root n hn).map_of_injective (RingHom.injective (algebraMap F (v.adicCompletion F)))

def finiteRootsEquiv (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (hn : IsLocalRootOrder n) :
    rootsOfUnity n F ≃* rootsOfUnity n (v.adicCompletion F) := by
  haveI : NeZero n := ⟨by rcases hn with rfl | rfl | rfl <;> decide⟩
  exact rootsOfUnityEquivOfPrimitiveRoots
    (RingHom.injective (algebraMap F (v.adicCompletion F)))
    ⟨_, (mem_primitiveRoots (NeZero.pos n)).2 (A.primitive_root n hn)⟩

theorem finiteRootsEquiv_apply (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (hn : IsLocalRootOrder n) (η : rootsOfUnity n F) :
    ((A.finiteRootsEquiv v n hn η : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (algebraMap F (v.adicCompletion F)) ((η : Fˣ) : F) := by
  haveI : NeZero n := ⟨by rcases hn with rfl | rfl | rfl <;> decide⟩
  exact val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe
    (RingHom.injective (algebraMap F (v.adicCompletion F)))
    ⟨_, (mem_primitiveRoots (NeZero.pos n)).2 (A.primitive_root n hn)⟩ η

theorem neg_one_isPower (A : SArithmeticData F) (n : ℕ) (hn : IsLocalRootOrder n) :
    ∃ x : F, x ^ n = -1 := by
  refine ⟨A.zeta12 ^ (6 / n), ?_⟩
  rcases hn with rfl | rfl | rfl
  · rw [← pow_mul, show 6 / 2 * 2 = 6 from rfl, A.zeta12_pow_six]
  · rw [← pow_mul, show 6 / 3 * 3 = 6 from rfl, A.zeta12_pow_six]
  · rw [← pow_mul, show 6 / 6 * 6 = 6 from rfl, A.zeta12_pow_six]

theorem finite_neg_one_isPower (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (hn : IsLocalRootOrder n) :
    ∃ x : v.adicCompletion F, x ^ n = -1 := by
  obtain ⟨x, hx⟩ := A.neg_one_isPower n hn
  refine ⟨algebraMap F (v.adicCompletion F) x, ?_⟩
  rw [← map_pow, hx, map_neg, map_one]

theorem infinite_isComplex (A : SArithmeticData F) (w : InfinitePlace F) : w.IsComplex :=
  A.complex_place w

theorem infinite_unit_isPower (A : SArithmeticData F) (w : InfinitePlace F) (n : ℕ)
    (hn : IsLocalRootOrder n) (u : w.Completionˣ) :
    ∃ x : w.Completionˣ, x ^ n = u := by
  haveI hw : w.IsComplex := A.infinite_isComplex w
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl <;> decide
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw with he
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (e (u : w.Completion)) hn0
  have hroot : (e.symm y) ^ n = (u : w.Completion) := by
    rw [← map_pow, hy, RingEquiv.symm_apply_apply]
  have hne : e.symm y ≠ 0 := by
    intro h0
    have hzero : (e.symm y) ^ n = 0 := by rw [h0, zero_pow hn0.ne']
    rw [hroot] at hzero
    exact Units.ne_zero u hzero
  refine ⟨Units.mk0 (e.symm y) hne, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  exact hroot

theorem infinite_power_quotient_subsingleton (A : SArithmeticData F) (w : InfinitePlace F) (n : ℕ)
    (hn : IsLocalRootOrder n) :
    Subsingleton (PowerQuotient w.Completionˣ n) := by
  rw [QuotientGroup.subsingleton_iff, Subgroup.eq_top_iff']
  intro u
  obtain ⟨x, hx⟩ := A.infinite_unit_isPower w n hn u
  exact MonoidHom.mem_range.mpr ⟨x, hx⟩

theorem finite_natCast_ne_zero (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (hn : IsLocalRootOrder n) :
    (n : v.adicCompletion F) ≠ 0 := by
  have hn0 : n ≠ 0 := by rcases hn with rfl | rfl | rfl <;> decide
  intro h
  have h' : (n : F) = 0 :=
    RingHom.injective (algebraMap F (v.adicCompletion F)) (by
      rw [map_natCast, h, map_zero])
  exact Nat.cast_ne_zero.mpr hn0 h'

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Hilbert.InverseNormalizedHilbertSymbols
section






namespace DedekindZetaZeroFree
namespace NormalizedSymbolTransport

set_option autoImplicit false

variable {C M N : Type*} [CommGroup C] [CommGroup M] [CommGroup N]

def inverseTransport (e : M ≃* N) (B : C →* C →* N) : C →* C →* M where
  toFun a := e.symm.toMonoidHom.comp (invMonoidHom.comp (B a))
  map_one' := by
    ext b
    change e.symm (((B 1) b)⁻¹) = 1
    rw [map_one, MonoidHom.one_apply, inv_one, map_one]
  map_mul' := by
    intro a c
    ext b
    change e.symm (((B (a * c)) b)⁻¹) =
      e.symm ((B a b)⁻¹) * e.symm ((B c b)⁻¹)
    rw [map_mul, MonoidHom.mul_apply, mul_inv, map_mul]

theorem inverseTransport_apply (e : M ≃* N) (B : C →* C →* N) (a b : C) :
    inverseTransport e B a b = e.symm ((B a b)⁻¹) := rfl

theorem map_inverseTransport (e : M ≃* N) (B : C →* C →* N) (a b : C) :
    e (inverseTransport e B a b) = (B a b)⁻¹ := by
  simp [inverseTransport_apply]

theorem inverseTransport_skew (e : M ≃* N) (B : C →* C →* N)
    (hskew : ∀ a b : C, B a b = (B b a)⁻¹) (a b : C) :
    inverseTransport e B a b = (inverseTransport e B b a)⁻¹ := by
  simp [inverseTransport_apply, hskew a b]

theorem inverseTransport_left_nondegenerate (e : M ≃* N) (B : C →* C →* N)
    (h : ∀ a : C, (∀ b : C, B a b = 1) → a = 1) :
    ∀ a : C, (∀ b : C, inverseTransport e B a b = 1) → a = 1 := by
  intro a ha
  apply h a
  intro b
  have hb := congrArg e (ha b)
  simpa only [map_inverseTransport, map_one, inv_eq_one] using hb

end NormalizedSymbolTransport

namespace SArithmeticData

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

variable {F : Type} [Field F] [NumberField F]

def finiteSymbolInverseTransport (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (hn : IsLocalRootOrder n)
    (B : PowerQuotient (v.adicCompletion F)ˣ n →*
      PowerQuotient (v.adicCompletion F)ˣ n →* rootsOfUnity n (v.adicCompletion F)) :
    PowerQuotient (v.adicCompletion F)ˣ n →*
      PowerQuotient (v.adicCompletion F)ˣ n →* rootsOfUnity n F :=
  NormalizedSymbolTransport.inverseTransport (A.finiteRootsEquiv v n hn) B

theorem finiteSymbolInverseTransport_local_value (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (hn : IsLocalRootOrder n)
    (B : PowerQuotient (v.adicCompletion F)ˣ n →*
      PowerQuotient (v.adicCompletion F)ˣ n →* rootsOfUnity n (v.adicCompletion F))
    (a b : PowerQuotient (v.adicCompletion F)ˣ n) :
    ((A.finiteRootsEquiv v n hn (A.finiteSymbolInverseTransport v n hn B a b) :
      rootsOfUnity n (v.adicCompletion F)) : (v.adicCompletion F)ˣ) =
        ((B a b : rootsOfUnity n (v.adicCompletion F)) : (v.adicCompletion F)ˣ)⁻¹ := by
  exact congrArg Subtype.val
    (NormalizedSymbolTransport.map_inverseTransport (A.finiteRootsEquiv v n hn) B a b)

theorem finiteSymbolInverseTransport_exponentCompatibility (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (m n k : ℕ)
    (hm : IsLocalRootOrder m) (hn : IsLocalRootOrder n)
    (Bm : PowerQuotient (v.adicCompletion F)ˣ m →*
      PowerQuotient (v.adicCompletion F)ˣ m →* rootsOfUnity m (v.adicCompletion F))
    (Bn : PowerQuotient (v.adicCompletion F)ˣ n →*
      PowerQuotient (v.adicCompletion F)ˣ n →* rootsOfUnity n (v.adicCompletion F))
    (a b : (v.adicCompletion F)ˣ)
    (hcompat :
      (Bm (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) m).range a)
          (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) m).range b) :
        (v.adicCompletion F)ˣ) =
      (Bn (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) n).range a)
          (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) n).range b) :
        (v.adicCompletion F)ˣ) ^ k) :
    (A.finiteRootsEquiv v m hm
      (A.finiteSymbolInverseTransport v m hm Bm
        (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) m).range a)
        (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) m).range b)) :
      (v.adicCompletion F)ˣ) =
    (A.finiteRootsEquiv v n hn
      (A.finiteSymbolInverseTransport v n hn Bn
        (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) n).range a)
        (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) n).range b)) :
      (v.adicCompletion F)ˣ) ^ k := by
  rw [A.finiteSymbolInverseTransport_local_value,
    A.finiteSymbolInverseTransport_local_value, hcompat, inv_pow]

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.PowerClassIndices
section







open scoped NumberField Classical
open NumberField IsDedekindDomain
open LocalFieldTheory.DiscreteValuationField

namespace DedekindZetaZeroFree
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

instance instCFTPowerClassModule (K : Type*) [Field K] (n : ℕ+) :
    Module (ZMod (n : ℕ)) (Additive (ClassFieldTheory.PowerClassGroup K n)) := by
  change Module (ZMod (n : ℕ)) (Additive (PowerQuotient Kˣ (n : ℕ)))
  infer_instance

namespace SArithmeticData
variable {F : Type} [Field F] [NumberField F]

abbrev finiteCompletionLocalField (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :=
  LocalField.ofWithZeroValuation
    (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)))

abbrev finiteCompletionResidueChar (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (finiteCompletionLocalField F v).residueCharacteristic

def finiteCompletionDegree (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  let ν : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  letI : LocalField.MixedWithZeroValuationContext ν :=
    LocalField.mixedWithZeroValuationContext ν
  letI : Valued (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.mk' ν
  Module.finrank ℚ_[finiteCompletionResidueChar F v] (v.adicCompletion F)

private lemma isLocalRootOrder_of_hn {n : ℕ+} (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) :
    IsLocalRootOrder (n : ℕ) := by
  rcases hn with h | h <;> simp [IsLocalRootOrder, h]

private lemma primitiveRoots_nonempty (A : SArithmeticData F) (n : ℕ+)
    (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) :
    (primitiveRoots (n : ℕ) F).Nonempty :=
  ⟨A.zeta12 ^ (12 / (n : ℕ)),
    (mem_primitiveRoots n.pos).2 (A.primitive_root (n : ℕ) (isLocalRootOrder_of_hn hn))⟩

private lemma residueChar_prime (v : HeightOneSpectrum (𝓞 F)) :
    (finiteCompletionResidueChar F v).Prime :=
  (finiteCompletionLocalField F v).residueCharacteristic_prime

private lemma card_powerClass_eq (A : SArithmeticData F) (n : ℕ+)
    (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) (v : HeightOneSpectrum (𝓞 F)) :
    Nat.card (ClassFieldTheory.PowerClassGroup (v.adicCompletion F) n) =
      (n : ℕ) * ((n : ℕ) *
        finiteCompletionResidueChar F v ^
          (finiteCompletionDegree F v *
            padicValNat (finiteCompletionResidueChar F v) (n : ℕ))) := by
  have hcard := GlobalClassFieldTheory.ClassFieldAxiom.card_finitePlace_nthPowerQuotient
    (K := F) n (primitiveRoots_nonempty A n hn) v
  simpa only [ClassFieldTheory.PowerClassGroup, finiteCompletionResidueChar,
    finiteCompletionLocalField, finiteCompletionDegree] using hcard

theorem finite_power_class_finite (A : SArithmeticData F) (n : ℕ+)
    (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ A.Sf) :
    Finite (ClassFieldTheory.PowerClassGroup (v.adicCompletion F) n) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_powerClass_eq A n hn v]
  exact Nat.mul_ne_zero n.ne_zero
    (Nat.mul_ne_zero n.ne_zero (pow_ne_zero _ (residueChar_prime v).ne_zero))

end SArithmeticData
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Hilbert.ProductFormula
section









open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem actualHilbert_roots (A : SArithmeticData F) (n : ℕ+)
    (hn : IsLocalRootOrder n) : (primitiveRoots (n : ℕ) F).Nonempty :=
  ⟨_, (mem_primitiveRoots n.pos).2 (A.primitive_root n hn)⟩

def actualRawHilbert (A : SArithmeticData F) (n : ℕ+)
    (hn : IsLocalRootOrder n) : ClassFieldTheory.GlobalHilbertPairingFamily F n :=
  ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F n (A.actualHilbert_roots n hn)

def actualLocalHilbert (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ+) (hn : IsLocalRootOrder n) :
    PowerQuotient (v.adicCompletion F)ˣ n →*
      PowerQuotient (v.adicCompletion F)ˣ n →* rootsOfUnity n F :=
  A.finiteSymbolInverseTransport v n hn (A.actualRawHilbert n hn v)

def actualLocalSymbol (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ+) (hn : IsLocalRootOrder n) (a b : (v.adicCompletion F)ˣ) :
    rootsOfUnity n F :=
  A.actualLocalHilbert v n hn
    (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) n).range a)
    (QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) n).range b)

def H_S (A : SArithmeticData F) (x y : A.G) : rootsOfUnity 6 F :=
  ∏ v : {v // v ∈ A.Sf}, A.actualLocalSymbol v.val 6 (Or.inr (Or.inr rfl))
    (x.2 v) (y.2 v)

theorem actualRawHilbert_isLocal (A : SArithmeticData F) (n : ℕ+)
    (hn : IsLocalRootOrder n) (v : HeightOneSpectrum (𝓞 F)) :
    ClassFieldTheory.HilbertPairing.IsLocalHilbertPairing (A.actualRawHilbert n hn v) :=
  ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F n
    (A.actualHilbert_roots n hn) v

theorem actualLocalHilbert_local_value (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) (hn : IsLocalRootOrder n)
    (a b : PowerQuotient (v.adicCompletion F)ˣ n) :
    A.finiteRootsEquiv v n hn (A.actualLocalHilbert v n hn a b) =
      (A.actualRawHilbert n hn v a b)⁻¹ :=
  NormalizedSymbolTransport.map_inverseTransport _ _ _ _

theorem actualLocalHilbert_skew (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) (hn : IsLocalRootOrder n)
    (a b : PowerQuotient (v.adicCompletion F)ˣ n) :
    A.actualLocalHilbert v n hn a b = (A.actualLocalHilbert v n hn b a)⁻¹ :=
  NormalizedSymbolTransport.inverseTransport_skew _ _
    (A.actualRawHilbert_isLocal n hn v).2.1 a b

theorem actualLocalHilbert_left_nondegenerate (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) (hn : IsLocalRootOrder n)
    (a : PowerQuotient (v.adicCompletion F)ˣ n)
    (ha : ∀ b, A.actualLocalHilbert v n hn a b = 1) : a = 1 :=
  NormalizedSymbolTransport.inverseTransport_left_nondegenerate _ _
    (A.actualRawHilbert_isLocal n hn v).2.2.1.1 a ha

theorem H_S_mul_left (A : SArithmeticData F) (x z y : A.G) :
    A.H_S (x * z) y = A.H_S x y * A.H_S z y := by
  classical
  unfold H_S actualLocalSymbol
  simp only [Prod.snd_mul, Pi.mul_apply, map_mul, MonoidHom.mul_apply,
    Finset.prod_mul_distrib]
  exact Finset.prod_mul_distrib

theorem H_S_mul_right (A : SArithmeticData F) (x y z : A.G) :
    A.H_S x (y * z) = A.H_S x y * A.H_S x z := by
  classical
  unfold H_S actualLocalSymbol
  simp only [Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  exact Finset.prod_mul_distrib

theorem H_S_skew (A : SArithmeticData F) (x y : A.G) :
    A.H_S x y = (A.H_S y x)⁻¹ := by
  classical
  calc
    _ = ∏ v : {v // v ∈ A.Sf},
        (A.actualLocalSymbol v.val 6 (Or.inr (Or.inr rfl)) (y.2 v) (x.2 v))⁻¹ := by
      apply Finset.prod_congr rfl
      intro v hv
      exact A.actualLocalHilbert_skew v.val 6 (Or.inr (Or.inr rfl)) _ _
    _ = _ := Finset.prod_inv_distrib _

theorem actualLocalSymbol_diagonal (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) (hn : IsLocalRootOrder n) (a b : Fˣ) :
    A.actualLocalSymbol v n hn
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b) =
    (ClassFieldTheory.GlobalHilbertPairingFamily.finiteFactor F
      (A.actualRawHilbert n hn) (A.actualHilbert_roots n hn) v a b)⁻¹ := by
  change (A.finiteRootsEquiv v n hn).symm (_⁻¹) = _
  rw [map_inv]
  rfl

theorem actualSextic_productFormula (A : SArithmeticData F) (a b : Fˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 F), A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)) = 1 := by
  have h := (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_productFormula
    F 6 (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl)))).2.2 a b
  have hraw : (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      ClassFieldTheory.GlobalHilbertPairingFamily.finiteFactor F
        (A.actualRawHilbert 6 (Or.inr (Or.inr rfl)))
        (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a b) = 1 := by
    simpa only [ClassFieldTheory.globalInfinitePlaceHilbertSymbol,
      show ((6 : ℕ+) : ℕ) ≠ 2 by decide, dite_false,
      Finset.prod_const_one, one_mul, actualRawHilbert] using h
  calc
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        (ClassFieldTheory.GlobalHilbertPairingFamily.finiteFactor F
          (A.actualRawHilbert 6 (Or.inr (Or.inr rfl)))
          (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a b)⁻¹ := by
      apply finprod_congr
      intro v
      exact A.actualLocalSymbol_diagonal v 6 (Or.inr (Or.inr rfl)) a b
    _ = 1 := by rw [finprod_inv_distrib, hraw, inv_one]

private theorem raw_exponent (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (m n : ℕ+)
    (hm : IsLocalRootOrder m) (hn : IsLocalRootOrder n)
    (hmn : (m : ℕ) ∣ (n : ℕ)) (a b : (v.adicCompletion F)ˣ) :
    (A.actualRawHilbert m hm v (ClassFieldTheory.powerClass _ m a)
      (ClassFieldTheory.powerClass _ m b)).1 =
    (A.actualRawHilbert n hn v (ClassFieldTheory.powerClass _ n a)
      (ClassFieldTheory.powerClass _ n b)).1 ^ ((n : ℕ) / (m : ℕ)) := by
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  letI : ValuativeRel C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  letI : CharZero C := charZero_of_injective_algebraMap (algebraMap F C).injective
  let e := (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let eu : Cˣ ≃* (v.adicCompletion F)ˣ := Units.mapEquiv e.toMulEquiv
  have hroots (r : ℕ+) (hr : IsLocalRootOrder r) :
      (primitiveRoots (r : ℕ) C).Nonempty := by
    obtain ⟨ζ, hζ⟩ := A.actualHilbert_roots r hr
    exact ⟨algebraMap F C ζ, (mem_primitiveRoots r.pos).2
      (((mem_primitiveRoots r.pos).1 hζ).map_of_injective (algebraMap F C).injective)⟩
  have ht (r : ℕ+) (hr : IsLocalRootOrder r) (x : rootsOfUnity (r : ℕ) C) :
      (ClassFieldTheory.rootsOfUnityEquivOfRingEquiv e r (hroots r hr) x).1 = eu x.1 := by
    letI : NeZero (r : ℕ) := ⟨r.pos.ne'⟩
    apply Units.ext
    exact (val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe e.injective (hroots r hr) x).symm
  change (ClassFieldTheory.hilbertPairingOfRingEquiv e m (hroots m hm)
      (ClassFieldTheory.localHilbertPairing C m (Nat.cast_ne_zero.mpr m.ne_zero) (hroots m hm))
      (ClassFieldTheory.powerClass _ m a) (ClassFieldTheory.powerClass _ m b)).1 =
    (ClassFieldTheory.hilbertPairingOfRingEquiv e n (hroots n hn)
      (ClassFieldTheory.localHilbertPairing C n (Nat.cast_ne_zero.mpr n.ne_zero) (hroots n hn))
      (ClassFieldTheory.powerClass _ n a) (ClassFieldTheory.powerClass _ n b)).1 ^ _
  rw [ClassFieldTheory.hilbertPairingOfRingEquiv_apply,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass,
    ClassFieldTheory.hilbertPairingOfRingEquiv_apply,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass,
    ht m hm, ht n hn, ClassFieldTheory.localHilbertPairing_powerClass,
    ClassFieldTheory.localHilbertPairing_powerClass]
  simpa [eu, Units.mapEquiv_symm, ClassFieldTheory.localHilbertSymbol,
    KummerTheory.nthRootsSubgroupEquivRootsOfUnity] using congrArg eu
    (LocalClassFieldTheory.Kummer.localHilbertSymbol_exponentCompatibility C m n
      (Nat.cast_ne_zero.mpr m.ne_zero) (Nat.cast_ne_zero.mpr n.ne_zero)
      (hroots m hm) (hroots n hn) hmn (eu.symm a) (eu.symm b))

theorem actualLocalSymbol_two_six (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    (A.finiteRootsEquiv v 2 (Or.inl rfl)
      (A.actualLocalSymbol v 2 (Or.inl rfl) a b) : (v.adicCompletion F)ˣ) =
    (A.finiteRootsEquiv v 6 (Or.inr (Or.inr rfl))
      (A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl)) a b) : (v.adicCompletion F)ˣ) ^ 3 := by
  exact A.finiteSymbolInverseTransport_exponentCompatibility v 2 6 3
    (Or.inl rfl) (Or.inr (Or.inr rfl))
    (A.actualRawHilbert 2 (Or.inl rfl) v)
    (A.actualRawHilbert 6 (Or.inr (Or.inr rfl)) v) a b (by
      exact A.raw_exponent v 2 6
        (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) a b)

theorem actualLocalSymbol_three_six (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    (A.finiteRootsEquiv v 3 (Or.inr (Or.inl rfl))
      (A.actualLocalSymbol v 3 (Or.inr (Or.inl rfl)) a b) : (v.adicCompletion F)ˣ) =
    (A.finiteRootsEquiv v 6 (Or.inr (Or.inr rfl))
      (A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl)) a b) : (v.adicCompletion F)ˣ) ^ 2 := by
  exact A.finiteSymbolInverseTransport_exponentCompatibility v 3 6 2
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    (A.actualRawHilbert 3 (Or.inr (Or.inl rfl)) v)
    (A.actualRawHilbert 6 (Or.inr (Or.inr rfl)) v) a b (by
      exact A.raw_exponent v 3 6 (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr rfl)) (by decide) a b)

private theorem outside (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ A.Sf) (a b : A.U) :
    A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a.val)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b.val) = 1 := by
  have hdiag := A.actualLocalSymbol_diagonal v 6 (Or.inr (Or.inr rfl)) a.val b.val
  rw [hdiag]
  have hn : v.valuation F (6 : F) = 1 := by
    have h6 : (6 : 𝓞 F) ∉ v.asIdeal := fun h => hv (A.above_six v h)
    convert (v.valuation_eq_one_iff_notMem (K := F) (r := (6 : 𝓞 F))).2 h6 using 1 <;> norm_cast
  have h := GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol_eq_one_of_valuation_eq_one
    F 6 (by norm_num) (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) a.val b.val v
    (a.property v hv) (b.property v hv) hn
  have hf := ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_finiteFactor
    F 6 (by norm_num) (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a.val b.val
  have hh : ClassFieldTheory.globalFinitePlaceHilbertSymbol F 6 (by norm_num)
      (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a.val b.val = 1 := by
    change (KummerTheory.nthRootsSubgroupEquivRootsOfUnity F 6
    (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol F 6 (by norm_num)
      (A.actualHilbert_roots 6 (Or.inr (Or.inr rfl))) v a.val b.val)) = 1
    exact (congrArg (KummerTheory.nthRootsSubgroupEquivRootsOfUnity F 6) h).trans
      (map_one _)
  exact (congrArg Inv.inv (hf.trans hh)).trans (inv_one)

theorem H_S_sunit_isotropy (A : SArithmeticData F) (a b : A.U) :
    A.H_S (A.diagonal a.val) (A.diagonal b.val) = 1 := by
  let f : HeightOneSpectrum (𝓞 F) → rootsOfUnity 6 F := fun v =>
    A.actualLocalSymbol v 6 (Or.inr (Or.inr rfl))
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a.val)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b.val)
  have hsupport : Function.mulSupport f ⊆ A.Sf := by
    intro v hv
    by_contra hnot
    exact hv (outside A v hnot a b)
  have hprod := finprod_eq_prod_of_mulSupport_subset f hsupport
  have hformula := A.actualSextic_productFormula a.val b.val
  calc
    A.H_S (A.diagonal a.val) (A.diagonal b.val) = ∏ v ∈ A.Sf, f v := by
      exact Finset.prod_coe_sort A.Sf f
    _ = ∏ᶠ v, f v := hprod.symm
    _ = 1 := hformula

end
end DedekindZetaZeroFree.SArithmeticData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CubicUnitRootBalls
section






namespace DedekindZetaZeroFree
namespace CubicUnitBalls

variable {K : Type*} [Field K]

abbrev Ring (v : AddValuation K (WithTop ℤ)) := v.toValuation.valuationSubring

def principalUnits (v : AddValuation K (WithTop ℤ)) (j : ℕ) : Set (Ring v)ˣ :=
  if j = 0 then Set.univ else
    {u | (u : Ring v) - 1 ∈ (IsLocalRing.maximalIdeal (Ring v)) ^ j}

def cubicPreimage (v : AddValuation K (WithTop ℤ)) (j : ℕ) : Set (Ring v)ˣ :=
  {u | u ^ 3 ∈ principalUnits v j}

def cubeRoots (v : AddValuation K (WithTop ℤ)) (ζ : (Ring v)ˣ) : Set (Ring v)ˣ :=
  {1, ζ, ζ ^ 2}

def rootCoset (v : AddValuation K (WithTop ℤ)) (ξ : (Ring v)ˣ) (j : ℕ) : Set (Ring v)ˣ :=
  (fun u => ξ * u) '' principalUnits v j

noncomputable def rootDepth (v : AddValuation K (WithTop ℤ)) (ζ : (Ring v)ˣ) : ℕ :=
  (v (1 - ((ζ : Ring v) : K))).untopD 0 |>.toNat

theorem rootDepth_spec [CharZero K] (v : AddValuation K (WithTop ℤ))
    (hnormalized : ∃ π : K, v π = (1 : WithTop ℤ))
    (ζ : (Ring v)ˣ) (hζ : IsPrimitiveRoot ((ζ : Ring v) : K) 3) :
    v (1 - ((ζ : Ring v) : K)) = (rootDepth v ζ : WithTop ℤ) := by
  have hne : v (1 - ((ζ : Ring v) : K)) ≠ ⊤ := by
    exact fun h => (hζ.ne_one (by decide)) ((sub_eq_zero.mp (v.top_iff.mp h)).symm)
  have hnonneg : 0 ≤ v (1 - ((ζ : Ring v) : K)) := by
    exact ((1 - (ζ : Ring v)) : Ring v).property
  generalize he : v (1 - ((ζ : Ring v) : K)) = a at *
  cases a with
  | top => exact (hne rfl).elim
  | coe a =>
    have ha : 0 ≤ a := by exact_mod_cast hnonneg
    simp only [rootDepth, he, WithTop.untopD_coe]
    exact_mod_cast (Int.toNat_of_nonneg ha).symm

theorem mem_maximalIdeal_pow_iff {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (hnormalized : ∃ π : K, v π = (1 : WithTop ℤ))
    (a : Ring v) (j : ℕ) :
    a ∈ (IsLocalRing.maximalIdeal (Ring v)) ^ j ↔ (j : WithTop ℤ) ≤ v (a : K) := by
  obtain ⟨π, hπ⟩ := hnormalized
  let p : Ring v := ⟨π, by change 0 ≤ v π; rw [hπ]; decide⟩
  have hp : v (p : K) = 1 := hπ
  have hm : IsLocalRing.maximalIdeal (Ring v) = Ideal.span {p} := by
    ext b
    rw [Valuation.mem_maximalIdeal_iff, Ideal.mem_span_singleton,
      (Valuation.valuationSubring.integers v.toValuation).dvd_iff_le]
    change 0 < v (b : K) ↔ v (p : K) ≤ v (b : K)
    rw [hp]
    cases v (b : K) with
    | top => simp
    | coe b => norm_cast
  rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    (Valuation.valuationSubring.integers v.toValuation).dvd_iff_le]
  change v ((p : K) ^ j) ≤ v (a : K) ↔ _
  rw [v.map_pow, hp]
  have hn : j • (1 : WithTop ℤ) = (j : WithTop ℤ) := by
    change j • (↑(1 : ℤ) : WithTop ℤ) = ↑(j : ℤ)
    rw [← WithTop.coe_nsmul]
    simp
  rw [hn]

theorem mem_principalUnits_iff (v : AddValuation K (WithTop ℤ)) (hn : ∃ π : K, v π = 1)
    (u : (Ring v)ˣ) (j : ℕ) (hj : j ≠ 0) :
    u ∈ principalUnits v j ↔ (j : WithTop ℤ) ≤ v (((u : Ring v) : K) - 1) := by
  rw [principalUnits, if_neg hj]
  change (u : Ring v) - 1 ∈ IsLocalRing.maximalIdeal (Ring v) ^ j ↔ _
  rw [mem_maximalIdeal_pow_iff v hn]
  convert Iff.rfl using 2 <;> simp

theorem unit_valuation_eq_zero (v : AddValuation K (WithTop ℤ)) (u : (Ring v)ˣ) : v ((u : Ring v) : K) = 0 := by
  have h := (Valuation.valuationSubring.integers v.toValuation).one_of_isUnit u.isUnit
  exact h
theorem cubeRoots_sub_valuation [CharZero K] (v : AddValuation K (WithTop ℤ))
    (hn : ∃ π : K, v π = 1) (ζ : (Ring v)ˣ) (hz : IsPrimitiveRoot ((ζ : Ring v) : K) 3)
    (ξ η : (Ring v)ˣ) (hξ : ξ ∈ cubeRoots v ζ) (hη : η ∈ cubeRoots v ζ) (hne : ξ ≠ η) :
    v (((ξ : Ring v) : K) - ((η : Ring v) : K)) = (rootDepth v ζ : WithTop ℤ) := by
  have hp : (((ζ : Ring v) : K)) ^ 3 = 1 := hz.pow_eq_one
  have hs : 1 - (((ζ : Ring v) : K)) ^ 2 = - (((ζ : Ring v) : K)) ^ 2 * (1 - ((ζ : Ring v) : K)) := by
    calc
      _ = - (((ζ : Ring v) : K)) ^ 2 * (1 - ((ζ : Ring v) : K)) + (1 - (((ζ : Ring v) : K)) ^ 3) := by ring
      _ = _ := by rw [hp]; ring
  have hv2 : v (1 - (((ζ : Ring v) : K)) ^ 2) = (rootDepth v ζ : WithTop ℤ) := by
    rw [hs, v.map_mul, v.map_neg, v.map_pow, unit_valuation_eq_zero, rootDepth_spec v hn ζ hz]
    simp
  have hv12 : v (((ζ : Ring v) : K) - (((ζ : Ring v) : K)) ^ 2) = (rootDepth v ζ : WithTop ℤ) := by
    rw [show ((ζ : Ring v) : K) - (((ζ : Ring v) : K)) ^ 2 = ((ζ : Ring v) : K) * (1 - ((ζ : Ring v) : K)) by ring,
      v.map_mul, unit_valuation_eq_zero, rootDepth_spec v hn ζ hz, zero_add]
  have hv1 := rootDepth_spec v hn ζ hz
  simp only [cubeRoots, Set.mem_insert_iff, Set.mem_singleton_iff] at hξ hη
  rcases hξ with hξ | hξ | hξ <;> rcases hη with hη | hη | hη
  all_goals try exact (hne (hξ.trans hη.symm)).elim
  all_goals try (simpa [hξ, hη] using hv1)
  all_goals try (simpa [hξ, hη] using hv2)
  all_goals try (simpa [hξ, hη] using hv12)
  all_goals try (simpa [hξ, hη, v.map_sub_swap] using hv1)
  all_goals try (simpa [hξ, hη, v.map_sub_swap] using hv2)
  all_goals try (simpa [hξ, hη, v.map_sub_swap] using hv12)
theorem rootCoset_valuation_le (v : AddValuation K (WithTop ℤ))
    (hn : ∃ π : K, v π = 1) (ξ u : (Ring v)ˣ) (j : ℕ) (hj : j ≠ 0)
    (hu : u ∈ rootCoset v ξ j) :
    (j : WithTop ℤ) ≤ v (((u : Ring v) : K) - ((ξ : Ring v) : K)) := by
  obtain ⟨a, ha, rfl⟩ := hu
  have ha' : (j : WithTop ℤ) ≤ v (((a : Ring v) : K) - 1) := by
    have h := (mem_maximalIdeal_pow_iff v hn ((a : Ring v) - 1) j).mp
      (by simpa [principalUnits, hj] using ha)
    convert h using 1 <;> simp
  have hf : (((ξ * a : (Ring v)ˣ) : Ring v) : K) - ((ξ : Ring v) : K) =
      ((ξ : Ring v) : K) * (((a : Ring v) : K) - 1) := by simp; ring
  rw [hf, v.map_mul, unit_valuation_eq_zero, zero_add]
  exact ha'

theorem rootCosets_pairwise_disjoint [CharZero K] (v : AddValuation K (WithTop ℤ))
    (hnormalized : ∃ π : K, v π = (1 : WithTop ℤ))
    (ζ : (Ring v)ˣ) (hζ : IsPrimitiveRoot ((ζ : Ring v) : K) 3)
    (j : ℕ) (hj : 1 ≤ j) (hdeep : 3 * rootDepth v ζ < j) :
    (cubeRoots v ζ).Pairwise (fun ξ η =>
      Disjoint (rootCoset v ξ (j - 2 * rootDepth v ζ))
        (rootCoset v η (j - 2 * rootDepth v ζ))) := by
  intro ξ hξ η hη hne
  apply Set.disjoint_left.mpr
  intro u huξ huη
  have hj0 : j - 2 * rootDepth v ζ ≠ 0 := by omega
  have h1 := rootCoset_valuation_le v hnormalized ξ u (j - 2 * rootDepth v ζ) hj0 huξ
  have h2 := rootCoset_valuation_le v hnormalized η u (j - 2 * rootDepth v ζ) hj0 huη
  have h3 : (↑(j - 2 * rootDepth v ζ) : WithTop ℤ) ≤
      v (((ξ : Ring v) : K) - ((η : Ring v) : K)) := by
    have h := v.map_sub (((u : Ring v) : K) - ((η : Ring v) : K))
      (((u : Ring v) : K) - ((ξ : Ring v) : K))
    have hf : (((u : Ring v) : K) - ((η : Ring v) : K)) -
      (((u : Ring v) : K) - ((ξ : Ring v) : K)) =
      ((ξ : Ring v) : K) - ((η : Ring v) : K) := by ring
    rw [hf] at h
    exact le_trans (le_min h2 h1) h
  rw [cubeRoots_sub_valuation v hnormalized ζ hζ ξ η hξ hη hne] at h3
  have h4 : ((j - 2 * rootDepth v ζ : ℕ) : ℤ) ≤ (rootDepth v ζ : ℤ) := by
    exact_mod_cast h3
  omega

private theorem cubic_factor [CharZero K] (v : AddValuation K (WithTop ℤ))
    (ζ : (Ring v)ˣ) (hz : IsPrimitiveRoot ((ζ : Ring v) : K) 3) (x : K) :
    v (x ^ 3 - 1) = v (x - 1) + v (x - ((ζ : Ring v) : K)) +
      v (x - ((ζ : Ring v) : K) ^ 2) := by
  let z : K := ((ζ : Ring v) : K)
  have hp : z ^ 2 + z + 1 = 0 := by
    have : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz.pow_eq_one]; ring
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))
  have hf : x ^ 3 - 1 = (x - 1) * (x - z) * (x - z ^ 2) := by
    calc
      _ = (x - 1) * (x - z) * (x - z ^ 2) +
        (x - 1) * x * (z ^ 2 + z + 1) - (x - 1) * (z ^ 3 - 1) := by ring
      _ = _ := by rw [hp, hz.pow_eq_one]; ring
  rw [hf, v.map_mul, v.map_mul]

private theorem distance_large (v : AddValuation K (WithTop ℤ)) (x a b : K)
    (h : v (a - b) < v (x - a)) : v (x - b) = v (a - b) := by
  rw [show x - b = (x - a) + (a - b) by ring]
  exact v.map_add_eq_of_lt_right h

private theorem rootCoset_valuation_iff (v : AddValuation K (WithTop ℤ))
    (hn : ∃ π : K, v π = 1) (ξ u : (Ring v)ˣ) (j : ℕ) (hj : j ≠ 0) :
    u ∈ rootCoset v ξ j ↔ (j : WithTop ℤ) ≤ v (((u : Ring v) : K) - ((ξ : Ring v) : K)) := by
  constructor
  · exact rootCoset_valuation_le v hn ξ u j hj
  · intro hu
    refine ⟨ξ⁻¹ * u, ?_, by simp⟩
    rw [mem_principalUnits_iff v hn _ j hj]
    have hf : (((ξ⁻¹ * u : (Ring v)ˣ) : Ring v) : K) - 1 =
        (((ξ⁻¹ : (Ring v)ˣ) : Ring v) : K) * (((u : Ring v) : K) - ((ξ : Ring v) : K)) := by
      have hh : (((ξ⁻¹ : (Ring v)ˣ) : Ring v) : K) * ((ξ : Ring v) : K) = 1 := by
        have h := ξ.inv_mul
        exact_mod_cast h
      change (((ξ⁻¹ : (Ring v)ˣ) : Ring v) : K) * ((u : Ring v) : K) - 1 = _
      rw [mul_sub, hh]
    rw [hf, v.map_mul, unit_valuation_eq_zero, zero_add]
    exact hu

private theorem root_gaps [CharZero K] (v : AddValuation K (WithTop ℤ))
    (hn : ∃ π : K, v π = 1) (ζ : (Ring v)ˣ)
    (hz : IsPrimitiveRoot ((ζ : Ring v) : K) 3) :
    v (1 - ((ζ : Ring v) : K)) = (rootDepth v ζ : WithTop ℤ) ∧
    v (1 - ((ζ : Ring v) : K) ^ 2) = (rootDepth v ζ : WithTop ℤ) ∧
    v (((ζ : Ring v) : K) - ((ζ : Ring v) : K) ^ 2) =
      (rootDepth v ζ : WithTop ℤ) := by
  have hzn : ζ ≠ 1 := by
    intro h
    apply hz.ne_one (by decide)
    simpa [h]
  have hzn2 : ζ ^ 2 ≠ 1 := by
    intro h
    exact hz.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide : 2 < 3)
      (by simpa using congrArg (fun a : (Ring v)ˣ => ((a : Ring v) : K)) h)
  have hzn12 : ζ ≠ ζ ^ 2 := by
    intro h
    have he := congrArg (fun t : (Ring v)ˣ => ζ⁻¹ * t) h
    have hh : 1 = ζ := by simpa [pow_two, mul_assoc] using he
    exact hzn hh.symm
  refine ⟨rootDepth_spec v hn ζ hz, ?_, ?_⟩
  · have h := cubeRoots_sub_valuation v hn ζ hz 1 (ζ ^ 2)
      (by simp [cubeRoots]) (by simp [cubeRoots]) (Ne.symm hzn2)
    simpa using h
  · exact cubeRoots_sub_valuation v hn ζ hz ζ (ζ ^ 2)
      (by simp [cubeRoots]) (by simp [cubeRoots]) hzn12

private theorem depth_shift (t : WithTop ℤ) (j r : ℕ) (h : 2 * r ≤ j) :
    (j : WithTop ℤ) ≤ t + (r : WithTop ℤ) + r ↔
      ((j - 2 * r : ℕ) : WithTop ℤ) ≤ t := by
  cases t with
  | top => simp
  | coe t =>
    change (↑(j : ℤ) : WithTop ℤ) ≤ ↑t + ↑(r : ℤ) + ↑(r : ℤ) ↔
      (↑((j - 2 * r : ℕ) : ℤ) : WithTop ℤ) ≤ ↑t
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

private theorem three_balls (v : AddValuation K (WithTop ℤ)) (x a b c : K)
    (r j : ℕ) (hj : 3 * r < j)
    (hab : v (a - b) = (r : WithTop ℤ))
    (hac : v (a - c) = (r : WithTop ℤ))
    (hbc : v (b - c) = (r : WithTop ℤ)) :
    (j : WithTop ℤ) ≤ v (x - a) + v (x - b) + v (x - c) ↔
    ((j - 2 * r : ℕ) : WithTop ℤ) ≤ v (x - a) ∨
    ((j - 2 * r : ℕ) : WithTop ℤ) ≤ v (x - b) ∨
    ((j - 2 * r : ℕ) : WithTop ℤ) ≤ v (x - c) := by
  have hdr : (r : WithTop ℤ) < ((j - 2 * r : ℕ) : WithTop ℤ) := by
    exact_mod_cast (show r < j - 2 * r by omega)
  have hba : v (b - a) = (r : WithTop ℤ) := by rw [v.map_sub_swap, hab]
  have hca : v (c - a) = (r : WithTop ℤ) := by rw [v.map_sub_swap, hac]
  have hcb : v (c - b) = (r : WithTop ℤ) := by rw [v.map_sub_swap, hbc]
  have caseA (h : (r : WithTop ℤ) < v (x - a)) :
      v (x - b) = (r : WithTop ℤ) ∧ v (x - c) = (r : WithTop ℤ) := by
    exact ⟨(distance_large v x a b (by rwa [hab])).trans hab,
      (distance_large v x a c (by rwa [hac])).trans hac⟩
  have caseB (h : (r : WithTop ℤ) < v (x - b)) :
      v (x - a) = (r : WithTop ℤ) ∧ v (x - c) = (r : WithTop ℤ) := by
    exact ⟨(distance_large v x b a (by rwa [hba])).trans hba,
      (distance_large v x b c (by rwa [hbc])).trans hbc⟩
  have caseC (h : (r : WithTop ℤ) < v (x - c)) :
      v (x - a) = (r : WithTop ℤ) ∧ v (x - b) = (r : WithTop ℤ) := by
    exact ⟨(distance_large v x c a (by rwa [hca])).trans hca,
      (distance_large v x c b (by rwa [hcb])).trans hcb⟩
  have shift := fun t => depth_shift t j r (by omega)
  constructor
  · intro h
    by_cases ha : (r : WithTop ℤ) < v (x - a)
    · obtain ⟨hb, hc⟩ := caseA ha
      rw [hb, hc] at h
      exact Or.inl ((shift _).mp h)
    by_cases hb : (r : WithTop ℤ) < v (x - b)
    · obtain ⟨ha, hc⟩ := caseB hb
      rw [ha, hc, add_comm (r : WithTop ℤ) (v (x - b))] at h
      exact Or.inr (Or.inl ((shift _).mp h))
    by_cases hc : (r : WithTop ℤ) < v (x - c)
    · obtain ⟨ha, hb⟩ := caseC hc
      rw [ha, hb] at h
      have he : (r : WithTop ℤ) + r + v (x - c) = v (x - c) + r + r := by ac_rfl
      rw [he] at h
      exact Or.inr (Or.inr ((shift _).mp h))
    have hle : (j : WithTop ℤ) ≤ (r : WithTop ℤ) + r + r :=
      h.trans (add_le_add (add_le_add (le_of_not_gt ha) (le_of_not_gt hb)) (le_of_not_gt hc))
    change (↑(j : ℤ) : WithTop ℤ) ≤ ↑(r : ℤ) + ↑(r : ℤ) + ↑(r : ℤ) at hle
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    omega
  · rintro (h | h | h)
    · obtain ⟨hb, hc⟩ := caseA (hdr.trans_le h)
      rw [hb, hc]
      exact (shift _).mpr h
    · obtain ⟨ha, hc⟩ := caseB (hdr.trans_le h)
      rw [ha, hc, add_comm (r : WithTop ℤ) (v (x - b))]
      exact (shift _).mpr h
    · obtain ⟨ha, hb⟩ := caseC (hdr.trans_le h)
      rw [ha, hb]
      have he : (r : WithTop ℤ) + r + v (x - c) = v (x - c) + r + r := by ac_rfl
      rw [he]
      exact (shift _).mpr h

theorem cubicPreimage_deep [CharZero K] (v : AddValuation K (WithTop ℤ))
    (hnormalized : ∃ π : K, v π = (1 : WithTop ℤ))
    (ζ : (Ring v)ˣ) (hζ : IsPrimitiveRoot ((ζ : Ring v) : K) 3)
    (j : ℕ) (hj : 1 ≤ j) (hdeep : 3 * rootDepth v ζ < j) :
    cubicPreimage v j = ⋃ ξ ∈ cubeRoots v ζ, rootCoset v ξ (j - 2 * rootDepth v ζ) := by
  ext u
  rw [cubicPreimage, Set.mem_setOf_eq,
    mem_principalUnits_iff v hnormalized _ j (by omega)]
  change (j : WithTop ℤ) ≤ v (((u : Ring v) : K) ^ 3 - 1) ↔ _
  rw [cubic_factor v ζ hζ]
  obtain ⟨hg1, hg2, hg3⟩ := root_gaps v hnormalized ζ hζ
  rw [three_balls v ((u : Ring v) : K) 1 ((ζ : Ring v) : K)
    (((ζ : Ring v) : K) ^ 2) (rootDepth v ζ) j hdeep hg1 hg2 hg3]
  have hd : j - 2 * rootDepth v ζ ≠ 0 := by omega
  simp only [cubeRoots, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · refine ⟨1, Or.inl rfl, ?_⟩
      exact (rootCoset_valuation_iff v hnormalized 1 u _ hd).mpr (by simpa using h)
    · refine ⟨ζ, Or.inr (Or.inl rfl), ?_⟩
      exact (rootCoset_valuation_iff v hnormalized ζ u _ hd).mpr h
    · refine ⟨ζ ^ 2, Or.inr (Or.inr rfl), ?_⟩
      exact (rootCoset_valuation_iff v hnormalized (ζ ^ 2) u _ hd).mpr (by simpa using h)
  · rintro ⟨ξ, hξ, hu⟩
    have h := (rootCoset_valuation_iff v hnormalized ξ u _ hd).mp hu
    rcases hξ with rfl | rfl | rfl
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simpa using h))

end CubicUnitBalls
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TruncatedCubicUnitIndices
section






section
namespace DedekindZetaZeroFree.KPCubicUnitIndices.CubicPreimageCosets
open ValuativeRel
open scoped Valued
private theorem mem_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (a : O) (j : ℕ) :
    a ∈ IsLocalRing.maximalIdeal O ^ j ↔ (j : ℕ∞) ≤ IsDiscreteValuationRing.addVal O a := by
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, hp.addVal_pow]

private theorem shallow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (z : O) (hz : IsPrimitiveRoot z 3)
    (x : O) (j : ℕ) (hs : j ≤ 3 * (IsDiscreteValuationRing.addVal O (1 - z)).toNat) :
    (j : ℕ∞) ≤ IsDiscreteValuationRing.addVal O (x ^ 3 - 1) ↔
      (((j + 2) / 3 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal O (x - 1) := by
  let v := IsDiscreteValuationRing.addVal O
  let r := (v (1 - z)).toNat
  have hr : v (1 - z) = (r : ℕ∞) := by
    exact (ENat.natCast_toNat (fun h => hz.ne_one (by decide)
      (sub_eq_zero.mp (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)).symm)).symm
  have hzv : v z = 0 := by
    obtain ⟨u, hu⟩ := hz.isUnit (by decide)
    rw [← hu]
    exact IsDiscreteValuationRing.addVal_eq_zero_of_unit u
  have hp : z ^ 2 + z + 1 = 0 := by
    have h : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz.pow_eq_one]; ring
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))
  have hg : v (1 - z ^ 2) = (r : ℕ∞) := by
    have h : 1 - z ^ 2 = -z ^ 2 * (1 - z) := by
      calc
        _ = -z ^ 2 * (1 - z) + (1 - z ^ 3) := by ring
        _ = _ := by rw [hz.pow_eq_one]; ring
    rw [h, v.map_mul, v.map_neg, v.map_pow, hzv, nsmul_zero, zero_add, hr]
  have hf : x ^ 3 - 1 = (x - 1) * (x - z) * (x - z ^ 2) := by
    calc
      _ = (x - 1) * (x - z) * (x - z ^ 2) +
        (x - 1) * x * (z ^ 2 + z + 1) - (x - 1) * (z ^ 3 - 1) := by ring
      _ = _ := by rw [hp, hz.pow_eq_one]; ring
  change (j : ℕ∞) ≤ v (x ^ 3 - 1) ↔ _
  rw [hf, v.map_mul, v.map_mul]
  by_cases ht : v (x - 1) < (r : ℕ∞)
  · have hb : v (x - z) = v (x - 1) := by
      rw [show x - z = (x - 1) + (1 - z) by ring]
      exact v.map_add_eq_of_lt_left (by rwa [hr])
    have hc : v (x - z ^ 2) = v (x - 1) := by
      rw [show x - z ^ 2 = (x - 1) + (1 - z ^ 2) by ring]
      exact v.map_add_eq_of_lt_left (by rwa [hg])
    rw [hb, hc]
    cases he : v (x - 1) with
    | top => simp [he] at ht
    | coe a =>
      change (j : ℕ∞) ≤ (a : ℕ∞) + a + a ↔
        (((j + 2) / 3 : ℕ) : ℕ∞) ≤ a
      norm_cast
      omega
  · have ha := le_of_not_gt ht
    have hb : (r : ℕ∞) ≤ v (x - z) := by
      rw [show x - z = (x - 1) + (1 - z) by ring]
      exact (le_min ha hr.ge).trans (v.map_add _ _)
    have hc : (r : ℕ∞) ≤ v (x - z ^ 2) := by
      rw [show x - z ^ 2 = (x - 1) + (1 - z ^ 2) by ring]
      exact (le_min ha hg.ge).trans (v.map_add _ _)
    have hjr : (j : ℕ∞) ≤ (r : ℕ∞) + r + r := by
      norm_cast
      dsimp [r, v] at *
      omega
    have hceil : (((j + 2) / 3 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by
      norm_cast
      dsimp [r, v] at *
      omega
    exact iff_of_true (hjr.trans (add_le_add (add_le_add ha hb) hc)) (hceil.trans ha)

theorem cubic_preimage_shallow
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : (valuation K).integer) (hζ : IsPrimitiveRoot ζ 3)
    (j : ℕ) (hj : 1 ≤ j)
    (hshallow : j ≤ 3 * (IsDiscreteValuationRing.addVal
      (valuation K).integer (1 - ζ)).toNat) :
    let O := (valuation K).integer
    let U := fun n : ℕ =>
      (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)).toMonoidHom).ker
    (U j).comap (powMonoidHom 3) = U ((j + 2) / 3) := by
  dsimp only
  ext u
  have hm (n : ℕ) (w : (valuation K).integerˣ) :
      w ∈ (Units.map (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (valuation K).integer ^ n)).toMonoidHom).ker ↔
      (w : (valuation K).integer) - 1 ∈
        IsLocalRing.maximalIdeal (valuation K).integer ^ n := by
    change Units.map _ w = 1 ↔ _
    rw [Units.ext_iff]
    exact Ideal.Quotient.eq
  rw [Subgroup.mem_comap, hm, hm, mem_pow, mem_pow]
  change (j : ℕ∞) ≤ IsDiscreteValuationRing.addVal (valuation K).integer
      ((u : (valuation K).integer) ^ 3 - 1) ↔ _
  exact shallow ζ hζ (u : (valuation K).integer) j hshallow

end DedekindZetaZeroFree.KPCubicUnitIndices.CubicPreimageCosets

end

section
namespace DedekindZetaZeroFree.KPCubicUnitIndices.CubicPreimageCosets

open ValuativeRel
open scoped Valued

set_option backward.isDefEq.respectTransparency false

def logNeg (x : WithZero (Multiplicative ℤ)) : WithTop ℤ := x.recZeroCoe ⊤ (fun a => (-a.toAdd : ℤ))
lemma logNeg_mul (x y : WithZero (Multiplicative ℤ)) : logNeg (x*y) = logNeg x + logNeg y := by
  cases x using WithZero.recZeroCoe <;> cases y using WithZero.recZeroCoe <;> simp [logNeg, ← WithZero.coe_mul]
  push_cast
  ac_rfl
lemma logNeg_anti {x y : WithZero (Multiplicative ℤ)} (h : x ≤ y) : logNeg y ≤ logNeg x := by
  cases x using WithZero.recZeroCoe with
  | zero => simp [logNeg]
  | coe a =>
    cases y using WithZero.recZeroCoe with
    | zero => exact (WithZero.not_coe_le_zero _ h).elim
    | coe b =>
      change (-(b.toAdd) : WithTop ℤ) ≤ (-(a.toAdd) : WithTop ℤ)
      have hh : a.toAdd ≤ b.toAdd := WithZero.coe_le_coe.mp h
      exact_mod_cast (neg_le_neg hh)
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
noncomputable def av : AddValuation K (WithTop ℤ) :=
  let w := (valuation K).map (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
  AddValuation.of (fun x => logNeg (w x)) (by simp [logNeg]) (by simp [logNeg])
    (by intro x y; exact (logNeg_anti (w.map_add x y)).trans' (by
      cases le_total (w x) (w y) with
      | inl h => rw [max_eq_right h, min_eq_right (logNeg_anti h)]
      | inr h => rw [max_eq_left h, min_eq_left (logNeg_anti h)]))
    (by intro x y; rw [map_mul, logNeg_mul])
private lemma av_normalized : ∃ p : K, av K p = 1 := by
  obtain ⟨p, hp⟩ := valuation_surjective ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm (WithZero.exp (-1 : ℤ)))
  refine ⟨p, ?_⟩
  change logNeg ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) ((valuation K) p)) = 1
  rw [hp, OrderMonoidIso.apply_symm_apply]
  change (↑(1 : ℤ) : WithTop ℤ) = 1
  rfl
lemma rings : (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring = (valuation K).integer := by
  apply SetLike.ext
  intro x
  change (0 : WithTop ℤ) ≤ logNeg ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) (valuation K x)) ↔ valuation K x ≤ 1
  have hh := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.le_iff_le (x := valuation K x) (y := 1)
  change ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) (valuation K x) ≤ (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) 1 ↔ _) at hh
  rw [map_one] at hh
  rw [← hh]
  generalize (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) (valuation K x) = z
  cases z using WithZero.recZeroCoe with
  | zero => simp [logNeg]
  | coe a =>
    change (0 : WithTop ℤ) ≤ (-(a.toAdd) : WithTop ℤ) ↔ (a : WithZero (Multiplicative ℤ)) ≤ (↑(1 : Multiplicative ℤ))
    rw [WithZero.coe_le_coe]
    change _ ↔ a.toAdd ≤ 0
    norm_cast
    omega

noncomputable instance av_dvr : IsDiscreteValuationRing (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)) := by
  change IsDiscreteValuationRing (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring
  rw [rings K]
  infer_instance

private lemma depth_identify (a : DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)) :
    (IsDiscreteValuationRing.addVal (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)) a).toNat =
      ((av K (a : K)).untopD 0).toNat := by
  let v := av K
  let O := DedekindZetaZeroFree.CubicUnitBalls.Ring v
  obtain ⟨p, hp⟩ := av_normalized K
  let π : O := ⟨p, by change 0 ≤ v p; rw [hp]; decide⟩
  have hm : IsLocalRing.maximalIdeal O = Ideal.span {π} := by
    ext b
    rw [Valuation.mem_maximalIdeal_iff, Ideal.mem_span_singleton,
      (Valuation.valuationSubring.integers v.toValuation).dvd_iff_le]
    change 0 < v (b : K) ↔ v p ≤ v (b : K)
    rw [hp]
    cases v (b : K) with
    | top => simp
    | coe b => norm_cast
  have hi : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hm
  by_cases ha : a = 0
  · simp [ha, IsDiscreteValuationRing.addVal_zero]
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hi
  rw [hu, IsDiscreteValuationRing.addVal_def' u hi]
  change n = ((v (((u : O) : K) * p ^ n)).untopD 0).toNat
  rw [v.map_mul, v.map_pow, DedekindZetaZeroFree.CubicUnitBalls.unit_valuation_eq_zero,
    hp, zero_add]
  rw [nsmul_one]
  change n = (WithTop.untopD 0 (↑(n : ℤ) : WithTop ℤ)).toNat
  rw [WithTop.untopD_coe, Int.toNat_natCast]

private theorem generic_deep
    (S : Subring K) [IsDiscreteValuationRing S]
    (hS : S = (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring)
    (ζ : S) (hζ : IsPrimitiveRoot ζ 3)
    (j : ℕ) (hdeep : 3 * (IsDiscreteValuationRing.addVal
      S (1 - ζ)).toNat < j) :
    let O := S
    let r := (IsDiscreteValuationRing.addVal O (1 - ζ)).toNat
    let U := fun n : ℕ =>
      (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)).toMonoidHom).ker
    let P := U (j - 2 * r)
    let B := (U j).comap (powMonoidHom 3)
    (B : Set Oˣ) =
        ⋃ ξ ∈ (rootsOfUnity 3 O : Set Oˣ),
          (fun u => ξ * u) '' (P : Set Oˣ) ∧
      (rootsOfUnity 3 O : Set Oˣ).Pairwise
        (fun ξ η => Disjoint
          ((fun u => ξ * u) '' (P : Set Oˣ))
          ((fun u => η * u) '' (P : Set Oˣ))) := by
    subst S
    dsimp only at hζ hdeep ⊢
    let v := av K
    let O := DedekindZetaZeroFree.CubicUnitBalls.Ring v
    let z : Oˣ := (hζ.isUnit (by decide)).unit
    have hz : IsPrimitiveRoot ((z : O) : K) 3 := by
      have hh := hζ.map_of_injective (f := O.subtype) Subtype.val_injective
      change IsPrimitiveRoot (ζ : K) 3 at hh
      simpa only [z, IsUnit.unit_spec] using hh
    haveI : IsDiscreteValuationRing O := inferInstance
    have hd : (IsDiscreteValuationRing.addVal (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring (1 - ζ)).toNat =
        DedekindZetaZeroFree.CubicUnitBalls.rootDepth v z := by
      unfold DedekindZetaZeroFree.CubicUnitBalls.rootDepth
      simp only [z, IsUnit.unit_spec]
      with_unfolding_all exact depth_identify K (1 - ζ)
    have deep : 3 * DedekindZetaZeroFree.CubicUnitBalls.rootDepth v z < j := by
      simpa only [hd] using hdeep
    have roots : (rootsOfUnity 3 (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring : Set Oˣ) = DedekindZetaZeroFree.CubicUnitBalls.cubeRoots v z := by
      have hzu : IsPrimitiveRoot z 3 := by
        simpa only [z] using hζ.isUnit_unit (by decide)
      ext ξ
      constructor
      · intro hξ
        obtain ⟨i, hi, he⟩ := hzu.eq_pow_of_mem_rootsOfUnity hξ
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [← he, DedekindZetaZeroFree.CubicUnitBalls.cubeRoots]
      · intro hξ
        simp only [DedekindZetaZeroFree.CubicUnitBalls.cubeRoots, Set.mem_insert_iff, Set.mem_singleton_iff] at hξ
        rcases hξ with rfl | rfl | rfl
        · exact (rootsOfUnity 3 _).one_mem
        · exact hzu.mem_rootsOfUnity
        · exact (rootsOfUnity 3 _).pow_mem hzu.mem_rootsOfUnity 2
    have ker (n : ℕ) (hn : n ≠ 0) :
        ((Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring ^ n)).toMonoidHom).ker : Set Oˣ) =
          DedekindZetaZeroFree.CubicUnitBalls.principalUnits v n := by
      ext u
      rw [DedekindZetaZeroFree.CubicUnitBalls.principalUnits, if_neg hn]
      change Units.map _ u = 1 ↔ _
      rw [Units.ext_iff]
      change Ideal.Quotient.mk _ (u : O) = 1 ↔ _
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      with_unfolding_all rfl
    rw [hd]
    rw [roots, ker (j - 2 * DedekindZetaZeroFree.CubicUnitBalls.rootDepth v z) (by omega)]
    have kb : ((Subgroup.comap (powMonoidHom 3) (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring ^ j)).toMonoidHom).ker : Subgroup Oˣ) : Set Oˣ) = DedekindZetaZeroFree.CubicUnitBalls.cubicPreimage v j := by
      ext u
      change u ^ 3 ∈ ((Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (DedekindZetaZeroFree.CubicUnitBalls.Ring (av K)).toSubring ^ j)).toMonoidHom).ker : Set Oˣ) ↔ _
      rw [ker j (by omega)]
      rfl
    rw [kb]
    exact ⟨DedekindZetaZeroFree.CubicUnitBalls.cubicPreimage_deep v (av_normalized K) z hz j (by omega) deep,
      DedekindZetaZeroFree.CubicUnitBalls.rootCosets_pairwise_disjoint v (av_normalized K) z hz j (by omega) deep⟩

theorem cubic_preimage_deep_cosets
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : (valuation K).integer) (hζ : IsPrimitiveRoot ζ 3)
    (j : ℕ) (hdeep : 3 * (IsDiscreteValuationRing.addVal
      (valuation K).integer (1 - ζ)).toNat < j) :
    let O := (valuation K).integer
    let r := (IsDiscreteValuationRing.addVal O (1 - ζ)).toNat
    let U := fun n : ℕ =>
      (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)).toMonoidHom).ker
    let P := U (j - 2 * r)
    let B := (U j).comap (powMonoidHom 3)
    (B : Set Oˣ) =
        ⋃ ξ ∈ (rootsOfUnity 3 O : Set Oˣ),
          (fun u => ξ * u) '' (P : Set Oˣ) ∧
      (rootsOfUnity 3 O : Set Oˣ).Pairwise
        (fun ξ η => Disjoint
          ((fun u => ξ * u) '' (P : Set Oˣ))
          ((fun u => η * u) '' (P : Set Oˣ))) := by
  exact generic_deep K (valuation K).integer (rings K).symm ζ hζ j hdeep

end DedekindZetaZeroFree.KPCubicUnitIndices.CubicPreimageCosets

end

section
namespace DedekindZetaZeroFree.KPCubicUnitIndices.CubicPreimageCosets

theorem relIndex_of_disjoint_cosets
    {G : Type*} [Group G] (P B : Subgroup G) (S : Set G) [Finite S]
    (hunion : (B : Set G) = ⋃ ξ ∈ S, (fun u => ξ * u) '' (P : Set G))
    (hdisjoint : S.Pairwise (fun ξ η => Disjoint
      ((fun u => ξ * u) '' (P : Set G))
      ((fun u => η * u) '' (P : Set G)))) :
    P.relIndex B = Nat.card S := by
  classical
  have hmem (ξ : S) : (ξ : G) ∈ B := by
    change (ξ : G) ∈ (B : Set G)
    rw [hunion]
    exact Set.mem_iUnion.mpr ⟨ξ, Set.mem_iUnion.mpr ⟨ξ.property,
      ⟨1, P.one_mem, mul_one _⟩⟩⟩
  let f : S → B ⧸ P.subgroupOf B := fun ξ =>
    QuotientGroup.mk ⟨ξ, hmem ξ⟩
  have hf : Function.Bijective f := by
    constructor
    · intro ξ η heq
      have hrel : (ξ : G)⁻¹ * (η : G) ∈ P := by
        have := QuotientGroup.eq.mp heq
        exact this
      by_contra hne
      have hd := hdisjoint ξ.property η.property (fun h => hne (Subtype.ext h))
      have hη : (η : G) ∈ (fun u => (ξ : G) * u) '' (P : Set G) :=
        ⟨(ξ : G)⁻¹ * (η : G), hrel, mul_inv_cancel_left _ _⟩
      exact Set.disjoint_left.mp hd hη ⟨1, P.one_mem, mul_one _⟩
    · intro q
      refine Quotient.inductionOn q ?_
      intro x
      have hx : (x : G) ∈ ⋃ ξ ∈ S, (fun u => ξ * u) '' (P : Set G) := by
        rw [← hunion]
        exact x.property
      rcases Set.mem_iUnion.mp hx with ⟨ξ, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hξ, u, hu, hxu⟩
      refine ⟨⟨ξ, hξ⟩, QuotientGroup.eq.mpr ?_⟩
      change ξ⁻¹ * (x : G) ∈ P
      rw [← hxu, inv_mul_cancel_left]
      exact hu
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

end DedekindZetaZeroFree.KPCubicUnitIndices.CubicPreimageCosets

end

section
namespace DedekindZetaZeroFree
namespace KPCubicUnitIndices
noncomputable section
open ValuativeRel
open scoped Valued

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

abbrev Integers := (valuation K).integer

def principalUnits (j : ℕ) : Subgroup (Integers K)ˣ :=
  (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Integers K) ^ j)).toMonoidHom).ker

def cubeUnits : Subgroup (Integers K)ˣ := (powMonoidHom 3).range

def truncatedIndex (j : ℕ) : ℕ :=
  (cubeUnits K ⊔ principalUnits K j).index

def residueCard : ℕ := Nat.card (IsLocalRing.ResidueField (Integers K))

def rootDepth (ζ : Integers K) : ℕ :=
  (IsDiscreteValuationRing.addVal (Integers K) (1 - ζ)).toNat

@[simp] theorem principalUnits_zero : principalUnits K 0 = ⊤ := by
  ext u
  simp only [principalUnits, MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
  apply Units.ext
  change Ideal.Quotient.mk _ (u : Integers K) = Ideal.Quotient.mk _ 1
  apply Ideal.Quotient.eq.mpr
  simp

@[simp] theorem truncatedIndex_zero : truncatedIndex K 0 = 1 := by
  simp [truncatedIndex]

theorem two_le_residueCard : 2 ≤ residueCard K := by
  classical
  let R := IsLocalRing.ResidueField (Integers K)
  haveI : Finite R := inferInstance
  letI : Fintype R := Fintype.ofFinite R
  have h := Fintype.one_lt_card (α := R)
  simpa [R, residueCard, Nat.card_eq_fintype_card, Nat.add_one_le_iff] using h

theorem mem_principalUnits (j : ℕ) (u : (Integers K)ˣ) :
    u ∈ principalUnits K j ↔
      (u : Integers K) - 1 ∈ IsLocalRing.maximalIdeal (Integers K) ^ j := by
  change Units.map _ u = 1 ↔ _
  rw [Units.ext_iff]
  exact Ideal.Quotient.eq

theorem principalUnits_antitone (a b : ℕ) (hab : a ≤ b) :
    principalUnits K b ≤ principalUnits K a := by
  intro u hu
  rw [mem_principalUnits] at hu ⊢
  exact Ideal.pow_le_pow_right hab hu

instance principalUnits_finiteIndex (j : ℕ) : (principalUnits K j).FiniteIndex := by
  unfold principalUnits
  infer_instance

theorem truncatedIndex_eq_preimage_relIndex (j : ℕ) :
    truncatedIndex K j =
      (principalUnits K j).relIndex ((principalUnits K j).comap (powMonoidHom 3)) := by
  let P := principalUnits K j
  let f : (Integers K)ˣ →* (Integers K)ˣ := powMonoidHom 3
  have hPB : P ≤ P.comap f := by
    intro u hu
    exact P.pow_mem hu 3
  haveI : (P.comap f).FiniteIndex := Subgroup.finiteIndex_of_le hPB
  have hB : (P.comap f).index = P.relIndex (f.range ⊔ P) := by
    rw [Subgroup.index_comap, Subgroup.relIndex_sup_right]
  have h1 := Subgroup.relIndex_mul_index hPB
  have h2 := Subgroup.relIndex_mul_index (show P ≤ f.range ⊔ P from le_sup_right)
  change (f.range ⊔ P).index = P.relIndex (P.comap f)
  apply mul_left_cancel₀
    (show (P.comap f).index ≠ 0 from Subgroup.index_ne_zero_of_finite)
  calc
    (P.comap f).index * (f.range ⊔ P).index = P.index := by rw [hB, h2]
    _ = (P.comap f).index * P.relIndex (P.comap f) := by rw [← h1, Nat.mul_comm]

def principalUnits_reductionEquivIdeal (a b : ℕ) (ha : 1 ≤ a) :
    ((principalUnits K a).map
      (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Integers K) ^ b)).toMonoidHom)) ≃
    (IsLocalRing.maximalIdeal (Integers K) ^ a).map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Integers K) ^ b)) := by
  let p := IsLocalRing.maximalIdeal (Integers K)
  let f := Ideal.Quotient.mk (p ^ b)
  let uf := Units.map f.toMonoidHom
  let P := (principalUnits K a).map uf
  let A := (p ^ a).map f
  have hmap (u : P) : ((u.val : (Integers K ⧸ p ^ b)ˣ) : Integers K ⧸ p ^ b) - 1 ∈ A := by
    obtain ⟨v, hv, hvu⟩ := u.property
    rw [← hvu]
    change f (v : Integers K) - 1 ∈ A
    rw [← map_one f, ← map_sub]
    exact Ideal.mem_map_of_mem f ((mem_principalUnits K a v).mp hv)
  refine Equiv.ofBijective (fun u : P => (⟨_, hmap u⟩ : A)) ⟨?_, ?_⟩
  · intro u v huv
    apply Subtype.ext
    apply Units.ext
    exact sub_left_injective (congrArg Subtype.val huv)
  · intro x
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mp x.property
    have hyp : y ∈ p := by simpa only [pow_one] using Ideal.pow_le_pow_right ha hy
    have hu : IsUnit (1 + y) := by
      apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
      apply (IsLocalRing.mem_maximalIdeal _).mp
      convert p.neg_mem hyp using 1 <;> ring
    let u := hu.unit
    have hua : u ∈ principalUnits K a := by
      rw [mem_principalUnits, hu.unit_spec]
      simpa using hy
    refine ⟨⟨uf u, Subgroup.mem_map.mpr ⟨u, hua, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change f (u : Integers K) - 1 = x.val
    rw [hu.unit_spec, map_add, map_one, add_sub_cancel_left, hyx]

theorem principalUnits_relIndex_eq_addIndex (a b : ℕ) (ha : 1 ≤ a) :
    (principalUnits K b).relIndex (principalUnits K a) =
      (IsLocalRing.maximalIdeal (Integers K) ^ b).toAddSubgroup.relIndex
        (IsLocalRing.maximalIdeal (Integers K) ^ a).toAddSubgroup := by
  unfold principalUnits
  rw [Subgroup.relIndex_ker]
  change Nat.card ((principalUnits K a).map (Units.map
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Integers K) ^ b)).toMonoidHom)) = _
  rw [Nat.card_congr (principalUnits_reductionEquivIdeal K a b ha)]
  let p := IsLocalRing.maximalIdeal (Integers K)
  let f := Ideal.Quotient.mk (p ^ b)
  have hker : f.toAddMonoidHom.ker = (p ^ b).toAddSubgroup := by
    ext x
    exact (Ideal.Quotient.eq_zero_iff_mem)
  rw [← hker, AddSubgroup.relIndex_ker]
  congr 1
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mp h
    exact ⟨y, hy, hyx⟩
  · rintro ⟨y, hy, hyx⟩
    exact (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mpr ⟨y, hy, hyx⟩

theorem principalUnits_relIndex (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (principalUnits K b).relIndex (principalUnits K a) = residueCard K ^ (b - a) := by
  rw [principalUnits_relIndex_eq_addIndex K a b ha]
  let p := IsLocalRing.maximalIdeal (Integers K)
  have hn : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hp : (p : Submodule (Integers K) (Integers K)).cardQuot = residueCard K := by
    rfl
  have hpow (n : ℕ) : (p ^ n).toAddSubgroup.index = residueCard K ^ n := by
    change (p ^ n : Submodule (Integers K) (Integers K)).cardQuot = _
    rw [cardQuot_pow_of_prime hn, hp]
  have hdiv := AddSubgroup.relIndex_mul_index
    (show (p ^ b).toAddSubgroup ≤ (p ^ a).toAddSubgroup from Ideal.pow_le_pow_right hab)
  rw [hpow, hpow] at hdiv
  apply mul_right_cancel₀ (show residueCard K ^ a ≠ 0 from pow_ne_zero _ (by
    have := two_le_residueCard K
    omega))
  rw [hdiv, ← pow_add, Nat.sub_add_cancel hab]

end
end KPCubicUnitIndices

open KPCubicUnitIndices

theorem kp_cubic_unit_truncated_indices
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : Integers K) (hζ : IsPrimitiveRoot ζ 3) :
    let q := residueCard K
    let r := rootDepth K ζ
    2 ≤ q ∧ truncatedIndex K 0 = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 * r → truncatedIndex K j = q ^ (j - (j + 2) / 3)) ∧
      (∀ j : ℕ, 3 * r < j → truncatedIndex K j = 3 * q ^ (2 * r)) := by
  refine ⟨two_le_residueCard K, truncatedIndex_zero K, ?_, ?_⟩
  · intro j hj hshallow
    have hpre : (principalUnits K j).comap (powMonoidHom 3) =
        principalUnits K ((j + 2) / 3) :=
      CubicPreimageCosets.cubic_preimage_shallow K ζ hζ j hj hshallow
    rw [truncatedIndex_eq_preimage_relIndex, hpre]
    exact principalUnits_relIndex K ((j + 2) / 3) j (by omega) (by omega)
  · intro j hdeep
    let a := j - 2 * rootDepth K ζ
    let P := principalUnits K a
    let B := (principalUnits K j).comap (powMonoidHom 3)
    have hcosets :
        (B : Set (Integers K)ˣ) =
          ⋃ ξ ∈ (rootsOfUnity 3 (Integers K) : Set (Integers K)ˣ),
            (fun u => ξ * u) '' (P : Set (Integers K)ˣ) ∧
        (rootsOfUnity 3 (Integers K) : Set (Integers K)ˣ).Pairwise
          (fun ξ η => Disjoint
            ((fun u => ξ * u) '' (P : Set (Integers K)ˣ))
            ((fun u => η * u) '' (P : Set (Integers K)ˣ))) :=
      CubicPreimageCosets.cubic_preimage_deep_cosets K ζ hζ j hdeep
    have hPB : P ≤ B := by
      intro u hu
      change u ∈ (B : Set (Integers K)ˣ)
      rw [hcosets.1]
      exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr
        ⟨(rootsOfUnity 3 (Integers K)).one_mem, ⟨u, hu, one_mul u⟩⟩⟩
    have hcard : Nat.card (rootsOfUnity 3 (Integers K)) = 3 := hζ.card_rootsOfUnity
    haveI : Finite (rootsOfUnity 3 (Integers K)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
    have hindex : P.relIndex B = 3 := by
      rw [CubicPreimageCosets.relIndex_of_disjoint_cosets P B
        (rootsOfUnity 3 (Integers K) : Set (Integers K)ˣ) hcosets.1 hcosets.2]
      exact hcard
    have hjP : principalUnits K j ≤ P := principalUnits_antitone K a j (by dsimp [a]; omega)
    rw [truncatedIndex_eq_preimage_relIndex]
    change (principalUnits K j).relIndex B = _
    rw [← Subgroup.relIndex_mul_relIndex (principalUnits K j) P B hjP hPB,
      hindex, principalUnits_relIndex K a j (by dsimp [a]; omega) (by dsimp [a]; omega)]
    have hexp : j - a = 2 * rootDepth K ζ := by dsimp [a]; omega
    rw [hexp, Nat.mul_comm]

theorem kp_cubic_unit_truncated_indices_stable
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : Integers K) (hζ : IsPrimitiveRoot ζ 3) :
    ∀ j : ℕ, 3 * rootDepth K ζ + 1 ≤ j →
      truncatedIndex K j = truncatedIndex K (3 * rootDepth K ζ + 1) := by
  intro j hj
  have h := (kp_cubic_unit_truncated_indices K ζ hζ).2.2.2
  rw [h j (by omega), h (3 * rootDepth K ζ + 1) (by omega)]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.MultiplicativeCubeIndex
section






namespace DedekindZetaZeroFree.KPCubicHaarTransport
open KPCubicUnitIndices ValuativeRel
open scoped ValuativeRel
noncomputable section
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
def exponent : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (WithZero.log
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x)))
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [Units.val_mul, map_mul]
    exact WithZero.log_mul (by simp) (by simp)

private lemma exponent_eq_one_iff (x : Kˣ) :
    exponent K x = 1 ↔ valuation K (x : K) = 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  change Multiplicative.ofAdd (WithZero.log (e (valuation K (x : K)))) = 1 ↔ _
  constructor
  · intro h
    have hlog : WithZero.log (e (valuation K (x : K))) = 0 :=
      congrArg Multiplicative.toAdd h
    have he : e (valuation K (x : K)) = 1 := by
      rw [← WithZero.exp_log (show e (valuation K (x : K)) ≠ 0 by simp [e]), hlog]
      exact WithZero.exp_zero
    exact e.injective (by simpa using he)
  · intro h
    simp [h]

private lemma exists_exponent_one : ∃ π : Kˣ, exponent K π = Multiplicative.ofAdd 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (e.symm (WithZero.exp (1 : ℤ)))
  have hx0 : x ≠ 0 := by
    intro h
    have := congrArg e hx
    simp [h, e] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  change Multiplicative.ofAdd (WithZero.log (e (valuation K x))) = _
  rw [hx, e.apply_symm_apply, WithZero.log_exp]

def unitMap : (Integers K)ˣ →* Kˣ :=
  Units.map (valuation K).integer.subtype.toMonoidHom

private lemma exponent_unitMap (u : (Integers K)ˣ) :
    exponent K (unitMap K u) = 1 := by
  apply (exponent_eq_one_iff K _).mpr
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation K))).mp u.isUnit

private lemma unitMap_injective : Function.Injective (unitMap K) := by
  intro u v h
  apply Units.ext
  apply Subtype.ext
  exact congrArg Units.val h

private lemma exists_unitMap (x : Kˣ) (hx : exponent K x = 1) :
    ∃ u : (Integers K)ˣ, unitMap K u = x := by
  have hv := (exponent_eq_one_iff K x).mp hx
  let y : Integers K := ⟨(x : K), hv.le⟩
  have hy : IsUnit y :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mpr hv
  obtain ⟨u, hu⟩ := hy
  refine ⟨u, ?_⟩
  apply Units.ext
  exact congrArg Subtype.val hu

def splitMap (π : Kˣ) : Multiplicative ℤ × (Integers K)ˣ →* Kˣ where
  toFun p := π ^ p.1.toAdd * unitMap K p.2
  map_one' := by simp
  map_mul' p q := by
    dsimp
    rw [zpow_add, map_mul]
    ac_rfl

private lemma splitMap_bijective (π : Kˣ) (hπ : exponent K π = Multiplicative.ofAdd 1) :
    Function.Bijective (splitMap K π) := by
  have hν (p : Multiplicative ℤ × (Integers K)ˣ) :
      exponent K (splitMap K π p) = p.1 := by
    change exponent K (π ^ p.1.toAdd * unitMap K p.2) = _
    rw [map_mul, map_zpow, hπ, exponent_unitMap, mul_one]
    apply Multiplicative.toAdd.injective
    change p.1.toAdd * 1 = p.1.toAdd
    simp
  constructor
  · intro p q hpq
    have h1 : p.1 = q.1 := by simpa only [hν] using congrArg (exponent K) hpq
    apply Prod.ext h1
    apply unitMap_injective K
    apply mul_left_cancel (a := π ^ p.1.toAdd)
    simpa only [splitMap, MonoidHom.coe_mk, OneHom.coe_mk, h1] using hpq
  · intro x
    let n := exponent K x
    have hx : exponent K (π ^ (-n.toAdd) * x) = 1 := by
      rw [map_mul, map_zpow, hπ]
      change (Multiplicative.ofAdd 1) ^ (-n.toAdd) * n = 1
      change Multiplicative.ofAdd (-n.toAdd * 1 + n.toAdd) = 1
      simp
    obtain ⟨u, hu⟩ := exists_unitMap K _ hx
    refine ⟨(n, u), ?_⟩
    change π ^ n.toAdd * unitMap K u = x
    rw [hu, ← mul_assoc, ← zpow_add]
    simp
private lemma exponent_cube_index :
    (powMonoidHom (α := Multiplicative ℤ) 3).range.index = 3 := by
  have hr : (powMonoidHom (α := Multiplicative ℤ) 3).range =
      (AddSubgroup.zmultiples (3 : ℤ)).toSubgroup := by
    ext x
    change (∃ y : Multiplicative ℤ, y ^ 3 = x) ↔
      x.toAdd ∈ AddSubgroup.zmultiples (3 : ℤ)
    rw [Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      change (3 : ℤ) ∣ 3 * y.toAdd
      exact dvd_mul_right _ _
    · rintro ⟨n, hn⟩
      refine ⟨Multiplicative.ofAdd n, ?_⟩
      apply Multiplicative.toAdd.injective
      exact hn.symm
  rw [hr, AddSubgroup.index_toSubgroup, Int.index_zmultiples]
  rfl

theorem field_cube_index
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    (powMonoidHom (α := Kˣ) 3).range.index = 3 * (cubeUnits K).index := by
  obtain ⟨π, hπ⟩ := exists_exponent_one K
  let f := splitMap K π
  have hf : Function.Bijective f := splitMap_bijective K π hπ
  have hr : (powMonoidHom (α := Kˣ) 3).range =
      ((powMonoidHom (α := Multiplicative ℤ × (Integers K)ˣ) 3).range).map f := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨p, rfl⟩ := hf.2 y
      exact ⟨p ^ 3, ⟨p, rfl⟩, map_pow f p 3⟩
    · rintro ⟨y, ⟨p, rfl⟩, rfl⟩
      exact ⟨f p, (map_pow f p 3).symm⟩
  have hp : powMonoidHom (α := Multiplicative ℤ × (Integers K)ˣ) 3 =
      (powMonoidHom (α := Multiplicative ℤ) 3).prodMap
        (powMonoidHom (α := (Integers K)ˣ) 3) := by
    ext p <;> rfl
  rw [hr, Subgroup.index_map_of_bijective hf, hp, MonoidHom.range_prodMap,
    Subgroup.index_prod, exponent_cube_index]
  rfl
end
end DedekindZetaZeroFree.KPCubicHaarTransport

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalFieldMultiplicativeMeasure
section






namespace DedekindZetaZeroFree.KPCubicHaarTransport
noncomputable section
open MeasureTheory ValuativeRel

def abs (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℝ := by
  classical
  exact if x = 0 then 0 else
    (KPCubicUnitIndices.residueCard K : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x))

def haar (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) : Measure Kˣ :=
  Measure.comap (fun x : Kˣ => (x : K))
    (dx.withDensity (fun x => ENNReal.ofReal ((abs K x)⁻¹)))

end
end DedekindZetaZeroFree.KPCubicHaarTransport

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.UnitCubeIndex
section







namespace DedekindZetaZeroFree.KPCubicHaarTransport
noncomputable section
open KPCubicUnitIndices ValuativeRel

open Polynomial in
private theorem cube_near_one (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (c : Integers K) (hc : c ∈ IsLocalRing.maximalIdeal (Integers K)) :
    ∃ t : (Integers K)ˣ, (t : Integers K)^3 = 1 + 9*c := by
  let O := Integers K
  let p := IsLocalRing.maximalIdeal O
  letI : HenselianRing O p := (LocalFieldTheory.localCompleteDVF K).henselianRing
  let P : O[X] := Polynomial.X^3 - Polynomial.X^2 - Polynomial.C (3*c)*Polynomial.X - Polynomial.C (3*c^2)
  have hm : P.Monic := by
    have hP : P = Polynomial.X^3 - (Polynomial.X^2 + Polynomial.C (3*c)*Polynomial.X + Polynomial.C (3*c^2)) := by dsimp [P]; ring
    rw [hP]
    apply Polynomial.monic_X_pow_sub
    compute_degree
    norm_num
  have he : P.eval 1 ∈ p := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul, one_pow, mul_one, sub_self]
    exact p.sub_mem (p.sub_mem (Ideal.zero_mem _) (p.mul_mem_left 3 hc))
      (p.mul_mem_left 3 (by simpa [pow_two] using p.mul_mem_left c hc))
  have hd : IsUnit ((Ideal.Quotient.mk p) (P.derivative.eval 1)) := by
    have h : (Ideal.Quotient.mk p) (P.derivative.eval 1) = 1 := by
      simp [P, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_mul, show (Ideal.Quotient.mk p) c = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hc]
      norm_num [map_ofNat]
    rw [h]
    exact isUnit_one
  obtain ⟨w, hw, hwp⟩ := HenselianRing.is_henselian P hm 1 he hd
  have hwunit : IsUnit w := by
    have hnone : ¬w ∈ p := by
      intro h
      have hone := p.sub_mem h hwp
      simp only [sub_sub_cancel] at hone
      exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr hone)
    simpa [p, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hnone
  have hwf : w^3-w^2-3*c*w-3*c^2 = 0 := by
    simpa [Polynomial.IsRoot, P] using hw
  let t : O := 1 + 3*c*↑(hwunit.unit⁻¹)
  have ht : t^3 = 1+9*c := by
    apply Subtype.val_injective
    have hwn : (w : K) ≠ 0 := by
      have hh := (Valuation.integer.integers (valuation K)).one_of_isUnit hwunit
      change valuation K (w : K) = 1 at hh
      intro hz
      simp [hz] at hh
    have hwi : ((↑(hwunit.unit⁻¹) : O) : K) = (w : K)⁻¹ := by
      have hmul : (w : K) * ((↑(hwunit.unit⁻¹) : O) : K) = 1 := by
        have hO : (hwunit.unit : O) * (↑(hwunit.unit⁻¹) : O) = 1 := by simp
        simpa only [Subring.coe_mul, Subring.coe_one, hwunit.unit_spec] using
          congrArg (fun x : O => (x : K)) hO
      have := congrArg (fun x : K => (w : K)⁻¹*x) hmul
      simpa [hwn, ← mul_assoc] using this
    have hwfK := congrArg (fun x : O => (x : K)) hwf
    change (1 + 3*(c : K)*((↑(hwunit.unit⁻¹) : O) : K))^3 = 1+9*(c : K)
    rw [hwi]
    field_simp [hwn]
    change (O.subtype (w ^ 3 - w ^ 2 - 3*c*w - 3*c^2)) = O.subtype 0 at hwfK
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at hwfK
    change (w : K)^3 - (w : K)^2 - 3*(c : K)*(w : K) - 3*(c : K)^2 = 0 at hwfK
    linear_combination -9*(c : K)*hwfK
  have htu : IsUnit t := by
    have hnone : ¬t ∈ p := by
      intro htm
      have hdiff : t - 1 ∈ p := by
        dsimp [t]; simpa using p.mul_mem_right ↑(hwunit.unit⁻¹) (p.mul_mem_left 3 hc)
      have hone := p.sub_mem htm hdiff
      simp only [sub_sub_cancel] at hone
      exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr hone)
    simpa [p, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hnone
  exact ⟨htu.unit, by rwa [htu.unit_spec]⟩

private theorem deep_units_cubes (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    ∃ m : ℕ, principalUnits K m ≤ cubeUnits K := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Integers K)
  have h9 : Ideal.span ({(9 : Integers K)} : Set (Integers K)) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact by norm_num
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h9 hπ
  have hp : IsLocalRing.maximalIdeal (Integers K) ^ n = Ideal.span {(9 : Integers K)} := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]
  refine ⟨n+1, ?_⟩
  intro u hu
  rw [mem_principalUnits] at hu
  rw [pow_succ, hp] at hu
  obtain ⟨c, hc, hcx⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨t, ht⟩ := cube_near_one K c hc
  change ∃ t : (Integers K)ˣ, t^3 = u
  refine ⟨t, ?_⟩
  apply Units.ext
  change (t : Integers K)^3 = (u : Integers K)
  rw [ht, hcx]
  ring

private theorem log_integer (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (a : Integers K) (ha : a ≠ 0) :
    WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (a : K))) = -((IsDiscreteValuationRing.addVal (Integers K) a).toNat : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨p, hp⟩ := valuation_surjective (e.symm (WithZero.exp (-1 : ℤ)))
  have hep : e (valuation K p) = WithZero.exp (-1 : ℤ) := by rw [hp, e.apply_symm_apply]
  have hpint : valuation K p ≤ 1 := by
    apply (map_le_map_iff e).mp
    rw [map_one, hep]
    change WithZero.exp (-1 : ℤ) ≤ WithZero.exp 0
    exact WithZero.exp_le_exp.mpr (by omega)
  let π : Integers K := ⟨p, hpint⟩
  have hm : IsLocalRing.maximalIdeal (Integers K) = Ideal.span {π} := by
    ext b
    change b ∈ IsLocalRing.maximalIdeal (valuation K).integer ↔ b ∈ Ideal.span {π}
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one,
      Ideal.mem_span_singleton, (Valuation.integer.integers (valuation K)).dvd_iff_le]
    change valuation K (b : K) ≠ 1 ↔ valuation K p ≥ valuation K (b : K)
    rw [ne_iff_lt_iff_le.mpr (show valuation K (b : K) ≤ 1 from b.property)]
    rw [← (map_lt_map_iff e (a := valuation K (b : K)) (b := 1))]
    change _ ↔ valuation K (b : K) ≤ valuation K p
    rw [← (map_le_map_iff e (a := valuation K (b : K)) (b := valuation K p)), map_one, hep]
    generalize e (valuation K (b : K)) = z
    cases z using WithZero.recZeroCoe with
    | zero => simp
    | coe z =>
      change (z : WithZero (Multiplicative ℤ)) < ↑(1 : Multiplicative ℤ) ↔
        (z : WithZero (Multiplicative ℤ)) ≤ ↑(Multiplicative.ofAdd (-1 : ℤ))
      rw [WithZero.coe_lt_coe, WithZero.coe_le_coe]
      change z.toAdd < 0 ↔ z.toAdd ≤ -1
      omega
  have hi : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hm
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hi
  rw [hu, IsDiscreteValuationRing.addVal_def' u hi]
  simp only [ENat.toNat_coe]
  have hvu : valuation K ((u : Integers K) : K) = 1 :=
    (Valuation.integer.integers (valuation K)).one_of_isUnit u.isUnit
  change WithZero.log (e (valuation K
    (((u : Integers K) : K) * p^n))) = -(n : ℤ)
  rw [map_mul, map_pow, hvu, map_mul, map_pow, map_one, one_mul, hep]
  rw [← WithZero.exp_nsmul, WithZero.log_exp]
  simp [nsmul_eq_mul]

private theorem depth_three (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : Integers K) (hζ : IsPrimitiveRoot ζ 3) :
    (IsDiscreteValuationRing.addVal (Integers K) (3 : Integers K)).toNat = 2 * rootDepth K ζ := by
  let v := IsDiscreteValuationRing.addVal (Integers K)
  have hvz : v ζ = 0 := by
    obtain ⟨u, hu⟩ := hζ.isUnit (by decide)
    rw [← hu]
    exact IsDiscreteValuationRing.addVal_eq_zero_of_unit u
  have hpoly : ζ^2 + ζ + 1 = 0 := by
    have h : (ζ-1)*(ζ^2+ζ+1) = 0 := by
      calc
        _ = ζ^3 - 1 := by ring
        _ = 0 := by rw [hζ.pow_eq_one]; ring
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  have hsecond : v (1-ζ^2) = v (1-ζ) := by
    have h : 1-ζ^2 = -ζ^2*(1-ζ) := by
      calc
        _ = -ζ^2*(1-ζ)+(1-ζ^3) := by ring
        _ = _ := by rw [hζ.pow_eq_one]; ring
    rw [h, v.map_mul, v.map_neg, v.map_pow, hvz, nsmul_zero, zero_add]
  have hprod : (1-ζ)*(1-ζ^2) = 3 := by
    calc
      _ = (ζ^3-1)-(ζ^2+ζ+1)+3 := by ring
      _ = _ := by rw [hζ.pow_eq_one, hpoly]; ring
  change (v 3).toNat = _
  have hfinite : v (1-ζ) ≠ ⊤ := by
    exact fun h => hζ.ne_one (by decide)
      (sub_eq_zero.mp (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)).symm
  rw [← hprod, v.map_mul, hsecond, ENat.toNat_add hfinite hfinite]
  change _ = 2 * (v (1-ζ)).toNat
  omega

theorem unit_cube_index
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : Integers K) (hζ : IsPrimitiveRoot ζ 3) :
    ((cubeUnits K).index : ℝ) = 3 / abs K (3 : K) := by
  obtain ⟨m, hm⟩ := deep_units_cubes K
  let j := max m (3 * rootDepth K ζ + 1)
  have hj : principalUnits K j ≤ cubeUnits K :=
    (principalUnits_antitone K m j (le_max_left _ _)).trans hm
  have hind : (cubeUnits K).index = 3 * residueCard K ^ (2 * rootDepth K ζ) := by
    have h := (kp_cubic_unit_truncated_indices K ζ hζ).2.2.2 j
      (by dsimp [j]; omega)
    simpa only [truncatedIndex, sup_eq_left.mpr hj] using h
  have h3 : abs K (3 : K) = (residueCard K : ℝ) ^ (-((2 * rootDepth K ζ : ℕ) : ℤ)) := by
    have hne : (3 : K) ≠ 0 := by norm_num
    have hO : (3 : Integers K) ≠ 0 := by norm_num
    simp only [abs, if_neg hne]
    rw [show (3 : K) = ((3 : Integers K) : K) from rfl,
      log_integer K (3 : Integers K) hO, depth_three K ζ hζ]
  rw [hind, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, h3, zpow_neg, zpow_natCast,
    div_inv_eq_mul]

end
end DedekindZetaZeroFree.KPCubicHaarTransport

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.PowerDefectProduct
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem prod_finitePlaceNthPowerDefect (A : SArithmeticData F)
    (n : ℕ) (hn : n = 2 ∨ n = 3) :
    (∏ v : ↥A.Sf,
      GlobalClassFieldTheory.ClassFieldAxiom.finitePlaceNthPowerDefect
        (K := F) ⟨n, by omega⟩ v.val) = n ^ Module.finrank ℚ F := by
  apply GlobalClassFieldTheory.ClassFieldAxiom.prod_finitePlaceNthPowerDefect
  intro v hv
  apply A.above_six v
  have hmem : (n : 𝓞 F) ∈ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hv)
  rcases hn with rfl | rfl
  · convert v.asIdeal.mul_mem_left (3 : 𝓞 F) hmem using 1 <;> norm_num
  · convert v.asIdeal.mul_mem_left (2 : 𝓞 F) hmem using 1 <;> norm_num

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ProductPowerClassRank
section







open scoped NumberField Classical
open NumberField

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section
set_option maxHeartbeats 2000000

abbrev Vn (F : Type) [Field F] [NumberField F] (A : SArithmeticData F) (n : ℕ) :=
  (v : A.Place) → PowerQuotient (A.Completion v)ˣ n

instance instVnModule (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (n : ℕ) : Module (ZMod n) (Additive (Vn F A n)) :=
  (AddEquiv.piAdditive (fun v : A.Place => PowerQuotient (A.Completion v)ˣ n)).module
    (ZMod n)

private theorem Vn_finite_aux (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Finite (Vn F A n) := by
  haveI (v : A.Place) : Finite (PowerQuotient (A.Completion v)ˣ n) := by
    cases v with
    | inl w =>
      haveI := A.infinite_power_quotient_subsingleton w n
        (by rcases hn with h | h <;> simp [IsLocalRootOrder, h])
      infer_instance
    | inr v =>
      exact A.finite_power_class_finite ⟨n, by omega⟩ hn v.val v.property
  infer_instance

private theorem Vn_card_aux (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Nat.card (Vn F A n) = n ^ (2 * A.Sf.card + Module.finrank ℚ F) := by
  have hi (w : InfinitePlace F) : Nat.card (PowerQuotient w.Completionˣ n) = 1 := by
    haveI := A.infinite_power_quotient_subsingleton w n
      (by rcases hn with h | h <;> simp [IsLocalRootOrder, h])
    simp
  have hf (v : ↥A.Sf) : Nat.card (PowerQuotient (v.val.adicCompletion F)ˣ n) =
      n * (n * GlobalClassFieldTheory.ClassFieldAxiom.finitePlaceNthPowerDefect
        (K := F) ⟨n, by omega⟩ v.val) := by
    exact GlobalClassFieldTheory.ClassFieldAxiom.card_finitePlace_nthPowerQuotient_eq_defect
      (K := F) ⟨n, by omega⟩
      ⟨A.zeta12 ^ (12 / n), (mem_primitiveRoots (show 0 < n by omega)).2
        (A.primitive_root n (by rcases hn with h | h <;> simp [IsLocalRootOrder, h]))⟩
      v.val
  rw [Nat.card_pi, Fintype.prod_sum_type]
  simp only [Completion, hi, Finset.prod_const_one, one_mul]
  simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, A.prod_finitePlaceNthPowerDefect n hn]
  rw [pow_add, pow_mul]
  ring

theorem Vn_module_finite (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Module.Finite (ZMod n) (Additive (Vn F A n)) := by
  haveI := Vn_finite_aux F A n hn
  infer_instance

theorem Vn_finrank (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Module.finrank (ZMod n) (Additive (Vn F A n)) =
      2 * A.Sf.card + Module.finrank ℚ F := by
  haveI : Fact n.Prime := ⟨by rcases hn with h | h <;> rw [h] <;> norm_num⟩
  haveI := Vn_finite_aux F A n hn
  have hfr := Module.natCard_eq_pow_finrank (K := ZMod n)
    (V := Additive (Vn F A n))
  have hK : Nat.card (ZMod n) = n := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hK] at hfr
  apply Nat.pow_right_injective (by omega : 1 < n)
  change n ^ _ = n ^ _
  rw [← hfr, (Nat.card_congr (Additive.ofMul : Vn F A n ≃ Additive (Vn F A n))).symm]
  exact Vn_card_aux F A n hn

theorem Vn_finrank_complex (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Module.finrank (ZMod n) (Additive (Vn F A n)) =
      2 * (A.Sf.card + InfinitePlace.nrComplexPlaces F) := by
  rw [Vn_finrank F A n hn]
  have hreal := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 12) A.primitive_zeta12
  have hdegree := InfinitePlace.card_add_two_mul_card_eq_rank (K := F)
  rw [hreal, zero_add] at hdegree
  rw [← hdegree]
  ring

theorem Vn_card (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Nat.card (Vn F A n) = n ^ (2 * A.Sf.card + Module.finrank ℚ F) := by
  exact Vn_card_aux F A n hn

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.PrimeHilbertPerfectPairing
section







open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

def H_Sn (A : SArithmeticData F) (n : ℕ+) (hn : IsLocalRootOrder n) :
    Vn F A n →* Vn F A n →* rootsOfUnity n F where
  toFun x :=
    { toFun := fun y => ∏ v : {v // v ∈ A.Sf},
        A.actualLocalHilbert v.val n hn (x (Sum.inr v)) (y (Sum.inr v))
      map_one' := by simp
      map_mul' := by
        intro y z
        change (∏ v : {v // v ∈ A.Sf},
          A.actualLocalHilbert v.val n hn (x (Sum.inr v))
            (y (Sum.inr v) * z (Sum.inr v))) = _
        simp only [map_mul, Finset.prod_mul_distrib] }
  map_one' := by
    apply MonoidHom.ext
    intro y
    change (∏ v : {v // v ∈ A.Sf},
      A.actualLocalHilbert v.val n hn 1 (y (Sum.inr v))) = 1
    simp
  map_mul' := by
    intro x z
    apply MonoidHom.ext
    intro y
    change (∏ v : {v // v ∈ A.Sf},
      A.actualLocalHilbert v.val n hn (x (Sum.inr v) * z (Sum.inr v))
        (y (Sum.inr v))) = _
    simp only [map_mul, MonoidHom.mul_apply, Finset.prod_mul_distrib]
    rfl

theorem H_Sn_apply (A : SArithmeticData F) (n : ℕ+) (hn : IsLocalRootOrder n)
    (x y : Vn F A n) :
    A.H_Sn n hn x y = ∏ v : {v // v ∈ A.Sf},
      A.actualLocalHilbert v.val n hn (x (Sum.inr v)) (y (Sum.inr v)) := rfl

theorem H_Sn_mul_left (A : SArithmeticData F) (n : ℕ+) (hn : IsLocalRootOrder n)
    (x z y : Vn F A n) :
    A.H_Sn n hn (x * z) y = A.H_Sn n hn x y * A.H_Sn n hn z y := by
  exact congrArg (fun f => f y) (map_mul (A.H_Sn n hn) x z)

private theorem rawNegSelf (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) (hn : IsLocalRootOrder n)
    (a : (v.adicCompletion F)ˣ) :
    A.actualRawHilbert n hn v (ClassFieldTheory.powerClass _ n a)
      (ClassFieldTheory.powerClass _ n (-a)) = 1 := by
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  letI : ValuativeRel C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  letI : CharZero C := charZero_of_injective_algebraMap (algebraMap F C).injective
  let e := (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let eu := Units.mapEquiv e.toMulEquiv
  have hroots : (primitiveRoots (n : ℕ) C).Nonempty := by
    obtain ⟨ζ, hζ⟩ := A.actualHilbert_roots n hn
    exact ⟨algebraMap F C ζ, (mem_primitiveRoots n.pos).2
      (((mem_primitiveRoots n.pos).1 hζ).map_of_injective (algebraMap F C).injective)⟩
  change ClassFieldTheory.hilbertPairingOfRingEquiv e n hroots
    (ClassFieldTheory.localHilbertPairing C n (Nat.cast_ne_zero.mpr n.ne_zero) hroots)
    (ClassFieldTheory.powerClass _ n a) (ClassFieldTheory.powerClass _ n (-a)) = 1
  rw [ClassFieldTheory.hilbertPairingOfRingEquiv_apply,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass,
    ClassFieldTheory.powerClassGroupEquivOfRingEquiv_symm_powerClass,
    ClassFieldTheory.localHilbertPairing_powerClass]
  have hneg : eu.symm (-a) = -(eu.symm a) := by
    apply Units.ext
    exact map_neg e.symm _
  change (ClassFieldTheory.rootsOfUnityEquivOfRingEquiv e n hroots)
    (KummerTheory.nthRootsSubgroupEquivRootsOfUnity C n
      (LocalClassFieldTheory.Kummer.localHilbertSymbol C n
        (Nat.cast_ne_zero.mpr n.ne_zero) hroots (eu.symm a) (eu.symm (-a)))) = 1
  rw [hneg, LocalClassFieldTheory.Kummer.localHilbertSymbol_neg_self,
    map_one, map_one]

private theorem localAlternating (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) (hn : IsLocalRootOrder n)
    (a : PowerQuotient (v.adicCompletion F)ˣ n) :
    A.actualLocalHilbert v n hn a a = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨r, hr⟩ := A.finite_neg_one_isPower v n hn
  have hr0 : r ≠ 0 := by
    intro h0
    simp [h0, n.ne_zero] at hr
  let ru : (v.adicCompletion F)ˣ := Units.mk0 r hr0
  have hru : ru ^ (n : ℕ) = -1 := Units.ext (by simpa [ru] using hr)
  have hneg : ClassFieldTheory.powerClass (v.adicCompletion F) n (-1) = 1 := by
    change QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) n).range (-1) = 1
    exact (QuotientGroup.eq_one_iff _).2 ⟨ru, hru⟩
  have hclass : ClassFieldTheory.powerClass (v.adicCompletion F) n (-u) =
      ClassFieldTheory.powerClass (v.adicCompletion F) n u := by
    rw [show -u = (-1) * u by simp]
    change QuotientGroup.mk' _ ((-1) * u) = _
    rw [map_mul]
    change ClassFieldTheory.powerClass _ n (-1) * _ = _
    rw [hneg]
    exact one_mul _
  apply (A.finiteRootsEquiv v n hn).injective
  change A.finiteRootsEquiv v n hn (A.actualLocalHilbert v n hn
    (ClassFieldTheory.powerClass _ n u) (ClassFieldTheory.powerClass _ n u)) =
    A.finiteRootsEquiv v n hn 1
  have hs := rawNegSelf A v n hn u
  rw [hclass] at hs
  exact (A.actualLocalHilbert_local_value v n hn _ _).trans
    ((congrArg Inv.inv hs).trans (by simp))

theorem H_Sn_alternating (A : SArithmeticData F) (n : ℕ+)
    (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) (x : Vn F A n) :
    A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h))) x x = 1 := by
  rw [H_Sn_apply]
  apply Finset.prod_eq_one
  intro v hv
  exact localAlternating A v.val n _ _

private theorem localPerfect (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) (hn : IsLocalRootOrder n) :
    Function.Bijective (A.actualLocalHilbert v n hn) := by
  letI : ValuativeRel (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  letI : Finite (ClassFieldTheory.PowerClassGroup (v.adicCompletion F) n) :=
    ClassFieldTheory.powerClassGroup_finite _ n (A.finite_natCast_ne_zero v n hn)
  have hraw := (A.actualRawHilbert_isLocal n hn v).2.2.1.bijective
    ⟨_, (mem_primitiveRoots n.pos).2 (A.finite_primitive_root v n hn)⟩
  constructor
  · intro a b hab
    have hOne : A.actualLocalHilbert v n hn (a * b⁻¹) = 1 := by
      rw [map_mul, map_inv, hab, mul_inv_cancel]
    exact mul_inv_eq_one.mp (A.actualLocalHilbert_left_nondegenerate v n hn _
      (fun c => DFunLike.congr_fun hOne c))
  · intro f
    let e := A.finiteRootsEquiv v n hn
    obtain ⟨a, ha⟩ := hraw.2 (invMonoidHom.comp (e.toMonoidHom.comp f))
    refine ⟨a, MonoidHom.ext fun b => ?_⟩
    apply e.injective
    change A.finiteRootsEquiv v n hn (A.actualLocalHilbert v n hn a b) = e (f b)
    have hb := DFunLike.congr_fun ha b
    change A.actualRawHilbert n hn v a b = (e (f b))⁻¹ at hb
    exact (A.actualLocalHilbert_local_value v n hn a b).trans
      ((congrArg Inv.inv hb).trans (inv_inv _))

private theorem productSingle (A : SArithmeticData F) (n : ℕ+)
    (hn : IsLocalRootOrder n) (x : Vn F A n) (v : {v // v ∈ A.Sf})
    (b : PowerQuotient (v.val.adicCompletion F)ˣ n) :
    A.H_Sn n hn x (Pi.mulSingle (Sum.inr v) b) =
      A.actualLocalHilbert v.val n hn (x (Sum.inr v)) b := by
  rw [H_Sn_apply]
  rw [Finset.prod_eq_single v]
  · simp
  · intro w hw hwv
    rw [Pi.mulSingle_eq_of_ne (by simpa using hwv)]
    exact map_one _
  · simp

theorem H_Sn_perfect (A : SArithmeticData F) (n : ℕ+)
    (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) :
    Function.Bijective (A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h)))) := by
  let h : IsLocalRootOrder n := hn.elim Or.inl (fun h => Or.inr (Or.inl h))
  change Function.Bijective (A.H_Sn n h)
  constructor
  · intro x y hxy
    funext v
    cases v with
    | inl w =>
      letI := A.infinite_power_quotient_subsingleton w n h
      exact Subsingleton.elim _ _
    | inr v =>
      apply (localPerfect A v.val n h).1
      apply MonoidHom.ext
      intro b
      have hb := DFunLike.congr_fun hxy (Pi.mulSingle (Sum.inr v) b)
      simpa only [productSingle] using hb
  · intro f
    let M := fun v : A.Place => PowerQuotient (A.Completion v)ˣ n
    have hs (v : {v // v ∈ A.Sf}) :
        ∃ a, A.actualLocalHilbert v.val n h a =
          f.comp (MonoidHom.mulSingle M (Sum.inr v)) :=
      (localPerfect A v.val n h).2 _
    choose a ha using hs
    let x : Vn F A n := fun v => match v with
      | Sum.inl _ => 1
      | Sum.inr v => a v
    refine ⟨x, ?_⟩
    apply MonoidHom.functions_ext
    intro v b
    cases v with
    | inl w =>
      letI := A.infinite_power_quotient_subsingleton w n h
      have hb : b = 1 := Subsingleton.elim _ _
      simp [hb]
    | inr v =>
      rw [productSingle]
      exact DFunLike.congr_fun (ha v) b

def hilbertRootsZModEquiv (A : SArithmeticData F) (n : ℕ+)
    (hn : IsLocalRootOrder n) : ZMod n ≃+ Additive (rootsOfUnity n F) := by
  let ζ : Fˣ := ((A.primitive_root n hn).isUnit n.pos.ne').unit
  have hζ : IsPrimitiveRoot ζ (n : ℕ) :=
    (A.primitive_root n hn).isUnit_unit n.pos.ne'
  letI : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  exact hζ.zmodEquivZPowers.trans
    (MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive

end
end DedekindZetaZeroFree.SArithmeticData

end
