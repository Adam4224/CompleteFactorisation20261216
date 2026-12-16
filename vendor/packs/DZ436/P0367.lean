-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassModulus
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.NumberFieldFractionalIdealGroup
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import DZ436.P0171
public import DZ436.P0234
public import DZ436.P0205
public import DZ436.P0232
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.BalancedPairingGeneratorCharacter
section








namespace DedekindZetaZeroFree.Hecke

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def balancedPairingGeneratorChar (B : R → M → ℂ)
    (hzero : ∀ t, B 0 t = 1)
    (hadd : ∀ x y t, B (x + y) t = B x t * B y t) (z : M) : AddChar R ℂ where
  toFun k := B k z
  map_zero_eq_one' := hzero z
  map_add_eq_mul' x y := hadd x y z

@[simp] theorem balancedPairingGeneratorChar_apply (B : R → M → ℂ)
    (hzero : ∀ t, B 0 t = 1)
    (hadd : ∀ x y t, B (x + y) t = B x t * B y t) (z : M) (k : R) :
    balancedPairingGeneratorChar B hzero hadd z k = B k z := rfl

theorem balancedPairingGeneratorChar_primitive (B : R → M → ℂ)
    (hzero : ∀ t, B 0 t = 1)
    (hadd : ∀ x y t, B (x + y) t = B x t * B y t)
    (hbalanced : ∀ r k t, B (r * k) t = B k (r • t))
    (hleft : ∀ k, (∀ t, B k t = 1) → k = 0)
    (z : M) (hz : Function.Surjective (fun r : R => r • z)) :
    ∀ J : Ideal R,
      (∀ x ∈ J, balancedPairingGeneratorChar B hzero hadd z x = 1) → J = ⊥ := by
  intro J hJ
  refine le_bot_iff.mp fun x hx => ?_
  rw [Submodule.mem_bot]
  refine hleft x fun t => ?_
  obtain ⟨r, hr⟩ := hz t
  rw [← hr]
  change B x (r • z) = 1
  rw [← hbalanced r x z]
  exact hJ (r * x) (J.mul_mem_left r hx)

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.FullModulusAndIntegralIdealUnits
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

def fullModulus (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    ClassFieldTheory.RayClassModulus F where
  finitePart := Finsupp.onFinset (Ideal.finite_factors hm).toFinset
    (fun v => (Associates.mk v.asIdeal).count (Associates.mk m).factors)
    (by
      intro v hv
      exact (Ideal.finite_factors hm).mem_toFinset.mpr
        ((Associates.count_ne_zero_iff_dvd hm v.irreducible).mp hv))
  infinitePart := Finset.univ

@[simp] theorem fullModulus_finitePart (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (fullModulus m hm).finitePart v =
      (Associates.mk v.asIdeal).count (Associates.mk m).factors := by
  simp [fullModulus]

@[simp] theorem fullModulus_infinitePart (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    (fullModulus m hm).infinitePart = Finset.univ := by
  rw [fullModulus]

@[simp] theorem mem_fullModulus_infinitePart (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (v : ClassFieldTheory.RayClassRealPlace F) :
    v ∈ (fullModulus m hm).infinitePart := by
  rw [fullModulus_infinitePart]
  exact Finset.mem_univ v

def integralIdealUnit (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ClassFieldTheory.NumberFieldFractionalIdealGroup F :=
  Units.mk0 (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (FractionalIdeal.coeIdeal_ne_zero.mpr hI)

@[simp] theorem integralIdealUnit_one (h : (1 : Ideal (𝓞 F)) ≠ ⊥) :
    integralIdealUnit (1 : Ideal (𝓞 F)) h = 1 := by
  simp [integralIdealUnit, Ideal.one_eq_top]

@[simp] theorem integralIdealUnit_mul (I J : Ideal (𝓞 F))
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hIJ : I * J ≠ ⊥) :
    integralIdealUnit (I * J) hIJ = integralIdealUnit I hI * integralIdealUnit J hJ := by
  ext
  simp only [integralIdealUnit, Units.val_mk0, Units.val_mul, FractionalIdeal.coeIdeal_mul]

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PrimeToIntegralIdealClasses
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

def idealToPrimeTo (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm) :=
  ⟨integralIdealUnit I hI, by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    rw [fullModulus_finitePart] at hv
    have hm0 : m ≠ 0 := by simpa using hm
    have hI0 : I ≠ 0 := by simpa using hI
    have hle_m : m ≤ v.asIdeal :=
      Ideal.dvd_iff_le.mp ((Associates.count_ne_zero_iff_dvd hm0 v.irreducible).mp hv)
    have hcoe : ((integralIdealUnit I hI :
        ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
          FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := rfl
    rw [hcoe, FractionalIdeal.count_coe F v hI0, Nat.cast_eq_zero]
    by_contra hne
    have hle_I : I ≤ v.asIdeal :=
      Ideal.dvd_iff_le.mp ((Associates.count_ne_zero_iff_dvd hI0 v.irreducible).mp hne)
    have htop : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
      rw [← hcop]
      exact sup_le hle_I hle_m
    exact v.isPrime.ne_top (top_le_iff.mp htop)⟩

def idealClass (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    ClassFieldTheory.RayClassGroup (fullModulus m hm) :=
  QuotientGroup.mk'
    (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (fullModulus m hm))
    (idealToPrimeTo m hm I hI hcop)

@[simp] theorem idealToPrimeTo_coe (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    (idealToPrimeTo m hm I hI hcop :
      ClassFieldTheory.NumberFieldFractionalIdealGroup F) = integralIdealUnit I hI :=
  rfl

theorem ideal_mul_ne_bot (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I * J ≠ ⊥ := by
  intro h
  exact (Ideal.mul_eq_bot.mp h).elim hI hJ

theorem ideal_mul_coprime (m I J : Ideal (𝓞 F))
    (hIm : I ⊔ m = ⊤) (hJm : J ⊔ m = ⊤) :
    (I * J) ⊔ m = ⊤ := by
  have hcomm : m ⊔ I = ⊤ := by rw [sup_comm]; exact hIm
  have h : m ⊔ I * J = ⊤ := by
    rw [Ideal.sup_mul_eq_of_coprime_left hcomm, sup_comm, hJm]
  rw [sup_comm]
  exact h

@[simp] theorem idealToPrimeTo_top (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    idealToPrimeTo m hm ⊤ (by exact top_ne_bot) (by simp) = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_one, idealToPrimeTo_coe]
  apply Units.ext
  show ((⊤ : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 1
  exact FractionalIdeal.coeIdeal_top (nonZeroDivisors (𝓞 F))

@[simp] theorem idealClass_top (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    idealClass m hm ⊤ (by exact top_ne_bot) (by simp) = 1 := by
  rw [idealClass, idealToPrimeTo_top, map_one]

@[simp] theorem idealToPrimeTo_mul (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hIm : I ⊔ m = ⊤) (hJm : J ⊔ m = ⊤)
    (hIJ : I * J ≠ ⊥) (hIJm : (I * J) ⊔ m = ⊤) :
    idealToPrimeTo m hm (I * J) hIJ hIJm =
      idealToPrimeTo m hm I hI hIm * idealToPrimeTo m hm J hJ hJm := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, idealToPrimeTo_coe]
  exact integralIdealUnit_mul I J hI hJ hIJ

@[simp] theorem idealClass_mul (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hIm : I ⊔ m = ⊤) (hJm : J ⊔ m = ⊤)
    (hIJ : I * J ≠ ⊥) (hIJm : (I * J) ⊔ m = ⊤) :
    idealClass m hm (I * J) hIJ hIJm =
      idealClass m hm I hI hIm * idealClass m hm J hJ hJm := by
  rw [idealClass, idealClass, idealClass, idealToPrimeTo_mul, map_mul]

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.FiniteModulusIdeal
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RootNumber

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

def finiteModulusIdeal (c : ClassFieldTheory.RayClassModulus F) : Ideal (𝓞 F) :=
  c.finitePart.prod (fun p n => p.asIdeal ^ n)

private lemma coe_finiteModulusIdeal (c : ClassFieldTheory.RayClassModulus F) :
    (finiteModulusIdeal c : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      ∏ p ∈ c.finitePart.support,
        ((p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ c.finitePart p) := by
  rw [finiteModulusIdeal, Finsupp.prod]
  rw [show ((∏ p ∈ c.finitePart.support, p.asIdeal ^ c.finitePart p : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 F)) F
        (∏ p ∈ c.finitePart.support, p.asIdeal ^ c.finitePart p) from rfl]
  rw [map_prod]
  exact Finset.prod_congr rfl fun p _ =>
    FractionalIdeal.coeIdeal_pow (nonZeroDivisors (𝓞 F)) F p.asIdeal _

private lemma count_coe_finiteModulusIdeal (c : ClassFieldTheory.RayClassModulus F)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F v
        (finiteModulusIdeal c : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (c.finitePart v : ℤ) := by
  rw [coe_finiteModulusIdeal, FractionalIdeal.count_prod]
  · rw [Finset.sum_congr rfl fun p _ => by
      rw [FractionalIdeal.count_pow, FractionalIdeal.count_maximal, mul_ite, mul_one, mul_zero]]
    rw [Finset.sum_ite_eq' c.finitePart.support v (fun p => (c.finitePart p : ℤ))]
    split_ifs with hv
    · rfl
    · have hv' : c.finitePart v = 0 := by
        by_contra h
        exact hv (Finsupp.mem_support_iff.mpr h)
      simp [hv']
  · intro p _
    exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot)

private lemma sup_eq_top_iff_of_isMaximal {I J : Ideal (𝓞 F)} (hI : I.IsMaximal) :
    I ⊔ J = ⊤ ↔ ¬ J ≤ I := by
  constructor
  · intro h hle
    exact hI.ne_top (top_le_iff.mp (h ▸ sup_le le_rfl hle))
  · intro h
    by_contra hne
    exact h ((hI.eq_of_le hne le_sup_left) ▸ le_sup_right)

theorem finiteModulusIdeal_ne_bot (c : ClassFieldTheory.RayClassModulus F) :
    finiteModulusIdeal c ≠ ⊥ := by
  rw [← FractionalIdeal.coeIdeal_ne_zero (K := F)]
  rw [coe_finiteModulusIdeal, Finset.prod_ne_zero_iff]
  intro p _
  exact pow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot)

@[simp] theorem fullModulus_finiteModulusIdeal_finitePart
    (c : ClassFieldTheory.RayClassModulus F) :
    (DedekindZetaZeroFree.LargeSieve.RayBridge.fullModulus (finiteModulusIdeal c)
      (finiteModulusIdeal_ne_bot c)).finitePart = c.finitePart := by
  ext v
  rw [DedekindZetaZeroFree.LargeSieve.RayBridge.fullModulus_finitePart]
  have h := FractionalIdeal.count_coe (K := F) (v := v) (finiteModulusIdeal_ne_bot c)
  rw [count_coe_finiteModulusIdeal c v] at h
  exact (Nat.cast_injective h).symm

theorem mem_finitePart_support_iff
    (c : ClassFieldTheory.RayClassModulus F)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    p ∈ c.finitePart.support ↔ p.asIdeal ⊔ finiteModulusIdeal c ≠ ⊤ := by
  have hg := finiteModulusIdeal_ne_bot c
  have hcount : (Associates.mk p.asIdeal).count
      (Associates.mk (finiteModulusIdeal c)).factors = c.finitePart p := by
    have h := FractionalIdeal.count_coe (K := F) (v := p) hg
    rw [count_coe_finiteModulusIdeal c p] at h
    exact (Nat.cast_injective h).symm
  rw [Finsupp.mem_support_iff, ← hcount, Associates.count_ne_zero_iff_dvd hg p.irreducible,
    Ideal.dvd_iff_le]
  constructor
  · intro hle h
    exact ((sup_eq_top_iff_of_isMaximal (I := p.asIdeal) (J := finiteModulusIdeal c)
      p.isMaximal).mp h) hle
  · intro hne
    by_contra hle
    exact hne ((sup_eq_top_iff_of_isMaximal (I := p.asIdeal) (J := finiteModulusIdeal c)
      p.isMaximal).mpr hle)

@[simp] theorem fullModulus_finiteModulusIdeal
    (hF : NumberField.IsTotallyComplex F) (c : ClassFieldTheory.RayClassModulus F) :
    DedekindZetaZeroFree.LargeSieve.RayBridge.fullModulus (finiteModulusIdeal c)
      (finiteModulusIdeal_ne_bot c) = c := by
  haveI : IsEmpty (ClassFieldTheory.RayClassRealPlace F) :=
    ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (hF.isComplex v.1)) v.2⟩
  refine ClassFieldTheory.RayClassModulus.ext (fullModulus_finiteModulusIdeal_finitePart c) ?_
  rw [DedekindZetaZeroFree.LargeSieve.RayBridge.fullModulus_infinitePart]
  exact Subsingleton.elim _ _

end DedekindZetaZeroFree.LargeSieve.RootNumber

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PrimeToFractionalIdealRatios
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

theorem exists_integralIdealUnit_ratio (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (J : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm)) :
    ∃ (A B : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hB : B ≠ ⊥),
      A ⊔ m = ⊤ ∧ B ⊔ m = ⊤ ∧
        (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) =
          integralIdealUnit A hA * (integralIdealUnit B hB)⁻¹ := by
  classical
  let e := ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector
    (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F)
  let s := e.support
  have hcop : ∀ v ∈ s, v.asIdeal ⊔ m = ⊤ := by
    intro v hv
    have hv0 : FractionalIdeal.count F v
        ((J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
          FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
      simpa [s, e] using (Finsupp.mem_support_iff.mp hv)
    have hnot : ¬m ≤ v.asIdeal := by
      intro hle
      apply hv0
      apply J.property v
      rw [Finsupp.mem_support_iff, fullModulus_finitePart]
      exact (Associates.count_ne_zero_iff_dvd hm v.irreducible).mpr
        (Ideal.dvd_iff_le.mpr hle)
    apply (Ideal.isMaximal_def.mp (v.isPrime.isMaximal v.ne_bot)).lt_iff.mp
    exact lt_of_le_of_ne le_sup_left (fun he => hnot (he ▸ le_sup_right))
  let A : Ideal (𝓞 F) := ∏ v ∈ s, v.asIdeal ^ (e v).toNat
  let B : Ideal (𝓞 F) := ∏ v ∈ s, v.asIdeal ^ (-e v).toNat
  have hA : A ≠ ⊥ := Finset.prod_ne_zero_iff.mpr
    (fun v _ => pow_ne_zero _ v.ne_bot)
  have hB : B ≠ ⊥ := Finset.prod_ne_zero_iff.mpr
    (fun v _ => pow_ne_zero _ v.ne_bot)
  refine ⟨A, B, hA, hB, ?_, ?_, ?_⟩
  · exact Ideal.prod_sup_eq_top (fun v hv => Ideal.pow_sup_eq_top (hcop v hv))
  · exact Ideal.prod_sup_eq_top (fun v hv => Ideal.pow_sup_eq_top (hcop v hv))
  · apply Units.ext
    change ((J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) *
        (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹
    have hj : ClassFieldTheory.NumberFieldFractionalIdealGroup.factorization
        (Multiplicative.ofAdd e) = (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) := by
      apply ClassFieldTheory.NumberFieldFractionalIdealGroup.ext_count
      intro v
      rw [ClassFieldTheory.NumberFieldFractionalIdealGroup.count_factorization]
      exact ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector_apply _ v
    rw [← hj, ClassFieldTheory.NumberFieldFractionalIdealGroup.factorization_val]
    change (∏ v ∈ s, (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ e v) = _
    have ha : (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        ∏ v ∈ s, (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ (e v).toNat := by
      exact (map_prod (FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 F)) F) _ _).trans
        (Finset.prod_congr rfl (fun v _ => FractionalIdeal.coeIdeal_pow (nonZeroDivisors (𝓞 F)) F _ _))
    have hb : (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        ∏ v ∈ s, (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ (-e v).toNat := by
      exact (map_prod (FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 F)) F) _ _).trans
        (Finset.prod_congr rfl (fun v _ => FractionalIdeal.coeIdeal_pow (nonZeroDivisors (𝓞 F)) F _ _))
    rw [ha, hb, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v hv
    have hn : e v = ((e v).toNat : ℤ) - ((-e v).toNat : ℤ) := by omega
    conv_lhs => rw [hn]
    rw [zpow_sub₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)]
    simp only [zpow_natCast, div_eq_mul_inv]

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.ModulusReduction
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

theorem fullModulus_le_of_le (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) (hmf : m ≤ f) :
    fullModulus f hf ≤ fullModulus m hm := by
  rw [ClassFieldTheory.RayClassModulus.le_iff]
  refine ⟨fun v => ?_, ?_⟩
  · simp only [fullModulus_finitePart]
    exact Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr (by simpa using hm))
      v.associates_irreducible
      (by rw [Associates.mk_le_mk_iff_dvd]; exact Ideal.dvd_iff_le.mpr hmf)
  · intro x hx
    simpa using Finset.mem_univ x

def modulusReduction (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) (hmf : m ≤ f) :
    ClassFieldTheory.RayClassGroup (fullModulus m hm) →*
      ClassFieldTheory.RayClassGroup (fullModulus f hf) :=
  ClassFieldTheory.rayClassIdealModulusProjection F
    (fullModulus_le_of_le m hm f hf hmf)

theorem modulusReduction_surjective (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) (hmf : m ≤ f) :
    Function.Surjective (modulusReduction m hm f hf hmf) := by
  exact ClassFieldTheory.rayClassIdealModulusProjection_surjective F
    (fullModulus_le_of_le m hm f hf hmf)

@[simp] theorem modulusReduction_apply_idealClass
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) (hmf : m ≤ f)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    modulusReduction m hm f hf hmf (idealClass m hm I hI hcop) =
      idealClass f hf I hI (by
        apply top_unique
        rw [← hcop]
        exact sup_le_sup_left hmf I) := by
  unfold modulusReduction idealClass
  rw [ClassFieldTheory.rayClassIdealModulusProjection]
  simp only [QuotientGroup.map_mk', QuotientGroup.mk'_apply]
  apply congrArg (fun z : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus f hf) =>
    (z : ClassFieldTheory.RayClassGroup (fullModulus f hf)))
  apply Subtype.ext
  simp only [Subgroup.coe_inclusion, idealToPrimeTo_coe]

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.ArtinMapAtContainingModulus
section







namespace DedekindZetaZeroFree.LargeSieve.RootNumber

open scoped NumberField
open IsDedekindDomain

theorem artin_at_containing_modulus {K : Type} [Field K] [NumberField K]
    (E : ClassFieldTheory.FiniteAbelianExtension K)
    (m : ClassFieldTheory.RayClassModulus K)
    (hemb : ClassFieldTheory.EmbedsInRayClassField K E m) :
    ∃ A : ClassFieldTheory.RayClassGroup m →* (E ≃ₐ[K] E),
      Function.Surjective A ∧
        ∀ (p : HeightOneSpectrum (𝓞 K)) (hp : p ∉ m.finitePart.support)
          (Q : HeightOneSpectrum (𝓞 E)),
          Q.asIdeal.LiesOver p.asIdeal →
            A (ClassFieldTheory.rayClassOfFinitePrime m p hp) =
              ClassFieldTheory.arithmeticFrobeniusAt (K := K) Q := by
  classical

  obtain ⟨R, ⟨i⟩⟩ := hemb

  letI : Algebra E R.extension := i.toRingHom.toAlgebra
  haveI htow : IsScalarTower K E R.extension :=
    IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)

  let A : ClassFieldTheory.RayClassGroup m →* (E ≃ₐ[K] E) :=
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := R.extension) E).comp
      R.artinEquiv.toMonoidHom
  refine ⟨A, ?_, ?_⟩
  ·
    intro σ
    obtain ⟨τ, hτ⟩ :=
      AlgEquiv.restrictNormalHom_surjective (F := K) (E := R.extension) (K₁ := E) σ
    refine ⟨R.artinEquiv.symm τ, ?_⟩
    simp only [A, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    exact hτ
  ·
    intro p hp Q hQ

    obtain ⟨Q', hQ'ge, hQ'prime, hQ'under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (R := 𝓞 E) (S := 𝓞 R.extension)
        Q.asIdeal (⊥ : Ideal (𝓞 R.extension))
        (by
          rw [Ideal.under_def,
            ← RingHom.ker_eq_comap_bot (algebraMap (𝓞 E) (𝓞 R.extension)),
            NumberField.RingOfIntegers.ker_algebraMap_eq_bot]
          exact bot_le)
    have hQ'ne : Q' ≠ ⊥ := by
      intro h
      have hbot : Q.asIdeal = ⊥ := by
        rw [← hQ'under, h, Ideal.under_def,
          ← RingHom.ker_eq_comap_bot (algebraMap (𝓞 E) (𝓞 R.extension)),
          NumberField.RingOfIntegers.ker_algebraMap_eq_bot]
      exact Q.ne_bot hbot
    let Q'₀ : HeightOneSpectrum (𝓞 R.extension) := ⟨Q', hQ'prime, hQ'ne⟩
    haveI hQlies : Q'₀.asIdeal.LiesOver Q.asIdeal := ⟨hQ'under.symm⟩
    haveI hpQ : Q.asIdeal.LiesOver p.asIdeal := hQ
    have hliesp : Q'₀.asIdeal.LiesOver p.asIdeal :=
      Ideal.LiesOver.trans Q'₀.asIdeal Q.asIdeal p.asIdeal

    have hunram : Algebra.IsUnramifiedAt (𝓞 K) Q'₀.asIdeal :=
      (R.unramifiedOutsideModulus.1 p hp) Q'₀.asIdeal Q'₀.isPrime hliesp

    have hfrob :=
      ClassFieldTheory.arithmeticFrobeniusAt_restrict_tower (K := K) (E := E)
        (L := R.extension) p Q Q'₀ hQ hQlies hunram
    simp only [A, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [R.artin_frobenius p hp Q'₀ hliesp]
    exact hfrob

end DedekindZetaZeroFree.LargeSieve.RootNumber

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerPrincipalIdealIndex
section









noncomputable section

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain WithZero

private theorem simultaneous_integer_approximation
    (F : Type) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (RingOfIntegers F))) (x : F)
    (hx : ∀ v ∈ T, v.valuation F x ≤ 1)
    (e : HeightOneSpectrum (RingOfIntegers F) → ℕ) :
    ∃ r : RingOfIntegers F, ∀ v ∈ T,
      v.valuation F ((r : F) - x) ≤ WithZero.exp (-(e v : ℤ)) := by
  classical
  have hl : ∀ v : T, ∃ r : RingOfIntegers F,
      v.val.valuation F ((r : F) - x) < WithZero.exp (-(e v.val : ℤ)) := by
    intro v
    exact v.val.exists_valuation_sub_lt_of_integer (hx v.val v.property)
      (Units.mk0 (WithZero.exp (-(e v.val : ℤ))) WithZero.coe_ne_zero)
  choose r hr using hl
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (fun v : HeightOneSpectrum (RingOfIntegers F) => v.asIdeal) e
    (fun v _ => v.prime) (fun v _ w _ h => fun hvw => h (HeightOneSpectrum.ext hvw)) r
  refine ⟨b, fun v hv => ?_⟩
  have hbr : v.valuation F ((b : F) - (r ⟨v, hv⟩ : F)) ≤ WithZero.exp (-(e v : ℤ)) := by
    rw [← map_sub (algebraMap (RingOfIntegers F) F), v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem _ _).mpr (hb v hv)
  have hadd := (v.valuation F).map_add ((b : F) - (r ⟨v, hv⟩ : F))
    ((r ⟨v, hv⟩ : F) - x)
  rw [sub_add_sub_cancel] at hadd
  exact hadd.trans (max_le hbr (hr ⟨v, hv⟩).le)

private theorem span_singleton_mem_iff_valuations
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a y : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)
    (ha : a ≠ 0) :
    y ∈ Ideal.span {a} ↔ ∀ v ∉ S, v.valuation F (y : F) ≤ v.valuation F (a : F) := by
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩ v hv
    change v.valuation F ((a : F) * (z : F)) ≤ _
    rw [map_mul]
    simpa [mul_comm] using mul_le_mul_left (z.property v hv) (v.valuation F (a : F))
  · intro hy
    have hz : ((y : F) / (a : F)) ∈ (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F := by
      intro v hv
      rw [map_div₀]
      exact (div_le_one₀ ((Valuation.ne_zero_iff _).mpr haF).bot_lt).mpr (hy v hv)
    refine ⟨⟨(y : F) / (a : F), hz⟩, ?_⟩
    apply Subtype.ext
    exact (mul_div_cancel₀ _ haF).symm

private theorem valuation_eq_exp_neg_toNat
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (a : F) (ha : a ≠ 0)
    (hv : v.valuation F a ≤ 1) :
    v.valuation F a = WithZero.exp (-((-WithZero.log (v.valuation F a)).toNat : ℤ)) := by
  have hn : v.valuation F a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hlog : WithZero.log (v.valuation F a) ≤ 0 := by
    have h := (WithZero.exp_le_exp).mp (show WithZero.exp (WithZero.log (v.valuation F a)) ≤ WithZero.exp (0 : ℤ) by simpa [WithZero.exp_log hn] using hv)
    exact h
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hlog), neg_neg, WithZero.exp_log hn]

private theorem finite_valuation_mulSupport
    (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) :
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (RingOfIntegers F) => v.valuation F a) := by
  have hfin := (FinitePlace.hasFiniteMulSupport ha).comp_of_injective
    (FinitePlace.equivHeightOneSpectrum.symm.injective)
  apply hfin.subset
  intro v hv
  change FinitePlace.mk v a ≠ 1
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  intro h
  apply hv
  have h' : (WithZeroMulInt.toNNReal (e := (Ideal.absNorm v.asIdeal : NNReal)) (ne_of_gt (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)))) (v.valuation F a) = 1 := by exact_mod_cast h
  exact (WithZeroMulInt.toNNReal_eq_one_iff _ _ (ne_of_gt ((NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)))).mp h'

private theorem principal_quotient_comap_surjective
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)
    (ha : a ≠ 0) :
    Function.Surjective (Ideal.quotientMap (Ideal.span {a})
      (algebraMap (RingOfIntegers F) ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)) le_rfl) := by
  classical
  let R := (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  let T := (finite_valuation_mulSupport F (a : F) haF).toFinset \ S
  let e := fun v : HeightOneSpectrum (RingOfIntegers F) => (-WithZero.log (v.valuation F (a : F))).toNat
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := simultaneous_integer_approximation F T (x : F)
    (fun v hv => x.property v (Finset.mem_sdiff.mp hv).2) e
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
  apply (span_singleton_mem_iff_valuations F S a _ ha).mpr
  intro v hv
  change v.valuation F ((r : F) - (x : F)) ≤ _
  by_cases hval : v.valuation F (a : F) = 1
  · rw [hval]
    exact (v.valuation F).map_sub_le (v.valuation_le_one r) (x.property v hv)
  · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr hval, hv⟩
    rw [valuation_eq_exp_neg_toNat F v (a : F) haF (a.property v hv)]
    exact hr v hvT

private theorem comap_principal_eq_product
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)
    (ha : a ≠ 0) :
    Ideal.comap (algebraMap (RingOfIntegers F) ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)) (Ideal.span {a}) =
      (by classical exact ∏ v ∈ (finite_valuation_mulSupport F (a : F) (by exact_mod_cast ha)).toFinset \ S,
        v.asIdeal ^ (-WithZero.log (v.valuation F (a : F))).toNat) := by
  classical
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  let T := (finite_valuation_mulSupport F (a : F) haF).toFinset \ S
  let e := fun v : HeightOneSpectrum (RingOfIntegers F) => (-WithZero.log (v.valuation F (a : F))).toNat
  have hp : (T : Set (HeightOneSpectrum (RingOfIntegers F))).Pairwise
      (fun v w => IsCoprime (v.asIdeal ^ e v) (w.asIdeal ^ e w)) := by
    intro v hv w hw hne
    apply IsCoprime.pow
    rw [Ideal.isCoprime_iff_sup_eq]
    exact v.isMaximal.coprime_of_ne w.isMaximal (fun h => hne (HeightOneSpectrum.ext h))
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hp]
  ext r
  rw [Ideal.mem_comap, span_singleton_mem_iff_valuations F S a _ ha]
  simp only [Ideal.mem_iInf]
  constructor
  · intro hr v hv
    have hn := (Finset.mem_sdiff.mp hv).2
    apply (v.intValuation_le_pow_iff_mem _ _).mp
    have hr' := hr v hn
    change v.valuation F (r : F) ≤ v.valuation F (a : F) at hr'
    rw [v.valuation_of_algebraMap] at hr'
    rw [valuation_eq_exp_neg_toNat F v (a : F) haF (a.property v hn)] at hr'
    exact hr'
  · intro hr v hv
    by_cases hval : v.valuation F (a : F) = 1
    · rw [hval]
      exact v.valuation_le_one r
    · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).mpr hval, hv⟩
      rw [valuation_eq_exp_neg_toNat F v (a : F) haF (a.property v hv)]
      have hr' := (v.intValuation_le_pow_iff_mem _ _).mpr (hr v hvT)
      change v.valuation F (r : F) ≤ _
      rw [v.valuation_of_algebraMap]
      exact hr'

private theorem place_mul_norm_power
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (a : F) (ha : a ≠ 0)
    (hv : v.valuation F a ≤ 1) :
    FinitePlace.mk v a * (Ideal.absNorm v.asIdeal : ℝ) ^
      (-WithZero.log (v.valuation F a)).toNat = 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rw [WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr ha)]
  have hlog : WithZero.log (v.valuation F a) = -((-WithZero.log (v.valuation F a)).toNat : ℤ) := by
    conv_lhs => rw [valuation_eq_exp_neg_toNat F v a ha hv, WithZero.log_exp]
  conv_lhs => lhs; rw [hlog]
  simp only [NNReal.coe_zpow, NNReal.coe_natCast, zpow_neg, zpow_natCast]
  have hn : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by exact_mod_cast
    (ne_of_gt (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)))
  exact inv_mul_cancel₀ (pow_ne_zero _ hn)

private theorem quotient_card_eq_comap_norm
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)
    (ha : a ≠ 0) :
    Finite (((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F) ⧸ Ideal.span {a}) ∧
    Nat.card (((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F) ⧸ Ideal.span {a}) =
      Ideal.absNorm (Ideal.comap
        (algebraMap (RingOfIntegers F) ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)) (Ideal.span {a})) := by
  classical
  let I := Ideal.comap
    (algebraMap (RingOfIntegers F) ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)) (Ideal.span {a})
  have hI : I ≠ ⊥ := by
    change Ideal.comap _ (Ideal.span {a}) ≠ ⊥
    rw [comap_principal_eq_product F S a ha]
    exact Finset.prod_ne_zero_iff.mpr (fun v hv => pow_ne_zero _ v.ne_bot)
  letI : Finite ((RingOfIntegers F) ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let eqv := RingEquiv.ofBijective (Ideal.quotientMap (Ideal.span {a})
    (algebraMap (RingOfIntegers F) ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)) le_rfl)
    ⟨Ideal.quotientMap_injective, principal_quotient_comap_surjective F S a ha⟩
  refine ⟨Finite.of_equiv _ eqv.toEquiv, ?_⟩
  rw [← Nat.card_congr eqv.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem sProductModulus_eq_principalIdeal_index
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F)
    (ha : a ≠ 0) :
    Finite (((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F) ⧸
      Ideal.span ({a} : Set ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F))) ∧
    (∏ v : InfinitePlace F, v (a : F) ^ v.mult) *
      (∏ v ∈ S, FinitePlace.mk v (a : F)) =
      (Nat.card (((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F) ⧸
        Ideal.span ({a} : Set ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F))) : ℝ) := by
  classical
  obtain ⟨hfinite, hcard⟩ := quotient_card_eq_comap_norm F S a ha
  refine ⟨hfinite, ?_⟩
  rw [hcard, comap_principal_eq_product F S a ha]
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  let T₀ := (finite_valuation_mulSupport F (a : F) haF).toFinset
  let T := T₀ \ S
  let N := ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) ^ (-WithZero.log (v.valuation F (a : F))).toNat
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  change _ = N
  have hfull : (∏ᶠ w : FinitePlace F, w (a : F)) =
      (∏ v ∈ S, FinitePlace.mk v (a : F)) * ∏ v ∈ T, FinitePlace.mk v (a : F) := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    change (∏ᶠ v : HeightOneSpectrum (RingOfIntegers F), FinitePlace.mk v (a : F)) = _
    rw [finprod_eq_prod_of_mulSupport_subset (s := S ∪ T)]
    · rw [Finset.prod_union Finset.disjoint_sdiff]
    · intro v hv
      have hval : v.valuation F (a : F) ≠ 1 := by
        intro h
        apply hv
        change FinitePlace.mk v (a : F) = 1
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', h]
        simp
      have hv₀ : v ∈ T₀ := (Set.Finite.mem_toFinset _).mpr hval
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_left _ hvS
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv₀, hvS⟩)
  have hTN : (∏ v ∈ T, FinitePlace.mk v (a : F)) * N = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro v hv
    exact place_mul_norm_power F v (a : F) haF (a.property v (Finset.mem_sdiff.mp hv).2)
  have hprod := NumberField.prod_abs_eq_one haF
  rw [hfull, ← mul_assoc] at hprod
  apply mul_right_cancel₀ (left_ne_zero_of_mul (hTN.trans_ne one_ne_zero))
  rw [hprod, mul_comm N, hTN]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.EisensteinIntegers.PrimaryIdealDomain
section







namespace DedekindZetaZeroFree.Eisenstein

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

abbrev R (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] := NumberField.RingOfIntegers E

noncomputable abbrev η (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E]
    (ω : E) (hω : IsPrimitiveRoot ω 3) : R E := hω.toInteger

noncomputable abbrev «λ» (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E]
    (ω : E) (hω : IsPrimitiveRoot ω 3) : R E := η E ω hω - 1

def m3 (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] : Ideal (R E) :=
  Ideal.span {(3 : R E)}

abbrev red3 (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] :
    R E →+* (R E ⧸ m3 E) := Ideal.Quotient.mk (m3 E)

abbrev ιR (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ι : E →+* ℂ) : R E →+* ℂ :=
  ι.comp (algebraMap (R E) E)

def I3 (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] : Submonoid (Ideal (R E)) where
  carrier := {A | A ≠ ⊥ ∧ A ⊔ m3 E = ⊤}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨hA, hA3⟩ ⟨hB, hB3⟩
    refine ⟨?_, ?_⟩
    · simpa only [Ne, Ideal.mul_eq_bot, not_or] using And.intro hA hB
    · exact Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hA3).mul_left
          (Ideal.isCoprime_iff_sup_eq.mpr hB3))

@[simp] theorem mem_I3 (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (A : Ideal (R E)) :
    A ∈ I3 E ↔ A ≠ ⊥ ∧ A ⊔ m3 E = ⊤ := Iff.rfl

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.EisensteinIntegers.CoordinateNorms
section






namespace DedekindZetaZeroFree.Eisenstein

noncomputable def coordBasis (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3) :
    Module.Basis (Fin 2) ℤ (R E) :=
  hω.integralPowerBasis.basis.reindex (finCongr (by simp; decide))
private theorem coordBasis_apply (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3) (i : Fin 2) :
    coordBasis E ω hω i = η E ω hω ^ (i : ℕ) := by
  simp [coordBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]

theorem existsUnique_int_coordinates (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (x : R E) :
    ∃! ab : ℤ × ℤ, x = (ab.1 : R E) + (ab.2 : R E) * η E ω hω := by
  let B := coordBasis E ω hω
  have h0 : B 0 = 1 := by simp [B, coordBasis_apply]
  have h1 : B 1 = η E ω hω := by simp [B, coordBasis_apply]
  have rep (a b : ℤ) : B.repr ((a : R E) + (b : R E) * η E ω hω) =
      Finsupp.single 0 a + Finsupp.single 1 b := by
    rw [show (a : R E) + (b : R E) * η E ω hω = a • B 0 + b • B 1 by
      simp [h0, h1, zsmul_eq_mul]]
    rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  refine ⟨(B.repr x 0, B.repr x 1), ?_, ?_⟩
  · have h := B.sum_repr x
    simpa [Fin.sum_univ_two, h0, h1, zsmul_eq_mul] using h.symm
  · rintro ⟨a,b⟩ hab
    apply Prod.ext
    · have h := congrArg (fun y => B.repr y 0) hab
      simpa [rep] using h.symm
    · have h := congrArg (fun y => B.repr y 1) hab
      simpa [rep] using h.symm

theorem eta_sq_add_eta_add_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3) :
    η E ω hω ^ 2 + η E ω hω + 1 = 0 := by
  have h := IsCyclotomicExtension.Rat.Three.eta_sq hω
  simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h
  linear_combination h

theorem norm_int_coordinates (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (a b : ℤ) :
    Algebra.norm ℤ ((a : R E) + (b : R E) * η E ω hω) =
      a ^ 2 - a * b + b ^ 2 := by
  let B := coordBasis E ω hω
  have h0 : B 0 = 1 := by simp [B, coordBasis_apply]
  have h1 : B 1 = η E ω hω := by simp [B, coordBasis_apply]
  have rep (c d : ℤ) : B.repr ((c : R E) + (d : R E) * η E ω hω) =
      Finsupp.single 0 c + Finsupp.single 1 d := by
    rw [show (c : R E) + (d : R E) * η E ω hω = c • B 0 + d • B 1 by
      simp [h0, h1, zsmul_eq_mul]]
    rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  have hm : ((a : R E) + (b : R E) * η E ω hω) * η E ω hω =
      ((-b : ℤ) : R E) + ((a-b : ℤ) : R E) * η E ω hω := by
    push_cast
    have h := eta_sq_add_eta_add_one E ω hω
    linear_combination (b : R E) * h
  rw [Algebra.norm_eq_matrix_det B]
  have mat : Algebra.leftMulMatrix B ((a : R E) + (b : R E) * η E ω hω) =
      !![a, -b; b, a-b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num only [Algebra.leftMulMatrix_eq_repr_mul, Fin.zero_eta, Fin.mk_one] <;>
      simp only [h0, h1, mul_one, hm, rep] <;> simp
  rw [mat, Matrix.det_fin_two]
  simp
  ring

theorem normSq_int_coordinates (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (ι : E →+* ℂ) (a b : ℤ) :
    Complex.normSq (ιR E ι ((a : R E) + (b : R E) * η E ω hω)) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  let z := ιR E ι (η E ω hω)
  have hp : z ^ 3 = 1 := by
    have hh := congrArg (ιR E ι) hω.toInteger_cube_eq_one
    simpa only [map_pow, map_one] using hh
  have hn : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hp (by decide)]
    norm_num
  have he : z ^ 2 + z + 1 = 0 := by
    have hh := congrArg (ιR E ι) (eta_sq_add_eta_add_one E ω hω)
    simpa only [map_add, map_pow, map_one, map_zero] using hh
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hn' : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using hn
  have him : z.im ≠ 0 := by
    intro h
    rw [h] at hr
    nlinarith [sq_nonneg (z.re + 1 / 2)]
  have hre : 2 * z.re + 1 = 0 := by
    have hh : z.im * (2 * z.re + 1) = 0 := by nlinarith [hi]
    exact (mul_eq_zero.mp hh).resolve_left him
  simp only [map_add, map_mul, map_intCast]
  change Complex.normSq ((a : ℂ) + (b : ℂ) * z) = _
  push_cast
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, mul_zero, sub_zero, zero_add]
  nlinarith [sq_nonneg ((b : ℝ) * z.im)]

theorem absNorm_span_eq_normSq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ι : E →+* ℂ) (x : R E) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = Complex.normSq (ιR E ι x) := by
  let ω := IsCyclotomicExtension.zeta 3 ℚ E
  have hω : IsPrimitiveRoot ω 3 := IsCyclotomicExtension.zeta_spec 3 ℚ E
  obtain ⟨⟨a,b⟩, hx, _⟩ := existsUnique_int_coordinates E ω hω x
  rw [hx, Ideal.absNorm_span_singleton, norm_int_coordinates, normSq_int_coordinates]
  have hn : (0 : ℝ) ≤ ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    rw [← normSq_int_coordinates E ω hω ι a b]
    exact Complex.normSq_nonneg _
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hn]

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.EisensteinCubicCharacters
section







namespace DedekindZetaZeroFree.Eisenstein

abbrev redq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E)) :
    R E →+* (R E ⧸ q) := Ideal.Quotient.mk q

@[instance_reducible] noncomputable def residueField (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E)) (hq0 : q ≠ ⊥)
    (hqp : q.IsPrime) : Field (R E ⧸ q) := by
  letI : q.IsMaximal := hqp.isMaximal hq0
  exact Ideal.Quotient.field q

@[instance_reducible] noncomputable def residueFintype (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E)) (hq0 : q ≠ ⊥) :
    Fintype (R E ⧸ q) := by
  letI : Finite (R E ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq0
  exact Fintype.ofFinite _

noncomputable def residueCard (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E)) (hq0 : q ≠ ⊥) : ℕ :=
  @Fintype.card (R E ⧸ q) (residueFintype E q hq0)

noncomputable def cubicResidueExponent (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E)) (hq0 : q ≠ ⊥) : ℕ :=
  (residueCard E q hq0 - 1) / 3

theorem redq_η_isPrimitiveRoot (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    IsPrimitiveRoot (redq E q (η E ω hω)) 3 := by
  classical
  letI := residueField E q hq0 hqp
  have h3 : (3 : R E ⧸ q) ≠ 0 := by
    intro h
    have hmem : (3 : R E) ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_ofNat] using h)
    have h6 : (6 : R E) ∈ q := by
      convert q.mul_mem_left 2 hmem using 1 <;> norm_num
    have hle : Ideal.span {(6 : R E)} ≤ q := Ideal.span_le.mpr (by simpa using h6)
    have ht : q = ⊤ := by simpa [sup_eq_left.mpr hle] using hq6
    exact hqp.ne_top ht
  have hp := hω.toInteger_isPrimitiveRoot
  have hpow : redq E q (η E ω hω) ^ 3 = 1 := by
    rw [← map_pow, hp.pow_eq_one, map_one]
  have hne : redq E q (η E ω hω) ≠ 1 := by
    intro h
    have hg := congrArg (redq E q) (hp.geom_sum_eq_zero (by decide : 1 < 3))
    simp [Finset.sum_range_succ, map_add, map_pow, h] at hg
    exact h3 (by linear_combination hg)
  exact isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
    ((Polynomial.mem_nthRootsFinset (by decide : 0 < 3) 1).mpr hpow) hne

theorem three_dvd_residueCard_sub_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E))
    (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    3 ∣ residueCard E q hq0 - 1 := by
  letI := residueField E q hq0 hqp
  letI := residueFintype E q hq0
  obtain ⟨ω, hω⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ E
    (Set.mem_singleton 3) (by decide : 3 ≠ 0)
  have hp := redq_η_isPrimitiveRoot E ω hω q hq0 hqp hq6
  exact hp.dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one _
    (hp.ne_zero (by decide : 3 ≠ 0)))

theorem cubicResidueExponent_pos (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E))
    (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    0 < cubicResidueExponent E q hq0 := by
  letI := residueField E q hq0 hqp
  letI := residueFintype E q hq0
  have hc : 1 < residueCard E q hq0 := Fintype.one_lt_card
  have hd := three_dvd_residueCard_sub_one E q hq0 hqp hq6
  unfold cubicResidueExponent
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by decide)

theorem twice_cubicResidueExponent_lt (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (q : Ideal (R E))
    (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    2 * cubicResidueExponent E q hq0 < residueCard E q hq0 - 1 := by
  have hp := cubicResidueExponent_pos E q hq0 hqp hq6
  have hd := three_dvd_residueCard_sub_one E q hq0 hqp hq6
  have he : cubicResidueExponent E q hq0 * 3 = residueCard E q hq0 - 1 :=
    Nat.div_mul_cancel hd
  omega

private theorem roots_red_bijective (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    Function.Bijective (restrictRootsOfUnity (redq E q) 3) := by
  letI := residueField E q hq0 hqp
  have hp := hω.toInteger_isPrimitiveRoot
  have hr := redq_η_isPrimitiveRoot E ω hω q hq0 hqp hq6
  constructor
  · intro a b hab
    obtain ⟨i, hi, hai⟩ := hp.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' 3 a.val).mp a.prop)
    obtain ⟨j, hj, hbj⟩ := hp.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' 3 b.val).mp b.prop)
    have he : i = j := hr.pow_inj hi hj (by
      have hv := congrArg (fun z : rootsOfUnity 3 (R E ⧸ q) => (z.val : R E ⧸ q)) hab
      change redq E q (a.val : R E) = redq E q (b.val : R E) at hv
      simpa only [← hai, ← hbj, map_pow] using hv)
    apply rootsOfUnity.coe_injective
    simpa only [← hai, ← hbj, he]
  · intro a
    obtain ⟨i, hi, hai⟩ := hr.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' 3 a.val).mp a.prop)
    refine ⟨rootsOfUnity.mkOfPowEq (η E ω hω ^ i) ?_, ?_⟩
    · rw [← pow_mul, Nat.mul_comm i 3, pow_mul, hp.pow_eq_one, one_pow]
    · apply rootsOfUnity.coe_injective
      change redq E q (η E ω hω ^ i) = (a.val : R E ⧸ q)
      simpa only [map_pow] using hai

theorem existsUnique_cubicResidueCharacter (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    ∃! ρ : MulChar (R E ⧸ q) (R E),
      ρ 0 = 0 ∧ ∀ x : R E ⧸ q, x ≠ 0 →
        ρ x ∈ ({1, η E ω hω, η E ω hω ^ 2} : Set (R E)) ∧
        redq E q (ρ x) = x ^ cubicResidueExponent E q hq0 := by
  classical
  letI := residueField E q hq0 hqp
  letI := residueFintype E q hq0
  let e := MulEquiv.ofBijective (restrictRootsOfUnity (redq E q) 3)
    (roots_red_bijective E ω hω q hq0 hqp hq6)
  let f : (R E ⧸ q)ˣ →* rootsOfUnity 3 (R E ⧸ q) := {
    toFun := fun x => ⟨x ^ cubicResidueExponent E q hq0, by
      rw [mem_rootsOfUnity, ← pow_mul, cubicResidueExponent, Nat.div_mul_cancel
        (three_dvd_residueCard_sub_one E q hq0 hqp hq6)]
      apply Units.ext
      exact FiniteField.pow_card_sub_one_eq_one (x : R E ⧸ q) x.ne_zero⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := by intros; apply Subtype.ext; simp [mul_pow] }
  let g : (R E ⧸ q)ˣ →* (R E)ˣ :=
    (rootsOfUnity 3 (R E)).subtype.comp (e.symm.toMonoidHom.comp f)
  let ρ := MulChar.ofUnitHom g
  have hred (x : (R E ⧸ q)ˣ) : redq E q (ρ x) = (x : R E ⧸ q) ^ cubicResidueExponent E q hq0 := by
    have he := e.apply_symm_apply (f x)
    have hv := congrArg (fun z : rootsOfUnity 3 (R E ⧸ q) => (z.val : R E ⧸ q)) he
    change redq E q (g x : R E) = (x : R E ⧸ q) ^ cubicResidueExponent E q hq0 at hv
    simpa only [ρ, MulChar.ofUnitHom_coe] using hv
  have hcube (x : (R E ⧸ q)ˣ) : ρ x ^ 3 = 1 := by
    change (MulChar.ofUnitHom g) x ^ 3 = 1
    rw [MulChar.ofUnitHom_coe]
    exact (mem_rootsOfUnity' 3 (e.symm (f x)).val).mp (e.symm (f x)).prop
  have hmem (x : (R E ⧸ q)ˣ) :
      ρ x ∈ ({1, η E ω hω, η E ω hω ^ 2} : Set (R E)) := by
    obtain ⟨i, hi, hei⟩ := hω.toInteger_isPrimitiveRoot.eq_pow_of_pow_eq_one (hcube x)
    interval_cases i <;> simp_all
  refine ⟨ρ, ⟨MulChar.map_zero _, ?_⟩, ?_⟩
  · intro x hx
    lift x to (R E ⧸ q)ˣ using (isUnit_iff_ne_zero.mpr hx)
    exact ⟨hmem x, hred x⟩
  · intro χ hχ
    apply MulChar.ext
    intro x
    have hx := hχ.2 x x.ne_zero
    have hχcube : χ x ^ 3 = 1 := by
      rcases hx.1 with h | h | h <;> rw [h]
      · simp
      · exact hω.toInteger_isPrimitiveRoot.pow_eq_one
      · rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul,
          hω.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
    have he : restrictRootsOfUnity (redq E q) 3 (rootsOfUnity.mkOfPowEq (χ x) hχcube) =
        restrictRootsOfUnity (redq E q) 3 (rootsOfUnity.mkOfPowEq (ρ x) (hcube x)) := by
      apply rootsOfUnity.coe_injective
      exact hx.2.trans (hred x).symm
    exact congrArg (fun z : rootsOfUnity 3 (R E) => (z.val : R E))
      ((roots_red_bijective E ω hω q hq0 hqp hq6).1 he)

noncomputable def ρq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) : MulChar (R E ⧸ q) (R E) :=
  Classical.choose (existsUnique_cubicResidueCharacter E ω hω q hq0 hqp hq6)

@[simp] theorem ρq_zero (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    ρq E ω hω q hq0 hqp hq6 0 = 0 := by
  exact MulChar.map_zero _

theorem ρq_mem (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) (x : R E ⧸ q) (hx : x ≠ 0) :
    ρq E ω hω q hq0 hqp hq6 x ∈ ({1, η E ω hω, η E ω hω ^ 2} : Set (R E)) := by
  exact (Classical.choose_spec (existsUnique_cubicResidueCharacter E ω hω q hq0 hqp hq6)).1.2 x hx |>.1

theorem redq_ρq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) (x : R E ⧸ q) :
    redq E q (ρq E ω hω q hq0 hqp hq6 x) = x ^ cubicResidueExponent E q hq0 := by
  by_cases hx : x = 0
  · subst x
    simp [cubicResidueExponent_pos E q hq0 hqp hq6 |>.ne']
  · exact (Classical.choose_spec (existsUnique_cubicResidueCharacter E ω hω q hq0 hqp hq6)).1.2 x hx |>.2

theorem orderOf_ρq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    orderOf (ρq E ω hω q hq0 hqp hq6) = 3 := by
  letI := residueField E q hq0 hqp
  letI := residueFintype E q hq0
  have hc : ρq E ω hω q hq0 hqp hq6 ^ 3 = 1 := by
    apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    have hm := ρq_mem E ω hω q hq0 hqp hq6 x x.ne_zero
    rcases hm with h | h | h <;> rw [h]
    · simp
    · exact hω.toInteger_isPrimitiveRoot.pow_eq_one
    · rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul,
        hω.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
  have hn : ρq E ω hω q hq0 hqp hq6 ≠ 1 := by
    intro he
    have ha : ∀ x : (R E ⧸ q)ˣ, x ^ cubicResidueExponent E q hq0 = 1 := by
      intro x
      apply Units.ext
      have hr := redq_ρq E ω hω q hq0 hqp hq6 x
      simpa only [he, MulChar.one_apply_coe, map_one, Units.val_pow_eq_pow_val,
        Units.val_one] using hr.symm
    have hd := (FiniteField.forall_pow_eq_one_iff (R E ⧸ q) _).mp ha
    have hp := cubicResidueExponent_pos E q hq0 hqp hq6
    have hl := twice_cubicResidueExponent_lt E q hq0 hqp hq6
    have hle := Nat.le_of_dvd hp hd
    change residueCard E q hq0 - 1 ≤ cubicResidueExponent E q hq0 at hle
    omega
  exact orderOf_eq_prime hc hn

theorem ρq_cube (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    ρq E ω hω q hq0 hqp hq6 ^ 3 = 1 := by
  simpa [orderOf_ρq E ω hω q hq0 hqp hq6] using pow_orderOf_eq_one (ρq E ω hω q hq0 hqp hq6)

theorem ρq_sq_ne_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    ρq E ω hω q hq0 hqp hq6 ^ 2 ≠ 1 := by
  intro h
  have := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_ρq E ω hω q hq0 hqp hq6] at this
  norm_num at this

@[simp] theorem ρq_neg_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    ρq E ω hω q hq0 hqp hq6 (-1) = 1 := by
  exact MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) (ρq_cube E ω hω q hq0 hqp hq6)

noncomputable def ρqC (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (ι : E →+* ℂ) (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) : MulChar (R E ⧸ q) ℂ :=
  (ρq E ω hω q hq0 hqp hq6).ringHomComp (ιR E ι)

theorem ρqC_facts (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (ι : E →+* ℂ) (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    orderOf (ρqC E ω hω ι q hq0 hqp hq6) = 3 ∧
      ρqC E ω hω ι q hq0 hqp hq6 ^ 3 = 1 ∧
      ρqC E ω hω ι q hq0 hqp hq6 ^ 2 ≠ 1 ∧
      ρqC E ω hω ι q hq0 hqp hq6 (-1) = 1 := by
  have hi : Function.Injective (ιR E ι) := ι.injective.comp NumberField.RingOfIntegers.coe_injective
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (orderOf_injective (MulChar.ringHomCompHom (ιR E ι))
      (MulChar.injective_ringHomComp hi) _).trans (orderOf_ρq E ω hω q hq0 hqp hq6)
  · simp only [ρqC, MulChar.ringHomComp_pow, ρq_cube, MulChar.ringHomComp_one]
  · simpa only [ρqC, MulChar.ringHomComp_pow, MulChar.ringHomComp_ne_one_iff hi] using
      ρq_sq_ne_one E ω hω q hq0 hqp hq6
  · simp only [ρqC, MulChar.ringHomComp_apply, ρq_neg_one, map_one]

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Cubic.JacobiNormAndPrimaryCongruence
section








namespace DedekindZetaZeroFree.Eisenstein

private lemma normSq_jacobiSum_self {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hχχ : χ * χ ≠ 1)
    (hchar : ringChar ℂ ≠ ringChar F) :
    Complex.normSq (jacobiSum χ χ) = (Fintype.card F : ℝ) := by
  have hinv : jacobiSum χ⁻¹ χ⁻¹ = star (jacobiSum χ χ) := by
    rw [← MulChar.star_eq_inv χ]
    exact jacobiSum_ringHomComp χ χ (starRingEnd ℂ)
  have H := jacobiSum_mul_jacobiSum_inv hchar hχ hχ hχχ
  rw [hinv] at H
  have hnum : (Complex.normSq (jacobiSum χ χ) : ℂ) = (Fintype.card F : ℂ) := by
    rw [← Complex.mul_conj]
    exact H
  exact Complex.ofReal_injective hnum

noncomputable def Jq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) : R E :=
  letI := residueFintype E q hq0
  jacobiSum (ρq E ω hω q hq0 hqp hq6) (ρq E ω hω q hq0 hqp hq6)

theorem ιR_Jq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (ι : E →+* ℂ) (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    letI := residueFintype E q hq0
    ιR E ι (Jq E ω hω q hq0 hqp hq6) =
      jacobiSum (ρqC E ω hω ι q hq0 hqp hq6) (ρqC E ω hω ι q hq0 hqp hq6) := by
  letI := residueFintype E q hq0
  simp only [Jq, ρqC]
  rw [jacobiSum_ringHomComp]

theorem normSq_Jq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (ι : E →+* ℂ) (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    Complex.normSq (ιR E ι (Jq E ω hω q hq0 hqp hq6)) =
      (residueCard E q hq0 : ℝ) := by
  letI : Field (R E ⧸ q) := residueField E q hq0 hqp
  letI : Fintype (R E ⧸ q) := residueFintype E q hq0
  have hχ : ρqC E ω hω ι q hq0 hqp hq6 ≠ 1 := by
    intro h
    have := (ρqC_facts E ω hω ι q hq0 hqp hq6).1
    rw [h, orderOf_one] at this
    exact absurd this (by norm_num)
  have hχχ : ρqC E ω hω ι q hq0 hqp hq6 * ρqC E ω hω ι q hq0 hqp hq6 ≠ 1 := by
    have := (ρqC_facts E ω hω ι q hq0 hqp hq6).2.2.1
    rwa [pow_two] at this
  have hC : ringChar ℂ = 0 := (CharP.ringChar_zero_iff_CharZero ℂ).mpr inferInstance
  have hchar : ringChar ℂ ≠ ringChar (R E ⧸ q) := by
    rw [hC]
    exact fun h => CharP.ringChar_ne_zero_of_finite (R E ⧸ q) h.symm
  have main := normSq_jacobiSum_self (ρqC E ω hω ι q hq0 hqp hq6) hχ hχχ hchar
  rw [ιR_Jq E ω hω ι q hq0 hqp hq6]
  exact main

theorem absNorm_span_Jq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    Ideal.absNorm (Ideal.span {Jq E ω hω q hq0 hqp hq6}) = residueCard E q hq0 := by
  obtain ⟨ι⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h1 := absNorm_span_eq_normSq E ι (Jq E ω hω q hq0 hqp hq6)
  have h2 := normSq_Jq E ω hω ι q hq0 hqp hq6
  exact Nat.cast_injective (h1.trans h2)

theorem Jq_add_one_mem_m3 (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    Jq E ω hω q hq0 hqp hq6 + 1 ∈ m3 E := by
  letI : Field (R E ⧸ q) := residueField E q hq0 hqp
  letI : Fintype (R E ⧸ q) := residueFintype E q hq0
  obtain ⟨z, _hz, hzJ⟩ :=
    exists_jacobiSum_eq_neg_one_add (F := R E ⧸ q) (R := R E) (n := 3) (by norm_num)
      (ρq_cube E ω hω q hq0 hqp hq6) (ρq_cube E ω hω q hq0 hqp hq6)
      (three_dvd_residueCard_sub_one E q hq0 hqp hq6) hω.toInteger_isPrimitiveRoot
  have hη : (η E ω hω - 1) ^ 2 = -(3 : R E) * η E ω hω := by
    linear_combination eta_sq_add_eta_add_one E ω hω
  have hJq : Jq E ω hω q hq0 hqp hq6 =
      jacobiSum (ρq E ω hω q hq0 hqp hq6) (ρq E ω hω q hq0 hqp hq6) := rfl
  rw [hJq, hzJ, hη]
  exact Ideal.mem_span_singleton.mpr ⟨-(z * η E ω hω), by ring⟩

theorem red3_Jq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    red3 E (Jq E ω hω q hq0 hqp hq6) = -1 := by
  have h := Jq_add_one_mem_m3 E ω hω q hq0 hqp hq6
  have h0 : red3 E (Jq E ω hω q hq0 hqp hq6 + 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_add, map_one] at h0
  exact eq_neg_iff_add_eq_zero.mpr h0

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Cubic.JacobiPrimeReduction
section






namespace DedekindZetaZeroFree.Eisenstein

private theorem sum_power_mul_one_sub_power (k : Type*) [Field k] [Fintype k]
    (a b : ℕ) (h : a + b < Fintype.card k - 1) :
    ∑ x : k, x ^ a * (1 - x) ^ b = 0 := by
  induction b generalizing a with
  | zero =>
      simpa using FiniteField.sum_pow_lt_card_sub_one k a (by simpa using h)
  | succ b ih =>
      calc
        ∑ x : k, x ^ a * (1 - x) ^ (b + 1) =
            (∑ x : k, x ^ a * (1 - x) ^ b) -
              (∑ x : k, x ^ (a + 1) * (1 - x) ^ b) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [pow_succ]
          ring
        _ = 0 := by
          rw [ih a (by omega), ih (a + 1) (by omega), sub_self]

theorem sum_cubic_power_eq_zero (k : Type*) [Field k] [Fintype k]
    (hQ : 3 ∣ Fintype.card k - 1) :
    let d := (Fintype.card k - 1) / 3
    ∑ x : k, x ^ d * (1 - x) ^ d = 0 := by
  have hcard : 1 < Fintype.card k := Fintype.one_lt_card
  have hmul := Nat.div_mul_cancel hQ
  dsimp
  apply sum_power_mul_one_sub_power
  omega

theorem redq_jacobiSum_ρq (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    letI := residueFintype E q hq0
    redq E q
      (jacobiSum (ρq E ω hω q hq0 hqp hq6) (ρq E ω hω q hq0 hqp hq6)) = 0 := by
  letI := residueFintype E q hq0
  letI := residueField E q hq0 hqp
  simp only [jacobiSum, map_sum, map_mul, redq_ρq E ω hω q hq0 hqp hq6]
  exact sum_cubic_power_eq_zero (R E ⧸ q)
    (three_dvd_residueCard_sub_one E q hq0 hqp hq6)

theorem jacobiSum_ρq_mem (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (q : Ideal (R E)) (hq0 : q ≠ ⊥) (hqp : q.IsPrime)
    (hq6 : q ⊔ Ideal.span {(6 : R E)} = ⊤) :
    letI := residueFintype E q hq0
    jacobiSum (ρq E ω hω q hq0 hqp hq6) (ρq E ω hω q hq0 hqp hq6) ∈ q := by
  letI := residueFintype E q hq0
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (redq_jacobiSum_ρq E ω hω q hq0 hqp hq6)

end DedekindZetaZeroFree.Eisenstein

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.EisensteinUnitsModuloThree
section






namespace DedekindZetaZeroFree.Eisenstein

open IsCyclotomicExtension.Rat.Three
private lemma lambda_sq_aux (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3) :
    «λ» E ω hω ^ 2 = -(3 : R E) * η E ω hω := by
  have h := IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hω
  change (η E ω hω)^2 + η E ω hω + 1 = 0 at h
  dsimp [«λ»]
  linear_combination h

private lemma lambda_not_dvd_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3) :
    ¬ «λ» E ω hω ∣ 1 := by
  intro h
  have hn := map_dvd (Algebra.norm ℤ) h
  rw [hω.norm_toInteger_sub_one_of_prime_ne_two' (by decide), map_one] at hn
  norm_num at hn

private lemma lambda_not_dvd_two (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3) :
    ¬ «λ» E ω hω ∣ (2 : R E) := by
  intro h
  have hn := map_dvd (Algebra.norm ℤ) h
  rw [hω.norm_toInteger_sub_one_of_prime_ne_two' (by decide)] at hn
  have hnorm : Algebra.norm ℤ (2 : R E) = (2 : ℤ) ^ Module.finrank ℤ (R E) := by
    simpa using (Algebra.norm_algebraMap (R := ℤ) (S := R E) 2)
  rw [hnorm] at hn
  have hp : Prime (3 : ℤ) := by decide
  have := hp.dvd_of_dvd_pow hn
  norm_num at this

private lemma red3_eq_of_lambda_sq_dvd (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (x y : R E) (h : «λ» E ω hω ^ 2 ∣ x - y) : red3 E x = red3 E y := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply dvd_trans (b := «λ» E ω hω ^ 2) _ h
  rw [lambda_sq_aux]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _

private lemma lambda_sq_dvd_three (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3) :
    «λ» E ω hω ^ 2 ∣ (3 : R E) := by
  rw [lambda_sq_aux]
  have hu := hω.toInteger_isPrimitiveRoot.isUnit (by decide : 3 ≠ 0)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨-v, ?_⟩
  change 3 = -3 * hω.toInteger * -v
  calc
    (3 : R E) = 3 * (hω.toInteger * v) := by rw [hv, mul_one]
    _ = -3 * hω.toInteger * -v := by ring

private lemma exists_unit_residue (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (ω : E) (hω : IsPrimitiveRoot ω 3)
    (x : R E) (hx : «λ» E ω hω ∣ x - 1) :
    ∃ u : (R E)ˣ, red3 E (u : R E) = red3 E x := by
  let e : (R E)ˣ := (hω.toInteger_isPrimitiveRoot.isUnit (by decide : 3 ≠ 0)).unit
  have he : (e : R E) = η E ω hω := rfl
  obtain ⟨b, hb⟩ := hx
  rcases lambda_dvd_or_dvd_sub_one_or_dvd_add_one hω b with h | h | h
  · refine ⟨1, ?_⟩
    symm
    apply red3_eq_of_lambda_sq_dvd E ω hω
    change «λ» E ω hω ^ 2 ∣ x - 1
    rw [hb, pow_two]
    exact mul_dvd_mul_left _ h
  · refine ⟨e, ?_⟩
    rw [he]
    symm
    apply red3_eq_of_lambda_sq_dvd E ω hω
    have hx : x - η E ω hω = «λ» E ω hω * (b - 1) := by
      dsimp [«λ»] at hb ⊢
      linear_combination hb
    rw [hx, pow_two]
    exact mul_dvd_mul_left _ h
  · refine ⟨e ^ 2, ?_⟩
    simp only [Units.val_pow_eq_pow_val, he]
    symm
    apply red3_eq_of_lambda_sq_dvd E ω hω
    have hs := eta_sq hω
    change (η E ω hω)^2 = -η E ω hω - 1 at hs
    have hx : x - η E ω hω ^ 2 = 3 + «λ» E ω hω * (b + 1) := by
      dsimp [«λ»] at hb ⊢
      linear_combination hb - hs
    rw [hx]
    exact dvd_add (lambda_sq_dvd_three E ω hω)
      (by simpa [pow_two] using mul_dvd_mul_left («λ» E ω hω) h)

private lemma lift_unit_residue (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (x : R E) (hx : IsUnit (red3 E x)) :
    ∃ u : (R E)ˣ, red3 E (u : R E) = red3 E x := by
  obtain ⟨ω, hω⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ E
    (Set.mem_singleton 3) (by decide : 3 ≠ 0)
  have hnot : ¬ «λ» E ω hω ∣ x := by
    intro h
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hzmem : x * z - 1 ∈ m3 E := by
      apply Ideal.Quotient.eq.mp
      simpa only [map_mul, map_one] using hy
    have hz : (3 : R E) ∣ x * z - 1 := Ideal.mem_span_singleton.mp hzmem
    have hd := dvd_trans hω.toInteger_sub_one_dvd_prime' hz
    exact lambda_not_dvd_one E ω hω
      (by convert dvd_sub (dvd_mul_of_dvd_left h z) hd using 1; ring)
  rcases lambda_dvd_or_dvd_sub_one_or_dvd_add_one hω x with h | h | h
  · contradiction
  · exact exists_unit_residue E ω hω x h
  · have hneg : «λ» E ω hω ∣ -x - 1 := by
      simpa only [neg_add_rev, sub_eq_add_neg, add_comm] using h.neg_right
    obtain ⟨u, hu⟩ := exists_unit_residue E ω hω (-x) hneg
    refine ⟨-u, ?_⟩
    simpa using congrArg Neg.neg hu

private lemma kernel_trivial (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (u : (R E)ˣ)
    (hu : red3 E (u : R E) = 1) : u = 1 := by
  obtain ⟨ω, hω⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ E
    (Set.mem_singleton 3) (by decide : 3 ≠ 0)
  have hdmem : (u : R E) - 1 ∈ m3 E := by
    apply Ideal.Quotient.eq.mp
    simpa only [map_one] using hu
  have hd : (3 : R E) ∣ (u : R E) - 1 := Ideal.mem_span_singleton.mp hdmem
  have hsq := dvd_trans (lambda_sq_dvd_three E ω hω) hd
  rcases eq_one_or_neg_one_of_unit_of_congruent hω u ⟨1, by simpa using hsq⟩ with h | h
  · exact h
  · exfalso
    have hd' : «λ» E ω hω ∣ (2 : R E) := by
      have := dvd_trans hω.toInteger_sub_one_dvd_prime' hd
      rw [h, Units.val_neg, Units.val_one] at this
      convert this.neg_right using 1 <;> ring
    exact lambda_not_dvd_two E ω hω hd'

theorem red3_units_bijective (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] :
    Function.Bijective (Units.map (red3 E).toMonoidHom) := by
  constructor
  · intro u v huv
    have hk : red3 E ((u * v⁻¹ : (R E)ˣ) : R E) = 1 := by
      have hm := congrArg Units.val huv
      change red3 E (u : R E) = red3 E (v : R E) at hm
      simp only [Units.val_mul, map_mul, hm]
      exact (Units.map (red3 E).toMonoidHom v).mul_inv
    have := kernel_trivial E (u * v⁻¹) hk
    exact mul_inv_eq_one.mp this
  · intro v
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (v : R E ⧸ m3 E)
    have hunit : IsUnit (red3 E x) := by rw [hx]; exact v.isUnit
    obtain ⟨u, hu⟩ := lift_unit_residue E x hunit
    exact ⟨u, Units.ext (hu.trans hx)⟩

theorem existsUnique_unit_mul_red3_eq_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (x : R E) (hx : IsUnit (red3 E x)) :
    ∃! u : (R E)ˣ, red3 E ((u : R E) * x) = 1 := by
  classical
  let v := hx.unit
  obtain ⟨u, hu⟩ := (red3_units_bijective E).surjective v⁻¹
  refine ⟨u, ?_, ?_⟩
  · have hv := congrArg Units.val hu
    change red3 E ((u : R E) * x) = 1
    change red3 E (u : R E) = (↑v⁻¹ : R E ⧸ m3 E) at hv
    rw [map_mul, hv, ← hx.unit_spec]
    exact Units.inv_mul v
  · intro u' hu'
    apply (red3_units_bijective E).injective
    apply Units.ext
    have : red3 E (u' : R E) * (v : R E ⧸ m3 E) = 1 := by
      simpa [v] using hu'
    have h' : red3 E (u' : R E) = (v⁻¹ : (R E ⧸ m3 E)ˣ) := by
      simpa [mul_assoc] using congrArg (fun y : R E ⧸ m3 E => y * (↑v⁻¹ : R E ⧸ m3 E)) this
    exact h'.trans (congrArg Units.val hu).symm

theorem unit_eq_one_of_red3_eq_one (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (u : (R E)ˣ)
    (hu : red3 E (u : R E) = 1) : u = 1 := by
  apply (red3_units_bijective E).injective
  apply Units.ext
  simpa using hu

theorem isUnit_red3_iff_span_sup_m3_eq_top (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {3} ℚ E] (x : R E) :
    IsUnit (red3 E x) ↔ Ideal.span {x} ⊔ m3 E = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_iff_exists]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hz : x * z - 1 ∈ m3 E := by
      apply Ideal.Quotient.eq.mp
      simpa only [map_mul, map_one] using hy
    refine ⟨x * z, Ideal.mem_span_singleton.mpr (dvd_mul_right x z),
      -(x * z - 1), (m3 E).neg_mem hz, ?_⟩
    ring
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ha
    apply IsUnit.of_mul_eq_one (red3 E z)
    have h := congrArg (red3 E) hab
    simpa only [map_add, map_mul, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hb,
      add_zero] using h

end DedekindZetaZeroFree.Eisenstein

end
