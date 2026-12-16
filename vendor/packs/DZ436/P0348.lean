-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0171
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeFractionalIdeal
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralIdealClasses
public import DZ436.P0331
public import DZ436.P0261
public import DZ436.P0327

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.WeightedFractionalCharacter
section







open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem weightedFractionalCharacter
    (K : Type) [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℂˣ) :
    ∃ H : ClassFieldTheory.NumberFieldFractionalIdealGroup K →* ℂˣ,
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        H (ClassFieldTheory.finitePrimeFractionalIdeal v) = w v := by
  classical

  let primeWeightHom (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      Multiplicative ℤ →* ℂˣ :=
    MonoidHom.mk' (fun n : Multiplicative ℤ => w v ^ n.toAdd)
      (fun m n => by simp only [toAdd_mul, zpow_add])

  let E : Multiplicative (IsDedekindDomain.HeightOneSpectrum (𝓞 K) →₀ ℤ) →* ℂˣ :=
    MonoidHom.mk' (fun exps => exps.toAdd.prod fun v n => primeWeightHom v (Multiplicative.ofAdd n))
      (fun a b => Finsupp.prod_hom_add_index (fun v => primeWeightHom v))
  refine ⟨E.comp ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv.symm.toMonoidHom, ?_⟩
  intro v

  have hfac : ClassFieldTheory.NumberFieldFractionalIdealGroup.factorization
      (Multiplicative.ofAdd (Finsupp.single v (1 : ℤ))) =
      ClassFieldTheory.finitePrimeFractionalIdeal v := by
    apply Units.ext
    rw [ClassFieldTheory.NumberFieldFractionalIdealGroup.factorization_val]
    simp only [toAdd_ofAdd]
    rw [Finsupp.prod_single_index (by simp only [zpow_zero])]
    simp [ClassFieldTheory.finitePrimeFractionalIdeal]
  have hsingle : ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv
      (Multiplicative.ofAdd (Finsupp.single v (1 : ℤ))) =
      ClassFieldTheory.finitePrimeFractionalIdeal v := hfac
  show E (ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv.symm
    (ClassFieldTheory.finitePrimeFractionalIdeal v)) = w v
  rw [← hsingle, MulEquiv.symm_apply_apply]
  show Finsupp.prod (Finsupp.single v (1 : ℤ))
    (fun v n => primeWeightHom v (Multiplicative.ofAdd n)) = w v
  rw [Finsupp.prod_single_index (by simp [primeWeightHom])]
  simp [primeWeightHom]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.PrimeDetermination
section







open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem rayCharacterIntegralPrimeReduction
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (H : ClassFieldTheory.NumberFieldFractionalIdealGroup K →* ℂˣ)
    (hprime : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      χ v.asIdeal ≠ 0 →
        (H (ClassFieldTheory.finitePrimeFractionalIdeal v) : ℂ) = χ v.asIdeal) :
    ∀ I : Ideal (𝓞 K), χ I ≠ 0 →
      ∀ J : ClassFieldTheory.NumberFieldFractionalIdealGroup K,
        (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) →
        (H J : ℂ) = χ I := by
  classical
  let P : Ideal (𝓞 K) → Prop := fun I =>
    χ I ≠ 0 → ∀ J : ClassFieldTheory.NumberFieldFractionalIdealGroup K,
      (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) →
      (H J : ℂ) = χ I
  have hP : ∀ I, P I := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?h0 ?hunit ?hstep
    · intro hzero
      exact absurd ((χ.eq_zero_iff' 0).mpr (Or.inl rfl)) hzero
    · intro x hx hxne J hJ
      have hxtop : x = ⊤ := Ideal.isUnit_iff.mp hx
      have hJone : J = 1 := Units.ext (by
        rw [hJ, hxtop, FractionalIdeal.coeIdeal_top, Units.val_one])
      rw [hJone, map_one, hxtop]
      simp [χ.map_top']
    · intro a p ha0 hp hPa hne J hJ
      rw [χ.map_mul'] at hne
      have hpne : χ p ≠ 0 := fun h => hne (by rw [h, zero_mul])
      have hane : χ a ≠ 0 := fun h => hne (by rw [h, mul_zero])
      have hp0 : p ≠ 0 := hp.ne_zero
      have hprime_p : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hprime_p, hp0⟩
      let A : ClassFieldTheory.NumberFieldFractionalIdealGroup K :=
        Units.mk0 (a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
          (FractionalIdeal.coeIdeal_ne_zero.mpr ha0)
      have hAval : (A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        simp only [A, Units.val_mk0]
      have hJA : J = ClassFieldTheory.finitePrimeFractionalIdeal v * A := by
        apply Units.ext
        rw [Units.val_mul, hAval, hJ, FractionalIdeal.coeIdeal_mul]
        congr 1
      rw [hJA, map_mul, Units.val_mul, hprime v hpne, hPa hane A hAval, χ.map_mul']
  exact fun I hI J hJ => hP I hI J hJ

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.FractionalIdealCharacterExtension
section








open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem rayFractionalCharacterExtension
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) :
    let μ := narrowIdealModulus K m hm
    let P := ClassFieldTheory.rayClassPrimeToIdeals μ
    let F := FractionalIdeal (nonZeroDivisors (𝓞 K)) K
    ∃ f : P →* ℂˣ,
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → I ⊔ m = ⊤ →
        ∀ J : P,
          ((J : ClassFieldTheory.NumberFieldFractionalIdealGroup K) : F) =
            (I : F) →
          (f J : ℂ) = χ I := by
  classical
  let P := ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus K m hm)
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℂˣ :=
    fun v => if h : χ v.asIdeal ≠ 0 then Units.mk0 (χ v.asIdeal) h else 1
  obtain ⟨H, hH⟩ := weightedFractionalCharacter K w
  refine ⟨H.comp P.subtype, ?_⟩
  intro I hI hcop J hJ
  have hprime : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      χ v.asIdeal ≠ 0 →
        (H (ClassFieldTheory.finitePrimeFractionalIdeal v) : ℂ) = χ v.asIdeal := by
    intro v hv
    rw [hH v]
    simp only [w, dif_pos hv, Units.val_mk0]
  have hchi : χ I ≠ 0 := by
    intro h0
    rcases (χ.eq_zero_iff' I).mp h0 with h | h
    · exact hI h
    · exact h hcop
  have hred := rayCharacterIntegralPrimeReduction K m χ H hprime I hchi
    (rayIdealFractionalIdeal K I hI)
    (by rw [rayIdealFractionalIdeal_coe])
  have hJeq : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup K) =
      rayIdealFractionalIdeal K I hI := by
    apply Units.ext
    rw [rayIdealFractionalIdeal_coe]
    exact hJ
  change (H (J : ClassFieldTheory.NumberFieldFractionalIdealGroup K) : ℂ) = χ I
  rw [hJeq]
  exact hred

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.CosetSignsAndNorms
section






noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable (K : Type) [Field K] [NumberField K]

abbrev RealPlaces := {v : NumberField.InfinitePlace K // v.IsReal}

def realEmbedding (v : RealPlaces K) : K →+* ℝ :=
  NumberField.InfinitePlace.embedding_of_isReal v.property

def TotallyPositive (α : 𝓞 K) : Prop :=
  ∀ φ : K →+* ℝ, 0 < φ (α : K)

structure Data where
  m : Ideal (𝓞 K)
  modulus_ne_bot : m ≠ ⊥
  a : Ideal (𝓞 K)
  ideal_ne_bot : a ≠ ⊥
  coprime : a ⊔ m = ⊤
  b : 𝓞 K
  basepoint_mem : b ∈ a
  basepoint_congruent_one : b - 1 ∈ m

def IsRayUnit (m : Ideal (𝓞 K)) (u : (𝓞 K)ˣ) : Prop :=
  (u : 𝓞 K) - 1 ∈ m ∧ TotallyPositive K (u : 𝓞 K)

theorem isRayUnit_one (m : Ideal (𝓞 K)) : IsRayUnit K m 1 := by
  constructor
  · simp
  · intro φ
    simp

theorem isRayUnit_mul (m : Ideal (𝓞 K)) (u v : (𝓞 K)ˣ)
    (hu : IsRayUnit K m u) (hv : IsRayUnit K m v) :
    IsRayUnit K m (u * v) := by
  constructor
  · change (u : 𝓞 K) * (v : 𝓞 K) - 1 ∈ m
    have h := m.add_mem (m.mul_mem_left (u : 𝓞 K) hv.1) hu.1
    convert h using 1 <;> ring
  · intro φ
    simpa only [Units.val_mul, map_mul] using mul_pos (hu.2 φ) (hv.2 φ)

theorem isRayUnit_inv (m : Ideal (𝓞 K)) (u : (𝓞 K)ˣ)
    (hu : IsRayUnit K m u) : IsRayUnit K m u⁻¹ := by
  constructor
  · have h := m.neg_mem (m.mul_mem_left (↑u⁻¹ : 𝓞 K) hu.1)
    convert h using 1
    rw [mul_sub, Units.inv_mul, mul_one]
    ring
  · intro φ
    have hprod : φ ((↑u⁻¹ : 𝓞 K) : K) * φ ((↑u : 𝓞 K) : K) = 1 := by
      rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    have hp := hu.2 φ
    nlinarith

def positiveRayUnits (m : Ideal (𝓞 K)) : Subgroup (𝓞 K)ˣ where
  carrier := {u | IsRayUnit K m u}
  one_mem' := isRayUnit_one K m
  mul_mem' := fun hu hv => isRayUnit_mul K m _ _ hu hv
  inv_mem' := fun hu => isRayUnit_inv K m _ hu

abbrev U (m : Ideal (𝓞 K)) := positiveRayUnits K m

variable {K}

def C (D : Data K) : Set (𝓞 K) := {α | α - D.b ∈ D.a * D.m}

def Cnonzero (D : Data K) : Set (𝓞 K) := C D \ {0}

abbrev Cx (D : Data K) := {α : 𝓞 K // α ∈ Cnonzero D}

theorem mem_C_iff (D : Data K) (α : 𝓞 K) :
    α ∈ C D ↔ α ∈ D.a ∧ α - 1 ∈ D.m := by
  change α - D.b ∈ D.a * D.m ↔ _
  rw [Ideal.mul_eq_inf_of_coprime D.coprime]
  constructor
  · intro h
    constructor
    · have := D.a.add_mem h.1 D.basepoint_mem
      simpa using this
    · have := D.m.add_mem h.2 D.basepoint_congruent_one
      convert this using 1 <;> ring
  · rintro ⟨ha, hm⟩
    constructor
    · exact D.a.sub_mem ha D.basepoint_mem
    · change α - D.b ∈ D.m
      have := D.m.sub_mem hm D.basepoint_congruent_one
      convert this using 1 <;> ring

@[simp] theorem mem_Cnonzero_iff (D : Data K) (α : 𝓞 K) :
    α ∈ Cnonzero D ↔ α ∈ C D ∧ α ≠ 0 := by
  simp [Cnonzero]

theorem rayUnit_mul_mem_Cnonzero (D : Data K) (u : U K D.m) (α : Cx D) :
    (u.val : 𝓞 K) * α.val ∈ Cnonzero D := by
  obtain ⟨hc, hn⟩ := (mem_Cnonzero_iff D α.val).mp α.property
  obtain ⟨ha, hm⟩ := (mem_C_iff D α.val).mp hc
  apply (mem_Cnonzero_iff D _).mpr
  refine ⟨(mem_C_iff D _).mpr ⟨D.a.mul_mem_left _ ha, ?_⟩,
    mul_ne_zero u.val.ne_zero hn⟩
  have hu : IsRayUnit K D.m u.val := u.property
  have := D.m.add_mem (D.m.mul_mem_left (u.val : 𝓞 K) hm) hu.1
  convert this using 1 <;> ring

instance rayUnitMulAction (D : Data K) : MulAction (U K D.m) (Cx D) where
  smul u α := ⟨(u.val : 𝓞 K) * α.val, rayUnit_mul_mem_Cnonzero D u α⟩
  one_smul α := by
    apply Subtype.ext
    change (1 : 𝓞 K) * α.val = α.val
    exact one_mul _
  mul_smul u v α := by
    apply Subtype.ext
    change ((u.val : 𝓞 K) * (v.val : 𝓞 K)) * α.val =
      (u.val : 𝓞 K) * ((v.val : 𝓞 K) * α.val)
    exact mul_assoc _ _ _

@[simp] theorem smul_val (D : Data K) (u : U K D.m) (α : Cx D) :
    (u • α).val = (u.val : 𝓞 K) * α.val := rfl

abbrev orbitSetoid (D : Data K) : Setoid (Cx D) :=
  MulAction.orbitRel (U K D.m) (Cx D)

abbrev X (D : Data K) := Quotient (orbitSetoid D)

def orbitMk (D : Data K) (α : Cx D) : X D := Quotient.mk (orbitSetoid D) α

theorem totallyPositive_smul (D : Data K) (u : U K D.m) (α : Cx D) :
    TotallyPositive K (u • α).val ↔ TotallyPositive K α.val := by
  have hu : IsRayUnit K D.m u.val := u.property
  constructor
  · intro h φ
    have hp := hu.2 φ
    have hmul := h φ
    simp only [smul_val, map_mul] at hmul
    exact (mul_pos_iff_of_pos_left hp).mp hmul
  · intro h φ
    simpa only [smul_val, map_mul] using mul_pos (hu.2 φ) (h φ)

def IsPositive (D : Data K) : X D → Prop :=
  Quotient.lift (fun α : Cx D => TotallyPositive K α.val) (by
    intro α β h
    obtain ⟨u, hu⟩ := h
    exact propext (hu ▸ totallyPositive_smul D u β))

def positiveOrbits (D : Data K) : Set (X D) := {x | IsPositive D x}

abbrev Xpos (D : Data K) := {x : X D // x ∈ positiveOrbits D}

def elementIdeal (D : Data K) (α : Cx D) : Ideal (𝓞 K) :=
  Ideal.span {α.val} / D.a

theorem elementIdeal_fractionalImage (D : Data K) (α : Cx D) :
    (elementIdeal D α : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      (Ideal.span {α.val} : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
        (D.a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)⁻¹ := by
  have ha : α.val ∈ D.a := ((mem_C_iff D α.val).mp
    ((mem_Cnonzero_iff D α.val).mp α.property).1).1
  have hspan : Ideal.span {α.val} ≤ D.a := Ideal.span_le.mpr (by simpa)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hspan
  have ha' : (D.a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr D.ideal_ne_bot
  have hquot : (D.a * J) / D.a = J := by
    apply le_antisymm
    · have h : ((D.a * J) / D.a) * D.a ≤ D.a * J :=
        Submodule.le_div_iff_mul_le.mp le_rfl
      have hc := (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr h
      rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
        mul_comm (D.a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)] at hc
      exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mp
        ((mul_le_mul_iff_left₀ (pos_iff_ne_zero.mpr ha')).mp hc)
    · apply Submodule.le_div_iff_mul_le.mpr
      rw [mul_comm]
  unfold elementIdeal
  rw [hJ, hquot, FractionalIdeal.coeIdeal_mul, mul_comm
    (D.a : FractionalIdeal (nonZeroDivisors (𝓞 K)) K),
    mul_assoc, mul_inv_cancel₀ ha', mul_one]

def representativeSign (δ : Finset (RealPlaces K)) (α : 𝓞 K) : ℝ :=
  ∏ v ∈ δ, Real.sign (realEmbedding K v (α : K))

theorem representativeSign_smul (D : Data K) (δ : Finset (RealPlaces K))
    (u : U K D.m) (α : Cx D) :
    representativeSign δ (u • α).val = representativeSign δ α.val := by
  unfold representativeSign
  apply Finset.prod_congr rfl
  intro v hv
  simp only [smul_val, map_mul]
  have hu : IsRayUnit K D.m u.val := u.property
  have hp := hu.2 (realEmbedding K v)
  rcases lt_trichotomy (realEmbedding K v (α.val : K)) 0 with hn | hz | hn
  · rw [Real.sign_of_neg hn, Real.sign_of_neg (mul_neg_of_pos_of_neg hp hn)]
  · rw [hz, mul_zero]
  · rw [Real.sign_of_pos hn, Real.sign_of_pos (mul_pos hp hn)]

def signδ (D : Data K) (δ : Finset (RealPlaces K)) : X D → ℝ :=
  Quotient.lift (fun α : Cx D => representativeSign δ α.val) (by
    intro α β h
    obtain ⟨u, hu⟩ := h
    exact hu ▸ representativeSign_smul D δ u β)

def representativeNormWeight (D : Data K) (α : 𝓞 K) : ℝ :=
  |(Algebra.norm ℚ (α : K) : ℝ)| / (Ideal.absNorm D.a : ℝ)

theorem abs_norm_unit (u : (𝓞 K)ˣ) :
    |(Algebra.norm ℚ ((u : 𝓞 K) : K) : ℝ)| = 1 := by
  rw [← Rat.cast_abs, NumberField.Units.norm K u, Rat.cast_one]

theorem representativeNormWeight_smul (D : Data K) (u : U K D.m) (α : Cx D) :
    representativeNormWeight D (u • α).val = representativeNormWeight D α.val := by
  unfold representativeNormWeight
  simp only [smul_val, map_mul, Rat.cast_mul, abs_mul, abs_norm_unit, one_mul]

def normWeight (D : Data K) : X D → ℝ :=
  Quotient.lift (fun α : Cx D => representativeNormWeight D α.val) (by
    intro α β h
    obtain ⟨u, hu⟩ := h
    exact hu ▸ representativeNormWeight_smul D u β)

@[simp] theorem isPositive_orbitMk (D : Data K) (α : Cx D) :
    IsPositive D (orbitMk D α) ↔ TotallyPositive K α.val := Iff.rfl

@[simp] theorem signδ_orbitMk (D : Data K) (δ : Finset (RealPlaces K)) (α : Cx D) :
    signδ D δ (orbitMk D α) = representativeSign δ α.val := rfl

@[simp] theorem normWeight_orbitMk (D : Data K) (α : Cx D) :
    normWeight D (orbitMk D α) = representativeNormWeight D α.val := rfl

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.RayUnitFiniteIndex
section






noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable (K : Type) [Field K] [NumberField K]

def rayUnitRealSign (u : (𝓞 K)ˣ) (v : RealPlaces K) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if 0 < realEmbedding K v ((u : 𝓞 K) : K) then 0 else 1)

theorem rayUnitRealSign_one (v : RealPlaces K) :
    rayUnitRealSign K 1 v = 1 := by
  simp [rayUnitRealSign]

theorem rayUnitRealSign_mul (u w : (𝓞 K)ˣ) (v : RealPlaces K) :
    rayUnitRealSign K (u * w) v = rayUnitRealSign K u v * rayUnitRealSign K w v := by
  have hu : realEmbedding K v ((u : 𝓞 K) : K) ≠ 0 :=
    ((u.isUnit.map (algebraMap (𝓞 K) K)).map (realEmbedding K v)).ne_zero
  have hw : realEmbedding K v ((w : 𝓞 K) : K) ≠ 0 :=
    ((w.isUnit.map (algebraMap (𝓞 K) K)).map (realEmbedding K v)).ne_zero
  unfold rayUnitRealSign
  simp only [Units.val_mul, map_mul]
  by_cases hp : 0 < realEmbedding K v ((u : 𝓞 K) : K)
  · by_cases hq : 0 < realEmbedding K v ((w : 𝓞 K) : K)
    · simp [hp, hq, mul_pos hp hq]
    · have hn := lt_of_le_of_ne (le_of_not_gt hq) hw
      simp [hp, hq, not_lt_of_gt (mul_neg_of_pos_of_neg hp hn)]
  · have hn := lt_of_le_of_ne (le_of_not_gt hp) hu
    by_cases hq : 0 < realEmbedding K v ((w : 𝓞 K) : K)
    · simp [hp, hq, not_lt_of_gt (mul_neg_of_neg_of_pos hn hq)]
    · have hn' := lt_of_le_of_ne (le_of_not_gt hq) hw
      simp only [hp, hq, mul_pos_of_neg_of_neg hn hn', if_true, if_false]
      change (0 : ZMod 2) = 1 + 1
      decide

def rayUnitSigns : (𝓞 K)ˣ →* (RealPlaces K → Multiplicative (ZMod 2)) where
  toFun := rayUnitRealSign K
  map_one' := funext (rayUnitRealSign_one K)
  map_mul' u w := funext (rayUnitRealSign_mul K u w)

def rayUnitResidueSign (m : Ideal (𝓞 K)) :
    (𝓞 K)ˣ →* (𝓞 K ⧸ m)ˣ × (RealPlaces K → Multiplicative (ZMod 2)) :=
  (Units.map (Ideal.Quotient.mk m).toMonoidHom).prod (rayUnitSigns K)

private theorem realPlaces_totallyPositive (α : 𝓞 K) :
    (∀ v : RealPlaces K, 0 < realEmbedding K v (α : K)) ↔ TotallyPositive K α := by
  constructor
  · intro h φ
    let ψ : K →+* ℂ := Complex.ofRealHom.comp φ
    have hψ : NumberField.ComplexEmbedding.IsReal ψ := by
      ext x
      simp [ψ]
    let v : RealPlaces K :=
      ⟨NumberField.InfinitePlace.mk ψ, NumberField.InfinitePlace.isReal_mk_iff.mpr hψ⟩
    have he : realEmbedding K v (α : K) = φ (α : K) := by
      apply Complex.ofReal_injective
      rw [realEmbedding, NumberField.InfinitePlace.embedding_of_isReal_apply]
      change NumberField.InfinitePlace.embedding (NumberField.InfinitePlace.mk ψ) (α : K) = _
      rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal hψ]
      rfl
    exact he ▸ h v
  · intro h v
    exact h (realEmbedding K v)

theorem rayUnitResidueSign_ker (m : Ideal (𝓞 K)) :
    (rayUnitResidueSign K m).ker = positiveRayUnits K m := by
  ext u
  change rayUnitResidueSign K m u = 1 ↔ IsRayUnit K m u
  have hsign : rayUnitSigns K u = 1 ↔ TotallyPositive K (u : 𝓞 K) := by
    rw [← realPlaces_totallyPositive K]
    change (fun v => rayUnitRealSign K u v) = (fun _ => 1) ↔ _
    rw [funext_iff]
    apply forall_congr'
    intro v
    unfold rayUnitRealSign
    by_cases h : 0 < realEmbedding K v ((u : 𝓞 K) : K)
    · simp [h]
    · simp only [h, if_false]
      change (1 : ZMod 2) = 0 ↔ False
      decide
  have hres : Units.map (Ideal.Quotient.mk m).toMonoidHom u = 1 ↔
      (u : 𝓞 K) - 1 ∈ m := by
    rw [← Units.val_inj]
    change Ideal.Quotient.mk m (u : 𝓞 K) = 1 ↔ _
    rw [← map_one (Ideal.Quotient.mk m), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change (Units.map (Ideal.Quotient.mk m).toMonoidHom u, rayUnitSigns K u) = (1, 1) ↔ _
  rw [Prod.mk.injEq, hres, hsign]
  rfl

theorem finite_rayUnit_quotient (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    Finite ((𝓞 K)ˣ ⧸ positiveRayUnits K m) := by
  letI : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  rw [← rayUnitResidueSign_ker K m]
  exact Finite.of_equiv (rayUnitResidueSign K m).range
    (QuotientGroup.quotientKerEquivRange (rayUnitResidueSign K m)).symm

theorem positiveRayUnits_finiteIndex (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    (positiveRayUnits K m).FiniteIndex := by
  letI := finite_rayUnit_quotient K m hm
  exact Subgroup.finiteIndex_of_finite_quotient

theorem exists_pos_pow_mem_positiveRayUnits
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (u : (𝓞 K)ˣ) :
    ∃ k : ℕ, 0 < k ∧ u ^ k ∈ positiveRayUnits K m := by
  obtain ⟨k, hk, _, hmem⟩ := (positiveRayUnits K m).exists_pow_mem_of_index_ne_zero
    (positiveRayUnits_finiteIndex K m hm).index_ne_zero u
  exact ⟨k, hk, hmem⟩

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RayParityKernels
section







noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity

variable (K : Type) [Field K] [NumberField K]

def gδ (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K) : ℂ :=
  (∏ v ∈ δ, (Theta.traceRealCoordinateCLM K v x : ℂ)) *
    Theta.latticeGaussian Real.pi x

theorem traceRealCoordinateCLM_eq_traceToMixed
    (v : RayCoset.RealPlaces K) (x : euclidean.mixedSpace K) :
    Theta.traceRealCoordinateCLM K v x = (Theta.traceToMixed K x).1 v := rfl

@[simp] theorem traceRealCoordinateCLM_traceEmbedding
    (v : RayCoset.RealPlaces K) (α : K) :
    Theta.traceRealCoordinateCLM K v (Theta.traceEmbedding K α) =
      RayCoset.realEmbedding K v α := by
  change (Theta.traceToMixed K (Theta.traceEmbedding K α)).1 v = _
  simp only [Theta.traceEmbedding, ContinuousLinearEquiv.apply_symm_apply]
  exact mixedEmbedding.mixedEmbedding_apply_isReal K α v

def Q (q : InfinitePlace K → ℝ) (x : euclidean.mixedSpace K) :
    euclidean.mixedSpace K :=
  (Theta.traceToMixed K).symm
    (mixedSpaceOfRealSpace q * Theta.traceToMixed K x)

theorem Q_eq_traceRadialScale (q : InfinitePlace K → ℝ)
    (hq : ∀ v, q v ≠ 0) (x : euclidean.mixedSpace K) :
    Q K q x = Theta.traceRadialScale K q hq x := by
  apply (Theta.traceToMixed K).injective
  simp only [Q, ContinuousLinearEquiv.apply_symm_apply,
    Theta.traceToMixed_traceRadialScale]

def εδ (δ : Finset (RayCoset.RealPlaces K)) : ℂ :=
  (-Complex.I) ^ δ.card

def κδ (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) : ℂ :=
  ((2 : ℂ) ^ nrRealPlaces K)⁻¹ * ((4 : ℂ) ^ nrComplexPlaces K)⁻¹ *
    (∏ v : RayCoset.RealPlaces K,
      Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) *
    (Complex.Gammaℂ s) ^ nrComplexPlaces K

def hδ (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) : ℂ :=
  (2 : ℂ) ^ nrRealPlaces K * (4 : ℂ) ^ nrComplexPlaces K *
    (∏ v : RayCoset.RealPlaces K,
      (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) *
    ((Complex.Gammaℂ s)⁻¹) ^ nrComplexPlaces K

end DedekindZetaZeroFree.AbelianQuotient.RayParity

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.RayUnitLogLattice
section








noncomputable section

open scoped NumberField Classical
open NumberField Module

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable (K : Type) [Field K] [NumberField K]

def weightedLogSum : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v : InfinitePlace K, (InfinitePlace.mult v : ℝ) • LinearMap.proj v

def logHyperplane : Submodule ℝ (InfinitePlace K → ℝ) :=
  LinearMap.ker (weightedLogSum K)

def logAbs : Additive ((𝓞 K)ˣ) →ₗ[ℤ] logHyperplane K :=
  ({ toFun := fun u => ⟨fun v => Real.log (v (u.toMul : K)), by
       simpa [logHyperplane, weightedLogSum] using
         NumberField.Units.sum_mult_mul_log u.toMul⟩
     map_zero' := by
       apply Subtype.ext
       funext v
       simp
     map_add' := by
       intro u w
       apply Subtype.ext
       funext v
       simp [Real.log_mul] } : Additive ((𝓞 K)ˣ) →+ logHyperplane K).toIntLinearMap

@[simp] theorem logAbs_apply (u : Additive ((𝓞 K)ˣ)) (v : InfinitePlace K) :
    (logAbs K u).val v = Real.log (v (u.toMul : K)) := rfl

def fullUnitLogLattice : Submodule ℤ (logHyperplane K) :=
  LinearMap.range (logAbs K)

def rayUnitLogEmbedding (m : Ideal (𝓞 K)) :
    Additive (U K m) →ₗ[ℤ] logHyperplane K :=
  (logAbs K).comp ((positiveRayUnits K m).subtype.toAdditive.toIntLinearMap)

def rayUnitLogLattice (m : Ideal (𝓞 K)) : Submodule ℤ (logHyperplane K) :=
  LinearMap.range (rayUnitLogEmbedding K m)

open NumberField.Units.dirichletUnitTheorem NumberField.Units

 def coords : logHyperplane K →ₗ[ℝ] logSpace K where
  toFun h v := (InfinitePlace.mult v.val : ℝ) * h.val v.val
  map_add' h g := by ext v; simp [mul_add]
  map_smul' r h := by ext v; simp [mul_left_comm]
private theorem sum_h (h : logHyperplane K) :
    ∑ v, (InfinitePlace.mult v : ℝ) * h.val v = 0 := by
  simpa [logHyperplane, weightedLogSum] using h.property
 theorem coords_injective : Function.Injective (coords K) := by
  intro h g he
  apply Subtype.ext
  funext v
  by_cases hv : v = w₀
  · have hs := sum_h K h
    have ht := sum_h K g
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hs ht
    have hsum : (∑ w : {w : InfinitePlace K // w ≠ w₀},
        (InfinitePlace.mult w.val : ℝ) * h.val w.val) =
        ∑ w : {w : InfinitePlace K // w ≠ w₀},
          (InfinitePlace.mult w.val : ℝ) * g.val w.val :=
      congrArg (fun x : logSpace K => ∑ w, x w) he
    rw [hsum] at hs
    have heq : (InfinitePlace.mult (w₀ : InfinitePlace K) : ℝ) * h.val w₀ =
        (InfinitePlace.mult (w₀ : InfinitePlace K) : ℝ) * g.val w₀ := by linarith
    subst v
    exact mul_left_cancel₀ InfinitePlace.mult_coe_ne_zero heq
  · have hh := congrFun he ⟨v, hv⟩
    exact mul_left_cancel₀ InfinitePlace.mult_coe_ne_zero hh
 theorem coords_surjective : Function.Surjective (coords K) := by
  intro x
  let h : InfinitePlace K → ℝ := fun v =>
    if hv : v = w₀ then -(∑ w, x w) / (InfinitePlace.mult v : ℝ)
    else x ⟨v, hv⟩ / (InfinitePlace.mult v : ℝ)
  have hh : h ∈ logHyperplane K := by
    change weightedLogSum K h = 0
    simp only [weightedLogSum, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
    simp only [h, dif_pos rfl, mul_div_cancel₀ _ InfinitePlace.mult_coe_ne_zero]
    have hs : (∑ v : {v : InfinitePlace K // v ≠ w₀},
        (InfinitePlace.mult v.val : ℝ) *
          if hv : v.val = w₀ then -(∑ w, x w) / (InfinitePlace.mult v.val : ℝ)
          else x ⟨v.val, hv⟩ / (InfinitePlace.mult v.val : ℝ)) = ∑ v, x v := by
      apply Finset.sum_congr rfl
      intro v _
      simp [v.property, mul_div_cancel₀, InfinitePlace.mult_coe_ne_zero]
    rw [hs]
    exact neg_add_cancel _
  refine ⟨⟨h, hh⟩, ?_⟩
  ext v
  simp [coords, h, v.property, InfinitePlace.mult_coe_ne_zero, mul_div_cancel₀]
 def coordEquiv : logHyperplane K ≃ₗ[ℝ] logSpace K :=
  LinearEquiv.ofBijective (coords K) ⟨coords_injective K, coords_surjective K⟩
 theorem full_eq_comap : fullUnitLogLattice K =
    ZLattice.comap ℝ (unitLattice K) (coordEquiv K).toLinearMap := by
  ext h
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, Submodule.mem_top, rfl⟩
  · rintro ⟨u, _, hu⟩
    refine ⟨u, coords_injective K ?_⟩
    exact hu

theorem rayUnitLogLattice_le_full (m : Ideal (𝓞 K)) :
    rayUnitLogLattice K m ≤ fullUnitLogLattice K := by
  exact LinearMap.range_comp_le_range _ _

instance discreteTopology_fullUnitLogLattice :
    DiscreteTopology (fullUnitLogLattice K) := by
  rw [full_eq_comap K]
  exact ZLattice.comap_discreteTopology ℝ (unitLattice K)
    (coordEquiv K).toLinearMap.continuous_of_finiteDimensional (coordEquiv K).injective

instance isZLattice_fullUnitLogLattice :
    IsZLattice ℝ (fullUnitLogLattice K) := by
  constructor
  rw [full_eq_comap K]
  exact ZLattice.comap_span_top ℝ (unitLattice K)
    (IsZLattice.span_top (K := ℝ)) (by
      intro x _
      exact LinearMap.mem_range.mpr ((coordEquiv K).surjective x))

instance discreteTopology_rayUnitLogLattice (m : Ideal (𝓞 K)) :
    DiscreteTopology (rayUnitLogLattice K m) := by
  exact DiscreteTopology.of_subset (inferInstance : DiscreteTopology (fullUnitLogLattice K))
    (rayUnitLogLattice_le_full K m)

theorem rayUnitLogLattice_span_eq_top (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    Submodule.span ℝ (rayUnitLogLattice K m : Set (logHyperplane K)) = ⊤ := by
  apply top_unique
  rw [← IsZLattice.span_top (K := ℝ) (L := fullUnitLogLattice K)]
  apply Submodule.span_le.mpr
  rintro x ⟨u, rfl⟩
  obtain ⟨k, hk, hu⟩ := exists_pos_pow_mem_positiveRayUnits K m hm u.toMul
  have hh : (k : ℝ) • logAbs K u ∈
      Submodule.span ℝ (rayUnitLogLattice K m : Set (logHyperplane K)) := by
    have he : (k : ℝ) • logAbs K u =
        rayUnitLogEmbedding K m (Additive.ofMul ⟨u.toMul ^ k, hu⟩) := by
      change (k : ℝ) • logAbs K u = logAbs K (k • u)
      rw [map_nsmul]
      exact_mod_cast (Nat.cast_smul_eq_nsmul ℝ k (logAbs K u))
    rw [he]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact (Submodule.smul_mem_iff _ (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne')).mp hh

theorem isZLattice_rayUnitLogLattice (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    IsZLattice ℝ (rayUnitLogLattice K m) := by
  exact ⟨rayUnitLogLattice_span_eq_top K m hm⟩

theorem finrank_logHyperplane :
    Module.finrank ℝ (logHyperplane K) = NumberField.Units.rank K := by
  rw [(coordEquiv K).finrank_eq]
  exact Units.finrank_eq_rank K

theorem finrank_rayUnitLogLattice (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    Module.finrank ℤ (rayUnitLogLattice K m) = NumberField.Units.rank K := by
  letI := isZLattice_rayUnitLogLattice K m hm
  rw [ZLattice.rank ℝ, finrank_logHyperplane K]

def rayUnitLogBasis (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    Basis (Fin (NumberField.Units.rank K)) ℤ (rayUnitLogLattice K m) := by
  letI := isZLattice_rayUnitLogLattice K m hm
  letI := ZLattice.module_finite ℝ (rayUnitLogLattice K m)
  letI := ZLattice.module_free ℝ (rayUnitLogLattice K m)
  exact (Module.finBasis ℤ (rayUnitLogLattice K m)).reindex
    (finCongr (finrank_rayUnitLogLattice K m hm))

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.RayUnitTorsionFibers
section






noncomputable section

open scoped NumberField Classical
open NumberField

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K))

def rayUnitLogMap : U K m →* Multiplicative (rayUnitLogLattice K m) :=
  AddMonoidHom.toMultiplicativeRight
    (rayUnitLogEmbedding K m).rangeRestrict.toAddMonoidHom

@[simp] theorem rayUnitLogMap_coe (u : U K m) :
    ((rayUnitLogMap K m u).toAdd : logHyperplane K) =
      logAbs K (Additive.ofMul (u : (𝓞 K)ˣ)) := rfl

def rayUnitTorsion : Subgroup (U K m) := (rayUnitLogMap K m).ker

theorem rayUnitTorsion_eq_comap :
    rayUnitTorsion K m =
      (NumberField.Units.torsion K).comap (U K m).subtype := by
  ext u
  change rayUnitLogMap K m u = 1 ↔ (u : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K
  rw [NumberField.Units.mem_torsion]
  constructor
  · intro h v
    have hz : logAbs K (Additive.ofMul (u : (𝓞 K)ˣ)) = 0 := by
      simpa using congrArg (fun x : Multiplicative (rayUnitLogLattice K m) =>
        (x.toAdd : logHyperplane K)) h
    have hv : Real.log (v ((u : (𝓞 K)ˣ) : K)) = 0 :=
      congrFun (congrArg Subtype.val hz) v
    exact NumberField.Units.dirichletUnitTheorem.mult_log_place_eq_zero.mp
      (by rw [hv, mul_zero])
  · intro h
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change Real.log (v ((u : (𝓞 K)ˣ) : K)) = 0
    rw [h v, Real.log_one]

instance finite_rayUnitTorsion : Finite (rayUnitTorsion K m) := by
  let f : rayUnitTorsion K m → NumberField.Units.torsion K := fun u =>
    ⟨(u.val : (𝓞 K)ˣ), by
      exact show u.val ∈ (NumberField.Units.torsion K).comap (U K m).subtype from
        (rayUnitTorsion_eq_comap K m) ▸ u.property⟩
  apply Finite.of_injective f
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : NumberField.Units.torsion K => (x : (𝓞 K)ˣ)) h

def rayUnitTorsionCard : ℕ := Nat.card (rayUnitTorsion K m)

theorem rayUnitTorsionCard_pos : 0 < rayUnitTorsionCard K m := by
  exact Nat.card_pos

theorem nonempty_rayUnitLogFiberEquiv (γ : rayUnitLogLattice K m) :
    Nonempty ({u : U K m // (rayUnitLogMap K m u).toAdd = γ} ≃
      rayUnitTorsion K m) := by
  have hs : Function.Surjective (rayUnitLogMap K m) := by
    intro γ
    obtain ⟨u, hu⟩ := (rayUnitLogEmbedding K m).surjective_rangeRestrict γ.toAdd
    exact ⟨u.toMul, congrArg Multiplicative.ofAdd hu⟩
  refine ⟨(Equiv.subtypeEquivRight (fun u => ?_)).trans
    (MonoidHom.fiberEquivKerOfSurjective hs (Multiplicative.ofAdd γ))⟩
  change (rayUnitLogMap K m u).toAdd = γ ↔
    rayUnitLogMap K m u = Multiplicative.ofAdd γ
  exact Multiplicative.toAdd.injective.eq_iff.symm

def rayUnitLogFiberEquiv (γ : rayUnitLogLattice K m) :
    {u : U K m // (rayUnitLogMap K m u).toAdd = γ} ≃ rayUnitTorsion K m :=
  Classical.choice (nonempty_rayUnitLogFiberEquiv K m γ)

theorem exists_rayUnitLogTorsionEquiv :
    ∃ e : U K m ≃ rayUnitLogLattice K m × rayUnitTorsion K m,
      ∀ u : U K m, (e u).1 = (rayUnitLogMap K m u).toAdd := by
  let f : U K m → rayUnitLogLattice K m := fun u => (rayUnitLogMap K m u).toAdd
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (rayUnitLogFiberEquiv K m)).trans
      (Equiv.sigmaEquivProd _ _)), ?_⟩
  intro u
  rfl

def rayUnitLogTorsionEquiv : U K m ≃ rayUnitLogLattice K m × rayUnitTorsion K m :=
  (exists_rayUnitLogTorsionEquiv K m).choose

@[simp] theorem rayUnitLogTorsionEquiv_fst (u : U K m) :
    (rayUnitLogTorsionEquiv K m u).1 = (rayUnitLogMap K m u).toAdd :=
  (exists_rayUnitLogTorsionEquiv K m).choose_spec u

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.NormalizedRayCosetLattice
section






noncomputable section

open Classical NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable {K : Type} [Field K] [NumberField K]

def normalizationScale (D : Data K) : ℝ :=
  (Ideal.absNorm D.a : ℝ) ^ (-(Module.finrank ℚ K : ℝ)⁻¹)

theorem normalizationScale_pos (D : Data K) : 0 < normalizationScale D := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr D.ideal_ne_bot)

private theorem normalizationScale_pow (D : Data K) :
    normalizationScale D ^ Module.finrank ℚ K = (Ideal.absNorm D.a : ℝ)⁻¹ := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have ha : 0 < (Ideal.absNorm D.a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr D.ideal_ne_bot)
  rw [normalizationScale, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  simp [hn, Real.rpow_neg_one]

def normalizedEmbedding (D : Data K) : 𝓞 K →ₗ[ℤ] euclidean.mixedSpace K :=
  normalizationScale D •
    ((Theta.traceEmbeddingIntLinearMap K).comp
      ((Algebra.linearMap (𝓞 K) K).restrictScalars ℤ))

@[simp] theorem normalizedEmbedding_apply (D : Data K) (α : 𝓞 K) :
    normalizedEmbedding D α = normalizationScale D • Theta.traceEmbedding K (α : K) := by
  rfl

def normalizedLattice (D : Data K) : Submodule ℤ (euclidean.mixedSpace K) :=
  (D.a * D.m).restrictScalars ℤ |>.map (normalizedEmbedding D)

def normalizedBasepoint (D : Data K) : euclidean.mixedSpace K :=
  normalizedEmbedding D D.b

def normalizedAffineCoset (D : Data K) : Set (euclidean.mixedSpace K) :=
  {x | x - normalizedBasepoint D ∈ normalizedLattice D}

theorem normalizedEmbedding_bijOn (D : Data K) :
    Set.BijOn (normalizedEmbedding D) (C D) (normalizedAffineCoset D) := by
  have hi : Function.Injective (normalizedEmbedding D) := by
    intro x y h
    have ht : Theta.traceEmbedding K (x : K) = Theta.traceEmbedding K (y : K) :=
      (smul_right_injective _ (normalizationScale_pos D).ne').eq_iff.mp h
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed K) ht
  refine ⟨?_, hi.injOn, ?_⟩
  · intro α hα
    change normalizedEmbedding D α - normalizedEmbedding D D.b ∈ ((D.a * D.m).restrictScalars ℤ).map (normalizedEmbedding D)
    rw [← map_sub]
    exact Submodule.mem_map.mpr ⟨α - D.b, hα, rfl⟩
  · intro x hx
    change x - normalizedEmbedding D D.b ∈ ((D.a * D.m).restrictScalars ℤ).map (normalizedEmbedding D) at hx
    obtain ⟨α, hα, he⟩ := Submodule.mem_map.mp hx
    refine ⟨α + D.b, ?_, ?_⟩
    · change α + D.b - D.b ∈ D.a * D.m
      change α ∈ D.a * D.m at hα
      simpa only [add_sub_cancel_right] using hα
    · rw [map_add, he]
      abel

 def productIdealUnit (D : Data K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K ⟨D.a * D.m, by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact Ideal.mul_eq_bot.not.mpr (not_or.mpr ⟨D.ideal_ne_bot, D.modulus_ne_bot⟩)⟩

 def scaleEquiv (D : Data K) :
    euclidean.mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  { LinearEquiv.smulOfNeZero ℝ (euclidean.mixedSpace K)
      (normalizationScale D) (normalizationScale_pos D).ne' with
    continuous_toFun := continuous_const.smul continuous_id
    continuous_invFun := continuous_const.smul continuous_id }

 theorem normalizedLattice_eq_comap (D : Data K) :
    normalizedLattice D = ZLattice.comap ℝ
      (Theta.traceIdealLattice K (productIdealUnit D)) (scaleEquiv D).symm.toLinearMap := by
  ext x
  change (∃ α ∈ D.a * D.m, normalizedEmbedding D α = x) ↔
    (scaleEquiv D).symm x ∈ Theta.traceIdealLattice K (productIdealUnit D)
  constructor
  · rintro ⟨α, hα, rfl⟩
    have he : (scaleEquiv D).symm (normalizedEmbedding D α) =
        Theta.traceEmbedding K (α : K) := by
      exact (scaleEquiv D).symm_apply_apply _
    rw [he, Theta.traceEmbedding_mem_traceIdealLattice, productIdealUnit,
      FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
    exact ⟨α, hα, rfl⟩
  · intro hx
    obtain ⟨α, hα, he⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice K _ hx
    rw [productIdealUnit, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    refine ⟨β, hβ, ?_⟩
    change (scaleEquiv D) (Theta.traceEmbedding K (β : K)) = x
    rw [he, ContinuousLinearEquiv.apply_symm_apply]

instance normalizedLattice_discrete (D : Data K) :
    DiscreteTopology (normalizedLattice D) := by
  rw [normalizedLattice_eq_comap]
  infer_instance

instance normalizedLattice_isZLattice (D : Data K) :
    IsZLattice ℝ (normalizedLattice D) := by
  simpa only [normalizedLattice_eq_comap] using
    (inferInstance : IsZLattice ℝ (ZLattice.comap ℝ
      (Theta.traceIdealLattice K (productIdealUnit D)) (scaleEquiv D).symm.toLinearMap))

def modulusCovolume (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) : ℝ :=
  (Ideal.absNorm m : ℝ) * ZLattice.covolume (Theta.traceIdealLattice K 1) volume

theorem modulusCovolume_pos (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    0 < modulusCovolume K m := by
  apply mul_pos _ (ZLattice.covolume_pos _ volume)
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm)

theorem covolume_normalizedLattice (D : Data K) :
    ZLattice.covolume (normalizedLattice D) volume = modulusCovolume K D.m := by
  have hd : (scaleEquiv D).toLinearMap = normalizationScale D • LinearMap.id := by
    ext x
    rfl
  have hs : LinearMap.det (scaleEquiv D).symm.toLinearMap =
      (LinearMap.det (scaleEquiv D).toLinearMap)⁻¹ :=
    LinearEquiv.det_coe_symm (scaleEquiv D).toLinearEquiv
  rw [normalizedLattice_eq_comap, Theta.covolume_comap_continuousLinearEquiv,
    hs, hd, LinearMap.det_smul, LinearMap.det_id,
    mul_one, euclidean.finrank, normalizationScale_pow, inv_inv,
    abs_of_nonneg (by positivity : 0 ≤ (Ideal.absNorm D.a : ℝ)),
    Theta.covolume_traceIdealLattice]
  unfold modulusCovolume
  rw [Theta.covolume_traceIdealLattice]
  simp only [productIdealUnit, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    map_mul, Nat.cast_mul, Rat.cast_natCast, Units.val_one, map_one, Rat.cast_one, one_mul]
  have ha : (Ideal.absNorm D.a : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr D.ideal_ne_bot
  simp only [Rat.cast_mul, Rat.cast_natCast]
  field_simp
  <;> ring

def archimedeanNorm (K : Type) [Field K] [NumberField K]
    (x : euclidean.mixedSpace K) : ℝ :=
  mixedEmbedding.norm (Theta.traceToMixed K x)

theorem archimedeanNorm_normalizedEmbedding (D : Data K) (α : 𝓞 K) :
    archimedeanNorm K (normalizedEmbedding D α) =
      |(Algebra.norm ℚ (α : K) : ℝ)| / (Ideal.absNorm D.a : ℝ) := by
  rw [archimedeanNorm, normalizedEmbedding_apply, map_smul,
    Theta.traceEmbedding, ContinuousLinearEquiv.apply_symm_apply, mixedEmbedding.norm_smul,
    abs_of_pos (normalizationScale_pos D), normalizationScale_pow,
    mixedEmbedding.norm_eq_norm]
  rw [div_eq_mul_inv, mul_comm]
  norm_cast

theorem normWeight_eq_archimedeanNorm (D : Data K) (α : Cx D) :
    normWeight D (orbitMk D α) =
      archimedeanNorm K (normalizedEmbedding D α.val) := by
  rw [normWeight_orbitMk, archimedeanNorm_normalizedEmbedding]
  rfl

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.RayParityTensorTransform
section







noncomputable section

open Classical MeasureTheory
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity

private theorem fourier_tensor {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ)
    (ξ : EuclideanSpace ℝ ι) :
    (FourierTransform.fourier (fun x : EuclideanSpace ℝ ι ↦ ∏ i, f i (x i)) :
      EuclideanSpace ℝ ι → ℂ) ξ =
      ∏ i, (FourierTransform.fourier (f i) : ℝ → ℂ) (ξ i) := by
  simp only [Real.fourier_eq', smul_eq_mul]
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    RCLike.star_def, conj_trivial]
  simp only [Pi.star_apply, star_trivial, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [← Finset.prod_mul_distrib]
  simpa only [mul_comm] using (integral_fintype_prod_volume_eq_prod
    (fun i v ↦ Complex.exp (↑(-2 * Real.pi * (ξ i * v)) * Complex.I) * f i v))
 def localParity (odd : Bool) (x : ℝ) : ℂ :=
  (if odd then (x : ℂ) else 1) * Complex.exp (-((Real.pi * x ^ 2 : ℝ) : ℂ))

private theorem localParity_fourier (odd : Bool) :
    (FourierTransform.fourier (localParity odd) : ℝ → ℂ) =
      fun x ↦ (if odd then -Complex.I else 1) * localParity odd x := by
  unfold localParity
  cases odd
  · simpa using real_evenGaussian_fourier
  · simpa using real_oddGaussian_fourier

private theorem parity_tensor_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    (FourierTransform.fourier
      (fun x : EuclideanSpace ℝ ι ↦ ∏ i, localParity (decide (i ∈ D)) (x i)) :
        EuclideanSpace ℝ ι → ℂ) ξ =
      (-Complex.I)^D.card * ∏ i, localParity (decide (i ∈ D)) (ξ i) := by
  rw [fourier_tensor]
  simp_rw [localParity_fourier]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp [Finset.prod_ite_mem_eq]

private theorem parity_tensor_eq {ι : Type*} [Fintype ι]
    (D : Finset ι) (x : EuclideanSpace ℝ ι) :
    (∏ i, localParity (decide (i ∈ D)) (x i)) =
      (∏ i ∈ D, (x i : ℂ)) * Theta.latticeGaussian Real.pi x := by
  unfold localParity Theta.latticeGaussian
  rw [Finset.prod_mul_distrib]
  simp only [decide_eq_true_eq, Finset.prod_ite_mem_eq]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_pow, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_mul]

private theorem gδ_tensor (K : Type) [Field K] [NumberField K]
    (δ : Finset (RayCoset.RealPlaces K)) (x : NumberField.mixedEmbedding.euclidean.mixedSpace K) :
    gδ K δ x =
      ∏ i : NumberField.mixedEmbedding.index K,
        localParity (decide (i ∈ δ.map ⟨Sum.inl, Sum.inl_injective⟩))
          (Theta.traceCoordinates K x i) := by
  have ht := parity_tensor_eq (δ.map (⟨Sum.inl, Sum.inl_injective⟩ :
    RayCoset.RealPlaces K ↪ NumberField.mixedEmbedding.index K)) (Theta.traceCoordinates K x)
  simpa only [Finset.prod_map, gδ, Theta.traceRealCoordinateCLM_apply,
    Theta.latticeGaussian, LinearIsometryEquiv.norm_map, Function.Embedding.coeFn_mk,
    localParity, decide_eq_true_eq] using ht.symm

variable (K : Type) [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in

theorem fourier_gδ (δ : Finset (RayCoset.RealPlaces K))
    (ξ : NumberField.mixedEmbedding.euclidean.mixedSpace K) :
    (FourierTransform.fourier (gδ K δ) :
      NumberField.mixedEmbedding.euclidean.mixedSpace K → ℂ) ξ =
        εδ K δ * gδ K δ ξ := by
  let D : Finset (NumberField.mixedEmbedding.index K) := δ.map ⟨Sum.inl, Sum.inl_injective⟩
  let f : EuclideanSpace ℝ (NumberField.mixedEmbedding.index K) → ℂ :=
    fun x ↦ ∏ i, localParity (decide (i ∈ D)) (x i)
  have hg : gδ K δ = f ∘ Theta.traceCoordinates K := by
    funext x
    exact gδ_tensor K δ x
  rw [hg, Real.fourier_comp_linearIsometry]
  rw [show (FourierTransform.fourier f : _ → ℂ) (Theta.traceCoordinates K ξ) =
    (-Complex.I)^D.card * f (Theta.traceCoordinates K ξ) from parity_tensor_fourier D _]
  simp only [D, Finset.card_map, εδ, Function.comp_apply]

end DedekindZetaZeroFree.AbelianQuotient.RayParity

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.RayParityKernels
section






noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity

variable (K : Type) [Field K] [NumberField K]

theorem exists_rayParitySchwartz (δ : Finset (RayCoset.RealPlaces K)) :
    ∃ f : SchwartzMap (euclidean.mixedSpace K) ℂ,
      ∀ x, f x = gδ K δ x := by

  let g : euclidean.mixedSpace K → ℂ :=
    fun x ↦ ∏ v ∈ δ, (Theta.traceRealCoordinateCLM K v x : ℂ)
  have hP : Function.HasTemperateGrowth g := by
    change Function.HasTemperateGrowth
      (fun x : euclidean.mixedSpace K ↦
        ∏ v ∈ δ, (Theta.traceRealCoordinateCLM K v x : ℂ))
    classical
    induction δ using Finset.induction_on with
    | empty => simpa using Function.HasTemperateGrowth.const (1 : ℂ)
    | insert a s ha ih =>
      have ha' : Function.HasTemperateGrowth
          (fun x : euclidean.mixedSpace K ↦
            (Theta.traceRealCoordinateCLM K a x : ℂ)) := by fun_prop
      have h : (fun x : euclidean.mixedSpace K ↦
            ∏ v ∈ insert a s, (Theta.traceRealCoordinateCLM K v x : ℂ))
          = (fun x : euclidean.mixedSpace K ↦
            (Theta.traceRealCoordinateCLM K a x : ℂ) *
              ∏ v ∈ s, (Theta.traceRealCoordinateCLM K v x : ℂ)) := by
        funext x
        rw [Finset.prod_insert ha]
      rw [h]
      exact ha'.mul ih
  refine ⟨SchwartzMap.smulLeftCLM ℂ g (Theta.traceGaussianSchwartz K), fun x ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hP, Theta.traceGaussianSchwartz_apply]
  change g x * Theta.latticeGaussian Real.pi x = gδ K δ x
  rw [gδ]

def rayParitySchwartz (δ : Finset (RayCoset.RealPlaces K)) :
    SchwartzMap (euclidean.mixedSpace K) ℂ :=
  Classical.choose (exists_rayParitySchwartz K δ)

@[simp] theorem rayParitySchwartz_apply (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K) :
    rayParitySchwartz K δ x = gδ K δ x :=
  Classical.choose_spec (exists_rayParitySchwartz K δ) x

end DedekindZetaZeroFree.AbelianQuotient.RayParity

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.ParityReciprocalGammaFactors
section






noncomputable section

open Classical

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity

variable (K : Type) [Field K] [NumberField K]

private lemma differentiable_prod_Gammaℝ (δ : Finset (RayCoset.RealPlaces K)) :
    Differentiable ℂ (fun s : ℂ =>
      ∏ v : RayCoset.RealPlaces K, (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) := by
  have h := Differentiable.finsetProd (𝕜 := ℂ) (u := Finset.univ)
    (f := fun v : RayCoset.RealPlaces K =>
      fun s : ℂ => (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹)
    (fun v _ => Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _))
  have hfun : (∏ v : RayCoset.RealPlaces K,
        fun s : ℂ => (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹)
      = (fun s : ℂ =>
        ∏ v : RayCoset.RealPlaces K,
          (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) := by
    funext s
    rw [Finset.prod_apply]
  rwa [hfun] at h

theorem differentiable_hδ (δ : Finset (RayCoset.RealPlaces K)) :
    Differentiable ℂ (hδ K δ) := by
  unfold hδ
  refine Differentiable.mul (Differentiable.mul (differentiable_const _) ?_) ?_
  · exact differentiable_prod_Gammaℝ K δ
  · exact (Complex.differentiable_Gammaℂ_inv.pow _)

theorem κδ_mul_hδ (δ : Finset (RayCoset.RealPlaces K))
    (s : ℂ) (hs : 1 < s.re) :
    κδ K δ s * hδ K δ s = 1 := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  have hfv : ∀ v : RayCoset.RealPlaces K,
      Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0) ≠ 0 := by
    intro v
    by_cases hv : v ∈ δ
    · rw [if_pos hv]
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re, Complex.one_re]
      linarith
    · rw [if_neg hv, add_zero]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hPP' : (∏ v : RayCoset.RealPlaces K,
        Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) *
      (∏ v : RayCoset.RealPlaces K,
        (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun v _ => mul_inv_cancel₀ (hfv v))
  have hQQ' : (Complex.Gammaℂ s) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hGℂ, one_pow]
  unfold κδ hδ
  calc ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹ *
        ((4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces K)⁻¹ *
        (∏ v : RayCoset.RealPlaces K,
          Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) *
        (Complex.Gammaℂ s) ^ NumberField.InfinitePlace.nrComplexPlaces K *
        ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K *
          (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces K *
          (∏ v : RayCoset.RealPlaces K,
            (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) *
          ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K)
      = ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹ *
          (2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K *
        (((4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces K)⁻¹ *
          (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces K) *
        ((∏ v : RayCoset.RealPlaces K,
            Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) *
          (∏ v : RayCoset.RealPlaces K,
            (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹)) *
        ((Complex.Gammaℂ s) ^ NumberField.InfinitePlace.nrComplexPlaces K *
          ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K) := by
        ring
    _ = 1 := by
        rw [hPP', hQQ',
          inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)),
          inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (4 : ℂ) ≠ 0))]
        ring

theorem hδ_empty_zero : hδ K ∅ 0 = 0 := by
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hrank : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hGℝ : Complex.Gammaℝ 0 = 0 := by
    rw [Complex.Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩
  have hGℂ : Complex.Gammaℂ 0 = 0 := by
    rw [Complex.Gammaℂ_def, (Complex.Gamma_eq_zero_iff 0).mpr ⟨0, by simp⟩, mul_zero]
  unfold hδ
  simp only [Finset.notMem_empty, ↓reduceIte, add_zero, hGℝ, inv_zero, hGℂ]
  rcases eq_or_ne (NumberField.InfinitePlace.nrRealPlaces K) 0 with h1 | h1
  · have h2 : NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 := by
      intro hc
      rw [h1, hc, mul_zero, add_zero] at hsum
      omega
    have hcard : Fintype.card (RayCoset.RealPlaces K) = 0 := h1
    rw [show (∏ _v : RayCoset.RealPlaces K, (0 : ℂ)) = 1 by
      rw [Finset.prod_const, Finset.card_univ, hcard, pow_zero]]
    rw [h1, pow_zero, one_mul, zero_pow h2, mul_zero]
  · have hcard : Fintype.card (RayCoset.RealPlaces K) ≠ 0 := h1
    have hprod : (∏ _v : RayCoset.RealPlaces K, (0 : ℂ)) = 0 := by
      rw [Finset.prod_const, Finset.card_univ]
      exact zero_pow hcard
    rw [hprod]
    ring

end DedekindZetaZeroFree.AbelianQuotient.RayParity

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayParityProductMellin
section







noncomputable section

open Classical MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity

def «μ₊» : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun q : ℝ ↦ ENNReal.ofReal q⁻¹)

instance sigmaFinite_positiveHaar : SigmaFinite «μ₊» := by
  unfold «μ₊»
  infer_instance

 theorem ae_positiveHaar_pos : ∀ᵐ q ∂«μ₊», 0 < q := by
  unfold «μ₊»
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioi)
private theorem multiplicative_density_kernel (f : ℝ → ℂ) (s : ℂ)
    (q : ℝ) (hq : 0 < q) :
    (ENNReal.ofReal q⁻¹).toReal • (f q * (q : ℂ) ^ s) =
      f q * (q : ℂ) ^ (s - 1) := by
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le), Complex.real_smul,
    Complex.ofReal_inv, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hq.ne'),
    Complex.cpow_one]
  ring

theorem integrable_multiplicative_mellin_iff (f : ℝ → ℂ) (s : ℂ) :
    Integrable (fun q : ℝ ↦ f q * (q : ℂ) ^ s) «μ₊» ↔
      IntegrableOn (fun q : ℝ ↦ f q * (q : ℂ) ^ (s - 1)) (Set.Ioi 0) volume := by
  unfold «μ₊» IntegrableOn
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun q ↦ ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  exact multiplicative_density_kernel f s q hq

theorem integral_multiplicative_mellin (f : ℝ → ℂ) (s : ℂ) :
    (∫ q : ℝ, f q * (q : ℂ) ^ s ∂«μ₊») =
      ∫ q : ℝ in Set.Ioi 0, f q * (q : ℂ) ^ (s - 1) := by
  unfold «μ₊»
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun q ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  exact multiplicative_density_kernel f s q hq

theorem integrable_real_multiplicative_mellin
    (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : a ≠ 0) (e : Bool) :
    Integrable (fun q : ℝ ↦
      ((if e then ((q * a : ℝ) : ℂ) else 1) *
        Complex.exp (-((Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ))) * (q : ℂ) ^ s)
      «μ₊» := by
  rw [integrable_multiplicative_mellin_iff]
  convert real_parityGaussian_integrableOn s hs a ha e using 1
  ext q
  ring

theorem integral_real_multiplicative_mellin
    (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : a ≠ 0) (e : Bool) :
    (∫ q : ℝ,
      ((if e then ((q * a : ℝ) : ℂ) else 1) *
        Complex.exp (-((Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ))) * (q : ℂ) ^ s ∂«μ₊») =
      (2 : ℂ)⁻¹ * Complex.Gammaℝ (s + if e then 1 else 0) *
        (if e then (Real.sign a : ℂ) else 1) * ((|a| : ℝ) : ℂ) ^ (-s) := by
  rw [integral_multiplicative_mellin]
  convert real_parityGaussian_mellin s hs a ha e using 1
  congr 1
  ext q
  ring

theorem integrable_complex_multiplicative_mellin
    (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a) :
    Integrable (fun q : ℝ ↦
      Complex.exp (-((2 * Real.pi * a * q ^ 2 : ℝ) : ℂ)) * (q : ℂ) ^ (2 * s))
      «μ₊» := by
  rw [integrable_multiplicative_mellin_iff]
  convert integrableOn_gaussian_complex_place_mellin s a hs ha using 1
  ext q
  ring

theorem integral_complex_multiplicative_mellin
    (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a) :
    (∫ q : ℝ, Complex.exp (-((2 * Real.pi * a * q ^ 2 : ℝ) : ℂ)) *
      (q : ℂ) ^ (2 * s) ∂«μ₊») =
      (4 : ℂ)⁻¹ * Complex.Gammaℂ s * (a : ℂ) ^ (-s) := by
  rw [integral_multiplicative_mellin]
  calc
    _ = ∫ q : ℝ in Set.Ioi 0,
        (q : ℂ) ^ (2 * s - 1) *
          Complex.exp (-((2 * Real.pi * a * q ^ 2 : ℝ) : ℂ)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q ↦ mul_comm _ _
    _ = _ := by rw [gaussian_complex_place_mellin s a hs ha]; ring

variable (K : Type) [Field K] [NumberField K]

def μ : Measure (InfinitePlace K → ℝ) :=
  Measure.pi (fun _ : InfinitePlace K ↦ «μ₊»)

 theorem ae_positiveShape (K : Type) [Field K] [NumberField K] :
    ∀ᵐ q ∂μ K, ∀ v, 0 < q v := by
  rw [Filter.eventually_all]
  intro v
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : InfinitePlace K ↦ «μ₊»)).eventually
    ae_positiveHaar_pos

def J (q : InfinitePlace K → ℝ) : ℝ := ∏ v, (q v) ^ v.mult

 theorem J_cpow_eq_prod (K : Type) [Field K] [NumberField K]
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) (s : ℂ) :
    (J K q : ℂ) ^ s = ∏ v, (q v : ℂ) ^ ((v.mult : ℂ) * s) := by
  have hprod : ∀ t : Finset (InfinitePlace K),
      ((∏ v ∈ t, q v ^ v.mult : ℝ) : ℂ) ^ s =
        ∏ v ∈ t, (q v : ℂ) ^ ((v.mult : ℂ) * s) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert v t hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
          (pow_nonneg (hq v).le _) (Finset.prod_nonneg fun w hw ↦ pow_nonneg (hq w).le _), ih]
      congr 1
      rw [Complex.ofReal_pow, Complex.cpow_nat_mul' (by simp [Complex.arg_ofReal_of_nonneg (hq v).le, Real.pi_pos])
        (by simp [Complex.arg_ofReal_of_nonneg (hq v).le, Real.pi_pos.le])]
  exact hprod Finset.univ

theorem norm_sq_traceToMixed (x : euclidean.mixedSpace K) :
    ‖x‖ ^ 2 = (∑ v : RayCoset.RealPlaces K, ((Theta.traceToMixed K x).1 v) ^ 2) +
      ∑ v : {w : InfinitePlace K // IsComplex w}, 2 * ‖(Theta.traceToMixed K x).2 v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  change ‖((euclidean.toMixed K x).2 v)‖ ^ 2 = _
  have hh : (euclidean.toMixed K x).2 v =
      Real.sqrt 2 • (Theta.traceToMixed K x).2 v := by
    change _ = Real.sqrt 2 • (Theta.divideBySqrtTwo ((euclidean.toMixed K x).2 v))
    rw [← Theta.divideBySqrtTwo_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hh, _root_.norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
theorem norm_sq_Q (q : InfinitePlace K → ℝ) (x : euclidean.mixedSpace K) :
    ‖Q K q x‖ ^ 2 =
      (∑ v : RayCoset.RealPlaces K, q v.1 ^ 2 * ((Theta.traceToMixed K x).1 v) ^ 2) +
      ∑ v : {w : InfinitePlace K // IsComplex w},
        2 * q v.1 ^ 2 * ‖(Theta.traceToMixed K x).2 v‖ ^ 2 := by
  rw [norm_sq_traceToMixed]
  simp only [Q, ContinuousLinearEquiv.apply_symm_apply,
    mixedSpaceOfRealSpace_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    exact mul_pow _ _ _
  · apply Finset.sum_congr rfl
    intro v hv
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
theorem gδ_Q_eq_prod (δ : Finset (RayCoset.RealPlaces K))
    (q : InfinitePlace K → ℝ) (x : euclidean.mixedSpace K) :
    gδ K δ (Q K q x) =
      (∏ v : RayCoset.RealPlaces K,
        (if v ∈ δ then ((q v.1 * (Theta.traceToMixed K x).1 v : ℝ) : ℂ) else 1) *
          Complex.exp (-((Real.pi * ((Theta.traceToMixed K x).1 v) ^ 2 * q v.1 ^ 2 : ℝ) : ℂ))) *
      ∏ v : {w : InfinitePlace K // IsComplex w},
        Complex.exp (-((2 * Real.pi * ‖(Theta.traceToMixed K x).2 v‖ ^ 2 * q v.1 ^ 2 : ℝ) : ℂ)) := by
  have hp : (∏ v ∈ δ, (Theta.traceRealCoordinateCLM K v (Q K q x) : ℂ)) =
      ∏ v : RayCoset.RealPlaces K,
        (if v ∈ δ then ((q v.1 * (Theta.traceToMixed K x).1 v : ℝ) : ℂ) else 1) := by
    simp only [traceRealCoordinateCLM_eq_traceToMixed, Q,
      ContinuousLinearEquiv.apply_symm_apply, mixedSpaceOfRealSpace_apply,
      Prod.fst_mul, Pi.mul_apply]
    rw [Fintype.prod_ite_mem]
  rw [gδ, hp, Theta.latticeGaussian, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, norm_sq_Q,
    Finset.prod_mul_distrib]
  have hr : (-((Real.pi *
      ((∑ v : RayCoset.RealPlaces K, q v.1 ^ 2 * ((Theta.traceToMixed K x).1 v) ^ 2) +
       ∑ v : {w : InfinitePlace K // IsComplex w},
         2 * q v.1 ^ 2 * ‖(Theta.traceToMixed K x).2 v‖ ^ 2) : ℝ) : ℂ)) =
      (∑ v : RayCoset.RealPlaces K,
         -((Real.pi * ((Theta.traceToMixed K x).1 v) ^ 2 * q v.1 ^ 2 : ℝ) : ℂ)) +
      ∑ v : {w : InfinitePlace K // IsComplex w},
         -((2 * Real.pi * ‖(Theta.traceToMixed K x).2 v‖ ^ 2 * q v.1 ^ 2 : ℝ) : ℂ) := by
    simp only [mul_add, Finset.mul_sum, Complex.ofReal_add,
      Complex.ofReal_sum, neg_add_rev, Finset.sum_neg_distrib]
    rw [add_comm]
    congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro v hv <;> congr 1 <;> ring
  rw [neg_mul, Complex.ofReal_neg, hr, Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
  ring

def «N∞» (x : euclidean.mixedSpace K) : ℝ :=
  mixedEmbedding.norm (Theta.traceToMixed K x)

 theorem NInfty_eq_prod (x : euclidean.mixedSpace K) :
    «N∞» K x =
      (∏ v : RayCoset.RealPlaces K, |(Theta.traceToMixed K x).1 v|) *
      ∏ v : {w : InfinitePlace K // IsComplex w}, ‖(Theta.traceToMixed K x).2 v‖ ^ 2 := by
  rw [«N∞», mixedEmbedding.norm_apply, ← Fintype.prod_subtype_mul_prod_subtype
    (p := fun v : InfinitePlace K ↦ IsReal v)]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    rw [normAtPlace_apply_of_isReal v.prop, mult_isReal v, pow_one, Real.norm_eq_abs]
  · rw [← Equiv.prod_comp (Equiv.subtypeEquivRight (fun _ ↦ not_isReal_iff_isComplex)).symm]
    apply Finset.prod_congr rfl
    intro v hv
    change normAtPlace v.1 (Theta.traceToMixed K x) ^ v.1.mult = _
    rw [normAtPlace_apply_of_isComplex v.prop, mult_isComplex v]
 theorem cpow_prod_nonneg {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 0 ≤ f i) (s : ℂ) :
    ((∏ i ∈ t, f i : ℝ) : ℂ) ^ s = ∏ i ∈ t, (f i : ℂ) ^ s := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert v t hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf v (by simp))
        (Finset.prod_nonneg fun w hw ↦ hf w (by simp [hw])),
      ih (fun w hw ↦ hf w (by simp [hw]))]
 theorem NInfty_cpow_eq_prod (x : euclidean.mixedSpace K) (s : ℂ) :
    («N∞» K x : ℂ) ^ (-s) =
      (∏ v : RayCoset.RealPlaces K, ((|(Theta.traceToMixed K x).1 v| : ℝ) : ℂ) ^ (-s)) *
      ∏ v : {w : InfinitePlace K // IsComplex w},
        ((‖(Theta.traceToMixed K x).2 v‖ ^ 2 : ℝ) : ℂ) ^ (-s) := by
  rw [NInfty_eq_prod, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _),
    cpow_prod_nonneg _ _ (fun _ _ ↦ abs_nonneg _),
    cpow_prod_nonneg _ _ (fun _ _ ↦ sq_nonneg _)]

theorem collect_place_mellin_factors (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K) (s : ℂ) :
    (∏ v : RayCoset.RealPlaces K,
      (2 : ℂ)⁻¹ * Complex.Gammaℝ (s + if v ∈ δ then 1 else 0) *
        (if v ∈ δ then (Real.sign ((Theta.traceToMixed K x).1 v) : ℂ) else 1) *
          ((|(Theta.traceToMixed K x).1 v| : ℝ) : ℂ) ^ (-s)) *
      (∏ v : {w : InfinitePlace K // IsComplex w},
        (4 : ℂ)⁻¹ * Complex.Gammaℂ s *
          ((‖(Theta.traceToMixed K x).2 v‖ ^ 2 : ℝ) : ℂ) ^ (-s)) =
      κδ K δ s *
        (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K x).1 v) : ℂ)) *
        («N∞» K x : ℂ) ^ (-s) := by
  rw [κδ, NInfty_cpow_eq_prod]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.prod_ite_mem, inv_pow]
  change ((2 : ℂ) ^ nrRealPlaces K)⁻¹ *
      (∏ v : RayCoset.RealPlaces K, Complex.Gammaℝ (s + if v ∈ δ then 1 else 0)) *
      (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K x).1 v) : ℂ)) *
      (∏ v : RayCoset.RealPlaces K, ((|(Theta.traceToMixed K x).1 v| : ℝ) : ℂ) ^ (-s)) *
      (((4 : ℂ) ^ nrComplexPlaces K)⁻¹ * Complex.Gammaℂ s ^ nrComplexPlaces K *
        ∏ v : {w : InfinitePlace K // IsComplex w},
          ((‖(Theta.traceToMixed K x).2 v‖ ^ 2 : ℝ) : ℂ) ^ (-s)) = _
  ring

def localKernel (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K) (s : ℂ) (v : InfinitePlace K) (q : ℝ) : ℂ :=
  if h : IsReal v then
    ((if (⟨v,h⟩ : RayCoset.RealPlaces K) ∈ δ then
        ((q * (Theta.traceToMixed K x).1 ⟨v,h⟩ : ℝ) : ℂ) else 1) *
      Complex.exp (-((Real.pi * ((Theta.traceToMixed K x).1 ⟨v,h⟩) ^ 2 * q ^ 2 : ℝ) : ℂ))) * (q : ℂ) ^ s
  else
    Complex.exp (-((2 * Real.pi * ‖(Theta.traceToMixed K x).2 ⟨v,not_isReal_iff_isComplex.mp h⟩‖ ^ 2 * q ^ 2 : ℝ) : ℂ)) * (q : ℂ) ^ (2 * s)
 theorem prod_places_split (f : InfinitePlace K → ℂ) :
    (∏ v, f v) = (∏ v : RayCoset.RealPlaces K, f v.1) *
      ∏ v : {w : InfinitePlace K // IsComplex w}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun v : InfinitePlace K ↦ IsReal v)]
  congr 1
  exact (Equiv.prod_comp (Equiv.subtypeEquivRight (fun _ ↦ not_isReal_iff_isComplex)).symm _).symm
 theorem kernel_eq_local_prod (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K) (s : ℂ) (q : InfinitePlace K → ℝ)
    (hq : ∀ v, 0 < q v) :
    gδ K δ (Q K q x) * (J K q : ℂ) ^ s = ∏ v, localKernel K δ x s v (q v) := by
  rw [gδ_Q_eq_prod, J_cpow_eq_prod K q hq, prod_places_split, prod_places_split]
  simp only [localKernel, dif_pos (Subtype.prop _), mult_isReal, Nat.cast_one, one_mul,
    dif_neg (not_isReal_iff_isComplex.mpr (Subtype.prop _)), mult_isComplex, Nat.cast_ofNat,
    Finset.prod_mul_distrib]
  ring
 theorem integrable_localKernel (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K)
    (hr : ∀ v : RayCoset.RealPlaces K, (Theta.traceToMixed K x).1 v ≠ 0)
    (hc : ∀ v : {w : InfinitePlace K // IsComplex w}, (Theta.traceToMixed K x).2 v ≠ 0)
    (s : ℂ) (hs : 0 < s.re) (v : InfinitePlace K) :
    Integrable (localKernel K δ x s v) «μ₊» := by
  change Integrable (fun q ↦ localKernel K δ x s v q) «μ₊»
  by_cases hv : IsReal v
  · simpa [localKernel, hv] using
      integrable_real_multiplicative_mellin s hs ((Theta.traceToMixed K x).1 ⟨v,hv⟩)
        (hr ⟨v,hv⟩) (decide ((⟨v,hv⟩ : RayCoset.RealPlaces K) ∈ δ))
  · simpa [localKernel, hv] using
      integrable_complex_multiplicative_mellin s hs
        (‖(Theta.traceToMixed K x).2 ⟨v,not_isReal_iff_isComplex.mp hv⟩‖ ^ 2)
        (sq_pos_of_pos (norm_pos_iff.mpr (hc _)))

theorem integrable_gδ_mellin (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K)
    (hxReal : ∀ v : RayCoset.RealPlaces K, (Theta.traceToMixed K x).1 v ≠ 0)
    (hxComplex : ∀ v : {w : InfinitePlace K // IsComplex w},
      (Theta.traceToMixed K x).2 v ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun q ↦ gδ K δ (Q K q x) * (J K q : ℂ) ^ s) (μ K) := by
  refine (Integrable.fintype_prod_dep (integrable_localKernel K δ x hxReal hxComplex s hs)).congr ?_
  filter_upwards [ae_positiveShape K] with q hq
  exact (kernel_eq_local_prod K δ x s q hq).symm

theorem integral_gδ_mellin (δ : Finset (RayCoset.RealPlaces K))
    (x : euclidean.mixedSpace K)
    (hxReal : ∀ v : RayCoset.RealPlaces K, (Theta.traceToMixed K x).1 v ≠ 0)
    (hxComplex : ∀ v : {w : InfinitePlace K // IsComplex w},
      (Theta.traceToMixed K x).2 v ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ q, gδ K δ (Q K q x) * (J K q : ℂ) ^ s ∂μ K) =
      κδ K δ s *
        (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K x).1 v) : ℂ)) *
        («N∞» K x : ℂ) ^ (-s) := by
  calc
    _ = ∫ q, ∏ v, localKernel K δ x s v (q v) ∂μ K := by
      apply integral_congr_ae
      filter_upwards [ae_positiveShape K] with q hq
      exact kernel_eq_local_prod K δ x s q hq
    _ = ∏ v, ∫ q, localKernel K δ x s v q ∂«μ₊» :=
      integral_fintype_prod_eq_prod _
    _ = _ := by
      rw [prod_places_split]
      rw [← collect_place_mellin_factors K δ x s]
      congr 1
      · apply Finset.prod_congr rfl
        intro v hv
        simpa only [localKernel, dif_pos v.prop, decide_eq_true_eq] using
          integral_real_multiplicative_mellin s hs ((Theta.traceToMixed K x).1 v)
            (hxReal v) (decide (v ∈ δ))
      · apply Finset.prod_congr rfl
        intro v hv
        simpa only [localKernel, dif_neg (not_isReal_iff_isComplex.mpr v.prop)] using
          integral_complex_multiplicative_mellin s hs
            (‖(Theta.traceToMixed K x).2 v‖ ^ 2)
            (sq_pos_of_pos (norm_pos_iff.mpr (hxComplex v)))

end DedekindZetaZeroFree.AbelianQuotient.RayParity

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RayParityFourierMellin
section









noncomputable section

open Classical NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.FourierMellin

variable (K : Type) [Field K] [NumberField K]

theorem fourier (δ : Finset (RayCoset.RealPlaces K)) :
    FourierTransform.fourier (gδ K δ) = fun x ↦ εδ K δ * gδ K δ x := by
  funext x
  exact fourier_gδ K δ x

theorem mellinFactor_mul_reciprocalGamma (δ : Finset (RayCoset.RealPlaces K))
    (s : ℂ) (hs : 1 < s.re) :
    κδ K δ s * hδ K δ s = 1 :=
  κδ_mul_hδ K δ s hs

end DedekindZetaZeroFree.AbelianQuotient.RayParity.FourierMellin

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.MixedRadialJacobian
section






noncomputable section

open Classical NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

def mixedMellinGaussian (x : K) (s : ℂ) (q : InfinitePlace K → ℝ) : ℂ :=
  ∏ v : InfinitePlace K,
    (q v : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) *
        (q v : ℂ) ^ 2 * (v x : ℂ) ^ 2)

def mixedRadialJacobian (y : realSpace K) : ℝ :=
  Real.exp ((Module.finrank ℚ K : ℝ) * y Units.dirichletUnitTheorem.w₀) *
    (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1)⁻¹ *
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) * regulator K

private theorem radialJacobian_eq_prod (y : realSpace K) :
    mixedRadialJacobian K y = (∏ v, expMapBasis y v) *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) * regulator K) := by
  have hp : Real.exp ((Module.finrank ℚ K : ℝ) * y dirichletUnitTheorem.w₀) =
      (∏ v, expMapBasis y v) *
        (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1) := by
    rw [Real.exp_nat_mul, ← prod_expMapBasis_pow,
      prod_eq_prod_mul_prod, prod_eq_prod_mul_prod (fun v ↦ expMapBasis y v)]
    simp only [mult_isReal, mult_isComplex, pow_one, Finset.prod_pow]
    ring
  unfold mixedRadialJacobian
  rw [hp]
  have hn : (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ (expMapBasis_pos y v.1).ne'
  field_simp
  <;> ring

private theorem weighted_log_sum (y : realSpace K) :
    ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (expMapBasis y v) =
      (Module.finrank ℚ K : ℝ) * y dirichletUnitTheorem.w₀ := by
  have h := congrArg Real.log (prod_expMapBasis_pow y)
  rw [Real.log_prod (fun v _ ↦ pow_ne_zero _ (expMapBasis_pos y v).ne'),
    Real.log_pow, Real.log_exp] at h
  simpa only [Real.log_pow] using h

theorem mixedRadialJacobian_mul_mixedMellinGaussian
    (y : realSpace K) (x : K) (s : ℂ) :
    (mixedRadialJacobian K y : ℂ) *
        mixedMellinGaussian K x s (expMapBasis y) =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K *
          (Module.finrank ℚ K : ℝ) * regulator K : ℝ) : ℂ) *
        Complex.exp ((Module.finrank ℚ K : ℂ) * s *
          (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
        mixedGaussian K x (expMapBasis y) := by
  have hp : (∏ v : InfinitePlace K, (expMapBasis y v : ℂ)) *
      (∏ v : InfinitePlace K, (expMapBasis y v : ℂ) ^ ((v.mult : ℂ) * s - 1)) =
      Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y dirichletUnitTheorem.w₀ : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    have he : ∀ v : InfinitePlace K,
        (expMapBasis y v : ℂ) * (expMapBasis y v : ℂ) ^ ((v.mult : ℂ) * s - 1) =
        Complex.exp (((v.mult : ℂ) * (Real.log (expMapBasis y v) : ℂ)) * s) := by
      intro v
      have hn : (expMapBasis y v : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (expMapBasis_pos y v).ne'
      rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, mul_div_cancel₀ _ hn,
        Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (expMapBasis_pos y v).le]
      congr 1
      ring
    simp_rw [he]
    rw [← Complex.exp_sum]
    rw [← Finset.sum_mul]
    have hs : (∑ v : InfinitePlace K,
        (v.mult : ℂ) * (Real.log (expMapBasis y v) : ℂ)) =
        (Module.finrank ℚ K : ℂ) * (y dirichletUnitTheorem.w₀ : ℂ) := by
      exact_mod_cast weighted_log_sum K y
    rw [hs]
    congr 1
    ring
  have hg : (∏ v : InfinitePlace K,
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) *
        (expMapBasis y v : ℂ) ^ 2 * (v x : ℂ) ^ 2)) =
      mixedGaussian K x (expMapBasis y) := by
    rw [← Complex.exp_sum]
    unfold mixedGaussian
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [radialJacobian_eq_prod, mixedMellinGaussian, Finset.prod_mul_distrib]
  push_cast
  rw [← mul_assoc, mul_right_comm (∏ v : InfinitePlace K, (expMapBasis y v : ℂ)),
    mul_assoc, hp, hg]
  ring

theorem norm_mixedMellinGaussian
    (x : K) (s : ℂ) (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    ‖mixedMellinGaussian K x s q‖ =
      ∏ v : InfinitePlace K,
        (q v) ^ ((v.mult : ℝ) * s.re - 1) *
          Real.exp (-Real.pi * (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2) := by
  unfold mixedMellinGaussian
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro v hv
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq v), Complex.norm_exp]
  congr 2 <;> simp [Complex.mul_re, ← Complex.ofReal_pow]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.RayUnitHalfOpenDomain
section







noncomputable section

open scoped NumberField Classical
open NumberField Module MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type) [Field K] [NumberField K]

def logHyperplaneCoordinateMap (v : InfinitePlace K) :
    RayCoset.logHyperplane K →ₗ[ℝ] ({w : InfinitePlace K // w ≠ v} → ℝ) where
  toFun h w := h.val w.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bijective_logHyperplaneCoordinateMap (v : InfinitePlace K) :
    Function.Bijective (logHyperplaneCoordinateMap K v) := by
  have hv : (v.mult : ℝ) ≠ 0 := by exact_mod_cast v.mult_ne_zero
  have hsum (h : RayCoset.logHyperplane K) :
      ∑ w : InfinitePlace K, (w.mult : ℝ) * h.val w = 0 := by
    simpa [RayCoset.logHyperplane, RayCoset.weightedLogSum] using h.property
  constructor
  · intro h g heq
    apply Subtype.ext
    funext w
    by_cases hw : w = v
    · subst w
      have hrest : ∑ w ∈ Finset.univ.erase v, (w.mult : ℝ) * h.val w =
          ∑ w ∈ Finset.univ.erase v, (w.mult : ℝ) * g.val w := by
        apply Finset.sum_congr rfl
        intro w hw
        congr 1
        exact congr_fun heq ⟨w, (Finset.mem_erase.mp hw).1⟩
      have hh := hsum h
      have hg := hsum g
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)] at hh hg
      apply (mul_left_cancel₀ hv)
      linarith
    · exact congr_fun heq ⟨w, hw⟩
  · intro x
    let y : InfinitePlace K → ℝ := fun w =>
      if hw : w = v then
        -(∑ z : {w : InfinitePlace K // w ≠ v}, (z.val.mult : ℝ) * x z) /
          (v.mult : ℝ)
      else x ⟨w, hw⟩
    have hy : ∑ w : InfinitePlace K, (w.mult : ℝ) * y w = 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ v]
      have he (w : {w : InfinitePlace K // w ≠ v}) : y w.val = x w := by
        simp [y, w.property]
      simp only [y, dif_pos rfl] at *
      simp only [he]
      field_simp
      ring
    refine ⟨⟨y, ?_⟩, ?_⟩
    · simpa [RayCoset.logHyperplane, RayCoset.weightedLogSum] using hy
    · funext w
      simp [logHyperplaneCoordinateMap, y, w.property]

def logHyperplaneCoordinateEquiv (v : InfinitePlace K) :
    RayCoset.logHyperplane K ≃L[ℝ] ({w : InfinitePlace K // w ≠ v} → ℝ) :=
  (LinearEquiv.ofBijective (logHyperplaneCoordinateMap K v)
    (bijective_logHyperplaneCoordinateMap K v)).toContinuousLinearEquiv

def normalizedLogHaar : Measure (RayCoset.logHyperplane K) :=
  ENNReal.ofReal (1 / (Units.dirichletUnitTheorem.w₀ (K := K)).mult : ℝ) •
    Measure.map (logHyperplaneCoordinateEquiv K
      (Units.dirichletUnitTheorem.w₀ (K := K))).symm volume

instance isAddHaarMeasure_normalizedLogHaar :
    (normalizedLogHaar K).IsAddHaarMeasure := by
  unfold normalizedLogHaar
  apply Measure.IsAddHaarMeasure.smul
  · exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr
      (by exact_mod_cast (Units.dirichletUnitTheorem.w₀ (K := K)).mult_pos))).ne'
  · exact ENNReal.ofReal_ne_top

def radialAngularLogMap (sh : ℝ × RayCoset.logHyperplane K) :
    InfinitePlace K → ℝ :=
  fun v => sh.1 / (Module.finrank ℚ K : ℝ) + sh.2.val v

variable {ι : Type} [Fintype ι] [DecidableEq ι]
 def split (v : ι) : (ι → ℝ) ≃ᵐ ℝ × ({w : ι // w ≠ v} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun w => w = v)).trans
    ((MeasurableEquiv.piUnique (fun _ : {w : ι // w = v} => ℝ)).prodCongr
      (MeasurableEquiv.refl _))
private theorem split_mp (v : ι) : MeasurePreserving (split v) volume volume := by
  apply MeasurePreserving.comp
    ((volume_preserving_piUnique (fun _ : {w : ι // w = v} => ℝ)).prod
      (MeasurePreserving.id (volume : Measure ({w : ι // w ≠ v} → ℝ))))
    (by
      convert (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure ℝ))
        (fun w => w = v)) using 1
      all_goals congr! 3
      have he : Fintype.subtypeEq v = (Subtype.fintype (fun w : ι => w = v)) := Subsingleton.elim _ _
      simp only [volume_pi, he]
      congr! 4)

variable (K : Type) [Field K] [NumberField K]
 def rowMap (v : InfinitePlace K) : (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) where
  toFun x := Function.update x v (RayCoset.weightedLogSum K x)
  map_add' x y := by ext w; by_cases hw : w = v <;> simp [hw]
  map_smul' c x := by ext w; by_cases hw : w = v <;> simp [hw]
 theorem rowMap_det (v : InfinitePlace K) : LinearMap.det (rowMap K v) = (v.mult : ℝ) := by
  have he : LinearMap.toMatrix' (rowMap K v) =
      (1 : Matrix (InfinitePlace K) (InfinitePlace K) ℝ).updateRow v
        (fun w => (w.mult : ℝ)) := by
    ext w z
    simp only [LinearMap.toMatrix'_apply, rowMap, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hw : w = v
    · subst w
      simp [RayCoset.weightedLogSum, Matrix.updateRow, Function.update, Pi.single_apply, eq_comm]
    · simp [hw, Matrix.updateRow, Function.update, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [← LinearMap.det_toMatrix', he]
  have hs : (fun w : InfinitePlace K => (w.mult : ℝ)) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) • (1 : Matrix (InfinitePlace K) (InfinitePlace K) ℝ) w := by
    ext z
    simp [Matrix.one_apply, eq_comm]
  rw [hs, Matrix.det_updateRow_sum]
  simp

 def rowEquiv (v : InfinitePlace K) :
    (InfinitePlace K → ℝ) ≃L[ℝ] (InfinitePlace K → ℝ) :=
  (LinearEquiv.ofIsUnitDet (v := Pi.basisFun ℝ (InfinitePlace K))
    (v' := Pi.basisFun ℝ (InfinitePlace K)) (f := rowMap K v)
    (by rw [LinearMap.det_toMatrix, rowMap_det];
        exact isUnit_iff_ne_zero.mpr (by exact_mod_cast v.mult_ne_zero))).toContinuousLinearEquiv

private theorem weightedLogSum_radialAngularLogMap (sh : ℝ × RayCoset.logHyperplane K) :
    RayCoset.weightedLogSum K (radialAngularLogMap K sh) = sh.1 := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hh : ∑ w : InfinitePlace K, (w.mult : ℝ) * sh.2.val w = 0 := by
    have hmem := (sh.2 : RayCoset.logHyperplane K).property
    change RayCoset.weightedLogSum K sh.2.val = 0 at hmem
    simpa [RayCoset.weightedLogSum] using hmem
  simp only [RayCoset.weightedLogSum, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, radialAngularLogMap, mul_add, Finset.sum_add_distrib]
  rw [hh, add_zero, ← Finset.sum_mul]
  have hs : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
  rw [hs]
  field_simp

theorem map_volume_prod_normalizedLogHaar_radialAngularLogMap :
    Measure.map (radialAngularLogMap K)
      (volume.prod (normalizedLogHaar K)) = volume := by
  let v := Units.dirichletUnitTheorem.w₀ (K := K)
  let c := ENNReal.ofReal (1 / (v.mult : ℝ))
  let coord := logHyperplaneCoordinateEquiv K v
  let e := ((rowEquiv K v).toHomeomorph.toMeasurableEquiv).trans (split v)
  have hr : Measurable (radialAngularLogMap K) := by
    apply measurable_pi_lambda
    intro w
    exact (measurable_fst.div_const _).add
      ((measurable_pi_apply w).comp (measurable_subtype_coe.comp measurable_snd))
  have hv : (v.mult : ℝ) ≠ 0 := by exact_mod_cast v.mult_ne_zero
  have er (x : InfinitePlace K → ℝ) : e x =
      (RayCoset.weightedLogSum K x, fun w : {w : InfinitePlace K // w ≠ v} => x w.val) := by
    apply Prod.ext
    · change Function.update x v (RayCoset.weightedLogSum K x) v = _
      simp
    · funext w
      change Function.update x v (RayCoset.weightedLogSum K x) w.val = _
      simp [w.property]
  have hev : Measure.map e volume = c • (volume.prod volume) := by
    change Measure.map ((split v) ∘ (rowEquiv K v)) volume = _
    rw [← Measure.map_map (split v).measurable (rowEquiv K v).continuous.measurable]
    have hrow : Measure.map (rowEquiv K v) volume = c • volume := by
      change Measure.map (rowMap K v) volume = _
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [rowMap_det]; exact hv),
        rowMap_det, abs_of_pos (inv_pos.mpr (by exact_mod_cast v.mult_pos))]
      simp [c, one_div]
    rw [hrow, Measure.map_smul c (split v).measurable.aemeasurable, (split_mp v).map_eq]
    rfl
  let shear : ℝ × ({w : InfinitePlace K // w ≠ v} → ℝ) →
      ℝ × ({w : InfinitePlace K // w ≠ v} → ℝ) :=
    fun sx => (sx.1, fun w => sx.1 / (Module.finrank ℚ K : ℝ) + sx.2 w)
  have hs : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
    exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun s (x : {w : InfinitePlace K // w ≠ v} → ℝ) =>
        fun w => s / (Module.finrank ℚ K : ℝ) + x w)
      (by
        apply measurable_pi_lambda
        intro w
        exact (measurable_fst.div_const _).add ((measurable_pi_apply w).comp measurable_snd))
      (Filter.Eventually.of_forall (fun s =>
        (measurePreserving_add_left (volume : Measure ({w : InfinitePlace K // w ≠ v} → ℝ))
          (fun _ => s / (Module.finrank ℚ K : ℝ))).map_eq))
  have hc : Measure.map (Prod.map (id : ℝ → ℝ) coord.symm) (volume.prod volume) =
      volume.prod (Measure.map coord.symm volume) := by
    rw [← Measure.map_prod_map _ _ measurable_id coord.symm.continuous.measurable,
      Measure.map_id]
  have hecomp : e ∘ radialAngularLogMap K ∘ Prod.map (id : ℝ → ℝ) coord.symm = shear := by
    funext sx
    rw [Function.comp_apply, Function.comp_apply, er,
      weightedLogSum_radialAngularLogMap]
    apply Prod.ext
    · rfl
    funext w
    change sx.1 / (Module.finrank ℚ K : ℝ) +
        (coord.symm sx.2).val w.val = _
    have heval := congr_fun (coord.apply_symm_apply sx.2) w
    change (coord.symm sx.2).val w.val = sx.2 w at heval
    exact congrArg (_ + ·) heval
  apply e.measurableEmbedding.map_injective
  rw [hev]
  change Measure.map e (Measure.map (radialAngularLogMap K)
    (volume.prod (c • Measure.map coord.symm volume))) = _
  rw [Measure.prod_smul_right, Measure.map_smul c hr.aemeasurable,
    Measure.map_smul c e.measurable.aemeasurable]
  congr 1
  rw [← hc, Measure.map_map hr (measurable_id.prodMap coord.symm.continuous.measurable),
    Measure.map_map e.measurable (hr.comp (measurable_id.prodMap coord.symm.continuous.measurable)),
    hecomp, hs.map_eq]

def positiveRadialHaar : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (t⁻¹))

private theorem map_log_positiveRadialHaar :
    Measure.map Real.log positiveRadialHaar = volume := by
  have himage : Real.log '' Set.Ioi (0 : ℝ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    exact ⟨Real.exp s, Real.exp_pos s, Real.log_exp s⟩
  have hj := map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure ℝ) measurableSet_Ioi.nullMeasurableSet
    (f := Real.log) (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (t⁻¹))
    (fun t ht => (Real.hasDerivAt_log (ne_of_gt ht)).hasFDerivAt.hasFDerivWithinAt)
    (fun a ha b hb hab => Real.log_injOn_pos ha hb hab)
  rw [himage, Measure.restrict_univ] at hj
  convert hj using 1
  unfold positiveRadialHaar
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  congr 1
  have hd : (ContinuousLinearMap.toSpanSingleton ℝ (t⁻¹)).det = t⁻¹ := by
    have he : (ContinuousLinearMap.toSpanSingleton ℝ (t⁻¹)).toLinearMap =
        t⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext x
      simp [mul_comm]
    rw [ContinuousLinearMap.det, he, LinearMap.det_smul]
    simp
  rw [hd, abs_of_pos (inv_pos.mpr ht)]

def positiveRadialAngularLogMap (th : ℝ × RayCoset.logHyperplane K) :
    InfinitePlace K → ℝ :=
  radialAngularLogMap K (Real.log th.1, th.2)

theorem map_positiveRadialHaar_prod_normalizedLogHaar :
    Measure.map (positiveRadialAngularLogMap K)
      (positiveRadialHaar.prod (normalizedLogHaar K)) = volume := by
  letI : SFinite positiveRadialHaar := by
    unfold positiveRadialHaar
    infer_instance
  have hm : Measurable (radialAngularLogMap K) := by
    apply measurable_pi_lambda
    intro v
    exact (measurable_fst.div_const _).add
      ((measurable_pi_apply v).comp (measurable_subtype_coe.comp measurable_snd))
  have hprod : Measure.map (Prod.map Real.log id)
      (positiveRadialHaar.prod (normalizedLogHaar K)) =
      volume.prod (normalizedLogHaar K) := by
    rw [← Measure.map_prod_map _ _ Real.measurable_log measurable_id,
      map_log_positiveRadialHaar, Measure.map_id]
  change Measure.map (radialAngularLogMap K ∘ Prod.map Real.log id) _ = volume
  rw [← Measure.map_map hm (Real.measurable_log.prodMap measurable_id), hprod]
  exact map_volume_prod_normalizedLogHaar_radialAngularLogMap K

end DedekindZetaZeroFree.AbelianQuotient.Theta

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable (K : Type) [Field K] [NumberField K]
variable (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)

def rayUnitRealLogBasis :
    Basis (Fin (NumberField.Units.rank K)) ℝ (logHyperplane K) := by
  letI := isZLattice_rayUnitLogLattice K m hm
  exact (rayUnitLogBasis K m hm).ofZLatticeBasis ℝ

def rayUnitHalfOpenDomain : Set (logHyperplane K) :=
  ZSpan.fundamentalDomain (rayUnitRealLogBasis K m hm)

theorem measurableSet_rayUnitHalfOpenDomain :
    MeasurableSet (rayUnitHalfOpenDomain K m hm) := by
  exact ZSpan.fundamentalDomain_measurableSet _

theorem isCompact_closure_rayUnitHalfOpenDomain :
    IsCompact (closure (rayUnitHalfOpenDomain K m hm)) := by
  exact (ZSpan.fundamentalDomain_isBounded _).isCompact_closure

theorem isAddFundamentalDomain_rayUnitHalfOpenDomain :
    IsAddFundamentalDomain (rayUnitLogLattice K m)
      (rayUnitHalfOpenDomain K m hm) (Theta.normalizedLogHaar K) := by
  letI := isZLattice_rayUnitLogLattice K m hm
  exact ZLattice.isAddFundamentalDomain (rayUnitLogBasis K m hm) _

def rayUnitDomainVolume : ℝ :=
  (Theta.normalizedLogHaar K).real (rayUnitHalfOpenDomain K m hm)

theorem measure_rayUnitHalfOpenDomain_lt_top :
    Theta.normalizedLogHaar K (rayUnitHalfOpenDomain K m hm) < ⊤ := by
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.MixedGaussianProduct
section







noncomputable section

open Classical NumberField NumberField.InfinitePlace MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

private theorem positive_prod_cpow {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ t, 0 ≤ a i) (s : ℂ) :
    (∏ i ∈ t, (a i : ℂ) ^ s) = ((∏ i ∈ t, a i : ℝ) : ℂ) ^ s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (ha i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

private theorem place_integral (x : K) (hx : x ≠ 0) (s : ℂ) (hs : 0 < s.re)
    (v : InfinitePlace K) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
        Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2)) =
      (if IsReal v then (1 / 2 : ℂ) * Complex.Gammaℝ s
        else (1 / 4 : ℂ) * Complex.Gammaℂ s) *
      ((v x ^ v.mult : ℝ) : ℂ) ^ (-s) := by
  classical
  have ha : 0 < v x := pos_iff.mpr hx
  have hp : ((v x ^ v.mult : ℝ) : ℂ) ^ (-s) =
      (v x : ℂ) ^ ((v.mult : ℂ) * (-s)) := by
    rw [← Real.rpow_natCast, ← Complex.cpow_mul_ofReal_nonneg ha.le]
    simp
  rw [hp]
  rcases isReal_or_isComplex v with hv | hv
  · rw [if_pos hv, hv.mult_eq_one]
    simp only [Nat.cast_one, one_mul]
    convert gaussian_real_place_mellin s (v x) hs ha using 1
    · push_cast
      congr! 2
      ring_nf
    · ring
  · rw [if_neg (not_isReal_iff_isComplex.mpr hv), hv.mult_eq_two]
    simp only [Nat.cast_ofNat]
    convert gaussian_complex_place_mellin s (v x) hs ha using 1
    · push_cast
      congr! 2
      ring_nf
    · ring

theorem integrable_mixedMellinGaussian (x : K) (hx : x ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (mixedMellinGaussian K x s)
      (Measure.pi (fun _v : InfinitePlace K ↦
        (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
  classical
  unfold mixedMellinGaussian
  apply Integrable.fintype_prod (f := fun (v : InfinitePlace K) (q : ℝ) ↦
    (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2))
  intro v
  have ha : 0 < v x := pos_iff.mpr hx
  rcases isReal_or_isComplex v with hv | hv
  · convert integrableOn_gaussian_real_place_mellin s (v x) hs ha using 1
    simp only [hv.mult_eq_one, Nat.cast_one, one_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, IntegrableOn]
    congr! 2
    push_cast
    ring_nf
  · convert integrableOn_gaussian_complex_place_mellin s (v x) hs ha using 1
    simp only [hv.mult_eq_two, Nat.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_pow, IntegrableOn]
    congr! 2
    push_cast
    ring_nf

theorem integral_mixedMellinGaussian (x : K) (hx : x ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ q : InfinitePlace K → ℝ, mixedMellinGaussian K x s q
      ∂Measure.pi (fun _v : InfinitePlace K ↦
        (volume : Measure ℝ).restrict (Set.Ioi 0))) =
      (1 / 2 : ℂ) ^ nrRealPlaces K *
        (1 / 4 : ℂ) ^ nrComplexPlaces K *
        Complex.Gammaℝ s ^ nrRealPlaces K *
        Complex.Gammaℂ s ^ nrComplexPlaces K *
        ((|Algebra.norm ℚ x| : ℚ) : ℂ) ^ (-s) := by
  classical
  unfold mixedMellinGaussian
  rw [integral_fintype_prod_eq_prod (fun (v : InfinitePlace K) (q : ℝ) ↦
    (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2))]
  simp_rw [place_integral K x hx s hs]
  rw [Finset.prod_mul_distrib, positive_prod_cpow]
  · rw [prod_eq_abs_norm]
    have hc : (∏ v : InfinitePlace K,
        if IsReal v then (1 / 2 : ℂ) * Complex.Gammaℝ s
          else (1 / 4 : ℂ) * Complex.Gammaℂ s) =
        ((1 / 2 : ℂ) * Complex.Gammaℝ s) ^ nrRealPlaces K *
          ((1 / 4 : ℂ) * Complex.Gammaℂ s) ^ nrComplexPlaces K := by
      rw [prod_eq_prod_mul_prod]
      have hr (v : {v : InfinitePlace K // IsReal v}) : IsReal v.val := v.property
      have hi (v : {v : InfinitePlace K // IsComplex v}) : ¬IsReal v.val :=
        not_isReal_iff_isComplex.mpr v.property
      simp only [hr, hi, if_true, if_false, Finset.prod_const, Finset.card_univ,
        nrRealPlaces, nrComplexPlaces]
    rw [hc, Rat.cast_abs]
    norm_cast
    ring
  · intro v hv
    exact pow_nonneg (AbsoluteValue.nonneg _ _) _

theorem norm_mixedMellinGaussian_eq_realPart (x : K) (s : ℂ)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    ‖mixedMellinGaussian K x s q‖ =
      ‖mixedMellinGaussian K x (s.re : ℂ) q‖ := by
  rw [norm_mixedMellinGaussian K x s q hq,
    norm_mixedMellinGaussian K x (s.re : ℂ) q hq]
  simp

private theorem kernel_real_norm (x : K) (σ : ℝ) (q : InfinitePlace K → ℝ)
    (hq : ∀ v, 0 < q v) :
    mixedMellinGaussian K x (σ : ℂ) q =
      (‖mixedMellinGaussian K x (σ : ℂ) q‖ : ℂ) := by
  rw [norm_mixedMellinGaussian K x (σ : ℂ) q hq]
  unfold mixedMellinGaussian
  simp only [Complex.ofReal_re, Complex.ofReal_prod, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one]
  apply Finset.prod_congr rfl
  intro v hv
  rw [Complex.ofReal_cpow (hq v).le]
  push_cast
  ring_nf

private theorem positive_coordinates_ae :
    ∀ᵐ q : InfinitePlace K → ℝ ∂Measure.pi (fun _v : InfinitePlace K ↦
      (volume : Measure ℝ).restrict (Set.Ioi 0)), ∀ v, 0 < q v := by
  apply Filter.eventually_all.mpr
  intro v
  exact (MeasureTheory.Measure.tendsto_eval_ae_ae (i := v)).eventually
    (ae_restrict_mem measurableSet_Ioi)

theorem integral_norm_mixedMellinGaussian (x : K) (hx : x ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ q : InfinitePlace K → ℝ, ‖mixedMellinGaussian K x s q‖
      ∂Measure.pi (fun _v : InfinitePlace K ↦
        (volume : Measure ℝ).restrict (Set.Ioi 0))) =
      (1 / 2 : ℝ) ^ nrRealPlaces K *
        (1 / 4 : ℝ) ^ nrComplexPlaces K *
        ‖Complex.Gammaℝ (s.re : ℂ)‖ ^ nrRealPlaces K *
        ‖Complex.Gammaℂ (s.re : ℂ)‖ ^ nrComplexPlaces K *
        ((|Algebra.norm ℚ x| : ℚ) : ℝ) ^ (-s.re) := by
  let μ := Measure.pi (fun _v : InfinitePlace K ↦
    (volume : Measure ℝ).restrict (Set.Ioi 0))
  have heq : (∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) =
      ∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ := by
    apply integral_congr_ae
    exact (positive_coordinates_ae K).mono fun q hq ↦
      norm_mixedMellinGaussian_eq_realPart K x s q hq
  have hi : (∫ q, mixedMellinGaussian K x (s.re : ℂ) q ∂μ) =
      (((∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact (positive_coordinates_ae K).mono fun q hq ↦ kernel_real_norm K x s.re q hq
  have hn : ‖∫ q, mixedMellinGaussian K x (s.re : ℂ) q ∂μ‖ =
      ∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ := by
    rw [hi, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun q ↦ norm_nonneg _)]
  change (∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) = _
  rw [heq, ← hn]
  change ‖∫ q, mixedMellinGaussian K x (s.re : ℂ) q
    ∂Measure.pi (fun _v : InfinitePlace K ↦
      (volume : Measure ℝ).restrict (Set.Ioi 0))‖ = _
  rw [integral_mixedMellinGaussian K x hx (s.re : ℂ) (by simpa using hs)]
  simp only [norm_mul, norm_pow]
  have hnorm : 0 < ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
    have hprod : 0 < ∏ v : InfinitePlace K, v x ^ v.mult :=
      Finset.prod_pos fun v hv ↦ pow_pos (pos_iff.mpr hx) _
    rwa [prod_eq_abs_norm] at hprod
  rw [show (-(s.re : ℂ)) = ((-s.re : ℝ) : ℂ) by simp,
    ← Complex.ofReal_ratCast, Complex.norm_cpow_eq_rpow_re_of_pos hnorm]
  norm_num

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RayThetaKernelsAndZeroModes
section









noncomputable section

open Classical NumberField MeasureTheory
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayTheta

variable (K : Type) [Field K] [NumberField K]

def q (t : ℝ) (h : RayCoset.logHyperplane K) : InfinitePlace K → ℝ :=
  fun v => t ^ (Module.finrank ℚ K : ℝ)⁻¹ * Real.exp (h.val v)

variable {K}

def fδ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (t : ℝ) : ℂ :=
  if 0 < t then
    (RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹ *
      ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
        ∑' ℓ : RayCoset.normalizedLattice D,
          RayParity.gδ K δ (RayParity.Q K (q K t h)
            (RayCoset.normalizedBasepoint D + (ℓ : euclidean.mixedSpace K)))
        ∂Theta.normalizedLogHaar K
  else 0

def gδDual (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (t : ℝ) : ℂ :=
  if 0 < t then
    ((RayCoset.rayUnitTorsionCard K D.m : ℂ) *
      (RayCoset.modulusCovolume K D.m : ℂ))⁻¹ *
      ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
        ∑' lam : Theta.dualLattice (RayCoset.normalizedLattice D),
          Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
            (inner ℝ (lam : euclidean.mixedSpace K)
              (RayCoset.normalizedBasepoint D) : ℂ)) *
            RayParity.gδ K δ (RayParity.Q K (q K t (-h))
              (lam : euclidean.mixedSpace K))
        ∂Theta.normalizedLogHaar K
  else 0

def f0δ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) : ℂ :=
  if δ = ∅ ∧ (0 : euclidean.mixedSpace K) ∈ RayCoset.normalizedAffineCoset D then
    (RayCoset.rayUnitDomainVolume K D.m D.modulus_ne_bot : ℂ) /
      (RayCoset.rayUnitTorsionCard K D.m : ℂ)
  else 0

def g0δ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) : ℂ :=
  if δ = ∅ then
    (RayCoset.rayUnitDomainVolume K D.m D.modulus_ne_bot : ℂ) /
      ((RayCoset.rayUnitTorsionCard K D.m : ℂ) *
        (RayCoset.modulusCovolume K D.m : ℂ))
  else 0

end DedekindZetaZeroFree.AbelianQuotient.RayTheta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ParityShapeBounds
section









noncomputable section

open Classical NumberField
open NumberField.mixedEmbedding
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree

variable (K : Type) [Field K] [NumberField K]

private theorem parityContinuous (δ : Finset (RayCoset.RealPlaces K)) :
    Continuous (RayParity.gδ K δ) := by
  unfold RayParity.gδ Theta.latticeGaussian
  fun_prop

private theorem parityPolynomialBound (δ : Finset (RayCoset.RealPlaces K)) (y : euclidean.mixedSpace K) :
 ‖RayParity.gδ K δ y‖ ≤ (1 + ‖y‖) ^ δ.card * Real.exp (-Real.pi * ‖y‖ ^ 2) := by
  rw [RayParity.gδ, norm_mul, Theta.norm_latticeGaussian]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [norm_prod]
  calc
    _ ≤ ∏ v ∈ δ, (1 + ‖y‖) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs, Theta.traceRealCoordinateCLM_apply]
      have hb := PiLp.norm_apply_le (Theta.traceCoordinates K y) (Sum.inl v)
      rw [LinearIsometryEquiv.norm_map] at hb
      exact hb.trans (by linarith [norm_nonneg y]))
    _ = _ := by simp

private theorem parityScaleRadial (q : NumberField.InfinitePlace K → ℝ) (x : euclidean.mixedSpace K) (r : ℝ) :
 RayParity.Q K (fun v => r * q v) x = r • RayParity.Q K q x := by
  unfold RayParity.Q
  have he : (fun v => r * q v) = r • q := rfl
  rw [he, map_smul, smul_mul_assoc, map_smul]
private theorem parityCompactLower (S : Set (RayCoset.logHyperplane K)) (hS : IsCompact S) :
 ∃ m : ℝ, 0 < m ∧ ∀ h ∈ S, ∀ x : euclidean.mixedSpace K,
   m * ‖x‖ ≤ ‖RayParity.Q K (fun v => Real.exp (h.val v)) x‖ := by
  let T := S ×ˢ Metric.sphere (0 : euclidean.mixedSpace K) 1
  have hT : IsCompact T := hS.prod (isCompact_sphere 0 1)
  have hc : Continuous (fun hx : RayCoset.logHyperplane K × euclidean.mixedSpace K =>
      ‖RayParity.Q K (fun v => Real.exp (hx.1.val v)) hx.2‖) := by
    apply Continuous.norm
    unfold RayParity.Q
    apply (Theta.traceToMixed K).symm.continuous.comp
    apply Continuous.mul
    · apply mixedSpaceOfRealSpace.continuous.comp
      apply continuous_pi
      intro v
      exact Real.continuous_exp.comp ((continuous_apply v).comp (continuous_subtype_val.comp continuous_fst))
    · exact (Theta.traceToMixed K).continuous.comp continuous_snd
  obtain ⟨m, hm, hb⟩ := hT.exists_forall_le' hc.continuousOn (a := 0) (by
    rintro ⟨h,x⟩ ⟨hh,hx⟩
    apply norm_pos_iff.mpr
    rw [RayParity.Q_eq_traceRadialScale K _ (fun v => (Real.exp_pos _).ne')]
    intro hz
    have hx0 : x = 0 := (Theta.traceRadialScale K (fun v => Real.exp (h.val v))
      (fun v => (Real.exp_pos _).ne')).injective (by simpa using hz)
    simpa [hx0] using hx)
  refine ⟨m, hm, ?_⟩
  intro h hh x
  by_cases hx : x = 0
  · simp [hx, RayParity.Q]
  · have hunit : (‖x‖⁻¹ : ℝ) • x ∈ Metric.sphere (0 : euclidean.mixedSpace K) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using (norm_smul_inv_norm (𝕜 := ℝ) hx)
    have hb' := hb (h, (‖x‖⁻¹ : ℝ) • x) ⟨hh, hunit⟩
    have he : RayParity.Q K (fun v => Real.exp (h.val v)) ((‖x‖⁻¹ : ℝ) • x) =
       (‖x‖⁻¹ : ℝ) • RayParity.Q K (fun v => Real.exp (h.val v)) x := by
      unfold RayParity.Q
      rw [map_smul, mul_smul_comm, map_smul]
    rw [he, _root_.norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hb'
    have := mul_le_mul_of_nonneg_left hb' (norm_nonneg x)
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp at this
    nlinarith

theorem thetaParityShapeBounds
    (δ : Finset (RayCoset.RealPlaces K))
    (S : Set (RayCoset.logHyperplane K)) (hS : IsCompact S) :
    ∃ P c : ℝ, 0 < P ∧ 0 < c ∧
      ∀ t : ℝ, 0 < t → ∀ h ∈ S, ∀ x : euclidean.mixedSpace K,
        ‖RayParity.gδ K δ
          (RayParity.Q K
            (fun v => t ^ (1 / (Module.finrank ℚ K : ℝ)) * Real.exp (h.val v)) x)‖ ≤
          P * Real.exp (-c * t ^ (2 / (Module.finrank ℚ K : ℝ)) * ‖x‖ ^ 2) ∧
        ‖RayParity.gδ K δ
          (RayParity.Q K
            (fun v => t ^ (1 / (Module.finrank ℚ K : ℝ)) * Real.exp ((-h).val v)) x)‖ ≤
          P * Real.exp (-c * t ^ (2 / (Module.finrank ℚ K : ℝ)) * ‖x‖ ^ 2) := by
  let T := S ∪ Neg.neg '' S
  have hT : IsCompact T := hS.union (hS.image continuous_neg)
  obtain ⟨m, hm, hb⟩ := parityCompactLower K T hT
  obtain ⟨P, hP, hpoly⟩ := thetaPolynomialGaussianAbsorption δ.card Real.pi Real.pi_pos
  refine ⟨P, (Real.pi / 2) * m ^ 2, hP, mul_pos (by positivity) (sq_pos_of_pos hm), ?_⟩
  have hbound : ∀ t : ℝ, 0 < t → ∀ h ∈ T, ∀ x : euclidean.mixedSpace K,
        ‖RayParity.gδ K δ
          (RayParity.Q K
            (fun v => t ^ (1 / (Module.finrank ℚ K : ℝ)) * Real.exp (h.val v)) x)‖ ≤
          P * Real.exp (-((Real.pi / 2) * m ^ 2) * t ^ (2 / (Module.finrank ℚ K : ℝ)) * ‖x‖ ^ 2) := by
    intro t ht h hh x
    let r := t ^ (1 / (Module.finrank ℚ K : ℝ))
    let y := RayParity.Q K (fun v => t ^ (1 / (Module.finrank ℚ K : ℝ)) * Real.exp (h.val v)) x
    have hr : 0 < r := Real.rpow_pos_of_pos ht _
    have hy : y = r • RayParity.Q K (fun v => Real.exp (h.val v)) x := parityScaleRadial K _ _ _
    have hlower : r * (m * ‖x‖) ≤ ‖y‖ := by
      rw [hy, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hb h hh x) hr.le
    have hsquare : m ^ 2 * r ^ 2 * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have : (r * (m * ‖x‖)) ^ 2 ≤ ‖y‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlower 2
      nlinarith
    have hrpow : r ^ 2 = t ^ (2 / (Module.finrank ℚ K : ℝ)) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      ring
    calc
      _ ≤ (1 + ‖y‖) ^ δ.card * Real.exp (-Real.pi * ‖y‖ ^ 2) := parityPolynomialBound K δ y
      _ ≤ P * Real.exp (-(Real.pi / 2) * ‖y‖ ^ 2) := hpoly _ (norm_nonneg y)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        apply Real.exp_le_exp.mpr
        rw [← hrpow]
        nlinarith [Real.pi_pos]
  intro t ht h hh x
  exact ⟨hbound t ht h (Or.inl hh) x,
    hbound t ht (-h) (Or.inr ⟨h, hh, rfl⟩) x⟩

theorem continuousOn_thetaParityShape
    (δ : Finset (RayCoset.RealPlaces K)) :
    ContinuousOn
      (fun thx : ℝ × (RayCoset.logHyperplane K × euclidean.mixedSpace K) =>
        RayParity.gδ K δ
          (RayParity.Q K
            (fun v => thx.1 ^ (1 / (Module.finrank ℚ K : ℝ)) *
              Real.exp (thx.2.1.val v)) thx.2.2))
      {thx | 0 < thx.1} := by
  apply (parityContinuous K δ).comp_continuousOn
  unfold RayParity.Q
  apply (Theta.traceToMixed K).symm.continuous.comp_continuousOn
  apply ContinuousOn.mul
  · apply mixedSpaceOfRealSpace.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro v
    apply ContinuousOn.mul
    · exact continuousOn_fst.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
    · exact (Real.continuous_exp.comp ((continuous_apply v).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).continuousOn
  · exact (Theta.traceToMixed K).continuous.comp_continuousOn
      (continuous_snd.comp continuous_snd).continuousOn

theorem continuousOn_thetaParityShape_neg
    (δ : Finset (RayCoset.RealPlaces K)) :
    ContinuousOn
      (fun thx : ℝ × (RayCoset.logHyperplane K × euclidean.mixedSpace K) =>
        RayParity.gδ K δ
          (RayParity.Q K
            (fun v => thx.1 ^ (1 / (Module.finrank ℚ K : ℝ)) *
              Real.exp ((-thx.2.1).val v)) thx.2.2))
      {thx | 0 < thx.1} := by
  apply (parityContinuous K δ).comp_continuousOn
  unfold RayParity.Q
  apply (Theta.traceToMixed K).symm.continuous.comp_continuousOn
  apply ContinuousOn.mul
  · apply mixedSpaceOfRealSpace.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro v
    apply ContinuousOn.mul
    · exact continuousOn_fst.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
    · exact (Real.continuous_exp.comp ((continuous_apply v).comp
        (continuous_subtype_val.comp (continuous_neg.comp (continuous_fst.comp continuous_snd))))).continuousOn
  · exact (Theta.traceToMixed K).continuous.comp_continuousOn
      (continuous_snd.comp continuous_snd).continuousOn

theorem thetaParity_zero (δ : Finset (RayCoset.RealPlaces K)) :
    RayParity.gδ K δ (0 : euclidean.mixedSpace K) =
      if δ = ∅ then (1 : ℂ) else 0 := by
  by_cases h : δ = ∅
  · simp [h, RayParity.gδ, Theta.latticeGaussian]
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h
    simp only [h, if_false, RayParity.gδ, map_zero, Complex.ofReal_zero]
    rw [Finset.prod_eq_zero hv (by simp), zero_mul]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.GaussianSeriesContinuity
section








noncomputable section
open Classical

namespace DedekindZetaZeroFree.Hecke.AnalyticTailHelper

theorem continuous_tsum_of_compact_gaussian_bound
    {ι E H : Type*} [NormedAddCommGroup E]
    [TopologicalSpace H] [LocallyCompactSpace H]
    (y : ι → E)
    (hs : ∀ a : ℝ, 0 < a → Summable (fun i => Real.exp (-a * ‖y i‖ ^ 2)))
    (c : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C)
    (k : H → E → ℂ)
    (hcont : ∀ i, Continuous (fun h => k h (y i)))
    (hk : ∀ S : Set H, IsCompact S → ∃ P a : ℝ, 0 ≤ P ∧ 0 < a ∧
      ∀ h ∈ S, ∀ i, ‖k h (y i)‖ ≤ P * Real.exp (-a * ‖y i‖ ^ 2)) :
    Continuous (fun h => ∑' i, c i * k h (y i)) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  obtain ⟨S, hS, hSh⟩ := exists_compact_mem_nhds h
  obtain ⟨P, a, hP, ha, hb⟩ := hk S hS
  have hs' := (hs a ha).mul_left (C * P)
  have hbound : ∀ i, ∀ h ∈ S,
      ‖c i * k h (y i)‖ ≤ (C * P) * Real.exp (-a * ‖y i‖ ^ 2) := by
    intro i h hh
    rw [norm_mul]
    calc
      ‖c i‖ * ‖k h (y i)‖ ≤ C * (P * Real.exp (-a * ‖y i‖ ^ 2)) :=
        mul_le_mul (hc i) (hb h hh i) (norm_nonneg _) hC
      _ = (C * P) * Real.exp (-a * ‖y i‖ ^ 2) := by ring
  exact (continuousOn_tsum (fun i => ((continuous_const).mul (hcont i)).continuousOn)
    hs' hbound).continuousAt hSh

set_option maxHeartbeats 800000 in

theorem continuous_tsum_thetaParityShape
    (K : Type) [Field K] [NumberField K] {ι : Type*}
    (δ : Finset (DedekindZetaZeroFree.AbelianQuotient.RayCoset.RealPlaces K))
    (u : ℝ) (hu : 0 < u)
    (y : ι → NumberField.mixedEmbedding.euclidean.mixedSpace K)
    (hs : ∀ a : ℝ, 0 < a → Summable (fun i => Real.exp (-a * ‖y i‖ ^ 2)))
    (c : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    Continuous (fun h : DedekindZetaZeroFree.AbelianQuotient.RayCoset.logHyperplane K =>
      ∑' i, c i * DedekindZetaZeroFree.AbelianQuotient.RayParity.gδ K δ
        (DedekindZetaZeroFree.AbelianQuotient.RayParity.Q K
          (DedekindZetaZeroFree.AbelianQuotient.RayTheta.q K u h) (y i))) := by
  apply continuous_tsum_of_compact_gaussian_bound y hs c hC hc
    (fun (h : DedekindZetaZeroFree.AbelianQuotient.RayCoset.logHyperplane K) z =>
      DedekindZetaZeroFree.AbelianQuotient.RayParity.gδ K δ
        (DedekindZetaZeroFree.AbelianQuotient.RayParity.Q K
          (DedekindZetaZeroFree.AbelianQuotient.RayTheta.q K u h) z))
  · intro i
    have he := DedekindZetaZeroFree.continuousOn_thetaParityShape K δ
    have hm : Continuous (fun h : DedekindZetaZeroFree.AbelianQuotient.RayCoset.logHyperplane K =>
        (u, (h, y i))) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    unfold DedekindZetaZeroFree.AbelianQuotient.RayTheta.q
    simpa only [Function.comp_def, one_div] using he.comp_continuous hm (fun h => hu)
  · intro S hS
    obtain ⟨P, a, hP, ha, hb⟩ := DedekindZetaZeroFree.thetaParityShapeBounds K δ S hS
    refine ⟨P, a * u ^ (2 / (Module.finrank ℚ K : ℝ)), hP.le,
      mul_pos ha (Real.rpow_pos_of_pos hu _), ?_⟩
    intro h hh i
    unfold DedekindZetaZeroFree.AbelianQuotient.RayTheta.q
    simpa only [one_div, neg_mul, mul_assoc] using (hb u hu h hh (y i)).1

end DedekindZetaZeroFree.Hecke.AnalyticTailHelper

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.AveragedContinuity
section









noncomputable section

open Classical NumberField NumberField.mixedEmbedding MeasureTheory

namespace DedekindZetaZeroFree

open AbelianQuotient

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1600000

private theorem continuousOn_rayAverage
    (D : RayCoset.Data K) (L : Submodule ℤ (euclidean.mixedSpace K))
    [DiscreteTopology L] [Countable L]
    (z : euclidean.mixedSpace K)
    (F : ℝ → RayCoset.logHyperplane K → L → ℂ)
    (hF : ∀ i, ContinuousOn (fun th : ℝ × RayCoset.logHyperplane K => F th.1 th.2 i)
      (Set.Ioi 0 ×ˢ closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)))
    (hb : ∃ P c : ℝ, 0 < P ∧ 0 < c ∧ ∀ t, 0 < t →
      ∀ h ∈ closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot), ∀ i : L,
        ‖F t h i‖ ≤ P * Real.exp (-c * t ^ (2 / (Module.finrank ℚ K : ℝ)) *
          ‖z + (i : euclidean.mixedSpace K)‖ ^ 2)) :
    ContinuousOn (fun t => ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
      ∑' i : L, F t h i ∂Theta.normalizedLogHaar K) (Set.Ioi 0) := by
  obtain ⟨P, c, hP, hc, hb⟩ := hb
  refine (thetaDominatedAngularContinuity (Theta.normalizedLogHaar K)
    (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
    (closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot))
    (RayCoset.measurableSet_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
    (RayCoset.measure_rayUnitHalfOpenDomain_lt_top K D.m D.modulus_ne_bot)
    (RayCoset.isCompact_closure_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
    subset_closure F hF ?_).2.2.1
  intro a b ha hab
  let A := c * a ^ (2 / (Module.finrank ℚ K : ℝ))
  have hA : 0 < A := mul_pos hc (Real.rpow_pos_of_pos ha _)
  refine ⟨fun i : L => P * Real.exp (-A * ‖z + (i : euclidean.mixedSpace K)‖ ^ 2),
    (summable_shiftedGaussian L z hA).mul_left P,
    fun i => mul_nonneg hP.le (Real.exp_pos _).le, ?_⟩
  intro t ht h hh i
  refine (hb t (lt_of_lt_of_le ha ht.1) h hh i).trans ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  apply Real.exp_le_exp.mpr
  have hp : a ^ (2 / (Module.finrank ℚ K : ℝ)) ≤
      t ^ (2 / (Module.finrank ℚ K : ℝ)) :=
    Real.rpow_le_rpow ha.le ht.1 (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  dsimp [A]
  nlinarith [sq_nonneg ‖z + (i : euclidean.mixedSpace K)‖,
    mul_le_mul_of_nonneg_left hp hc.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
      (sq_nonneg ‖z + (i : euclidean.mixedSpace K)‖)]

theorem rayTheta_continuousOn_fδ
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    ContinuousOn (RayTheta.fδ D δ) (Set.Ioi (0 : ℝ)) := by
  let F := fun t h (i : RayCoset.normalizedLattice D) =>
    RayParity.gδ K δ (RayParity.Q K (RayTheta.q K t h)
      (RayCoset.normalizedBasepoint D + (i : euclidean.mixedSpace K)))
  have hF : ∀ i, ContinuousOn (fun th : ℝ × RayCoset.logHyperplane K => F th.1 th.2 i)
      (Set.Ioi 0 ×ˢ closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)) := by
    intro i
    change ContinuousOn (fun th : ℝ × RayCoset.logHyperplane K =>
      RayParity.gδ K δ (RayParity.Q K
        (fun v => th.1 ^ (Module.finrank ℚ K : ℝ)⁻¹ * Real.exp (th.2.val v))
        (RayCoset.normalizedBasepoint D + (i : euclidean.mixedSpace K)))) _
    simpa only [one_div, Function.comp_def] using
      (continuousOn_thetaParityShape K δ).comp
        (f := fun th : ℝ × RayCoset.logHyperplane K =>
          (th.1, th.2, RayCoset.normalizedBasepoint D + (i : euclidean.mixedSpace K)))
        (s := Set.Ioi 0 ×ˢ closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot))
        ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn)
        (fun th hth => hth.1)
  have hb := thetaParityShapeBounds K δ
    (closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot))
    (RayCoset.isCompact_closure_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
  obtain ⟨P, c, hP, hc, hb⟩ := hb
  have hav := continuousOn_rayAverage D (RayCoset.normalizedLattice D)
    (RayCoset.normalizedBasepoint D) F hF ⟨P, c, hP, hc, fun t ht h hh i => by
      change ‖RayParity.gδ K δ (RayParity.Q K
        (fun v => t ^ (Module.finrank ℚ K : ℝ)⁻¹ * Real.exp (h.val v))
        (RayCoset.normalizedBasepoint D + (i : euclidean.mixedSpace K)))‖ ≤ _
      simpa only [one_div] using
        (hb t ht h hh (RayCoset.normalizedBasepoint D + (i : euclidean.mixedSpace K))).1⟩
  refine ((continuousOn_const (c := (RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹)).mul hav).congr ?_
  intro t ht
  change (if 0 < t then _ else _) = _
  rw [if_pos (show 0 < t from ht)]
  rfl

theorem rayTheta_continuousOn_gδDual
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    ContinuousOn (RayTheta.gδDual D δ) (Set.Ioi (0 : ℝ)) := by
  let L := Theta.dualLattice (RayCoset.normalizedLattice D)
  letI : Countable L := countable_of_Lindelof_of_discrete
  let phase := fun i : L => Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
    (inner ℝ (i : euclidean.mixedSpace K) (RayCoset.normalizedBasepoint D) : ℂ))
  have hphase : ∀ i, ‖phase i‖ = 1 := by
    intro i
    rw [Complex.norm_exp]
    simp
  let F := fun t h (i : L) => phase i *
    RayParity.gδ K δ (RayParity.Q K (RayTheta.q K t (-h)) (i : euclidean.mixedSpace K))
  have hF : ∀ i, ContinuousOn (fun th : ℝ × RayCoset.logHyperplane K => F th.1 th.2 i)
      (Set.Ioi 0 ×ˢ closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)) := by
    intro i
    have hm : Continuous (fun th : ℝ × RayCoset.logHyperplane K =>
        (th.1, (th.2, (i : euclidean.mixedSpace K)))) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have h := (continuousOn_thetaParityShape_neg K δ).comp
      (s := Set.Ioi 0 ×ˢ closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot))
      hm.continuousOn (fun th hth => hth.1)
    change ContinuousOn (fun th : ℝ × RayCoset.logHyperplane K => phase i *
      RayParity.gδ K δ (RayParity.Q K
        (fun v => th.1 ^ (Module.finrank ℚ K : ℝ)⁻¹ * Real.exp ((-th.2).val v))
        (i : euclidean.mixedSpace K))) _
    have h' : ContinuousOn (fun th : ℝ × RayCoset.logHyperplane K =>
      RayParity.gδ K δ (RayParity.Q K
        (fun v => th.1 ^ (Module.finrank ℚ K : ℝ)⁻¹ * Real.exp ((-th.2).val v))
        (i : euclidean.mixedSpace K)))
      (Set.Ioi 0 ×ˢ closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)) := by
      simpa only [one_div, Function.comp_def] using h
    exact (continuousOn_const (c := phase i)).mul h'
  obtain ⟨P, c, hP, hc, hb⟩ := thetaParityShapeBounds K δ
    (closure (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot))
    (RayCoset.isCompact_closure_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
  have hav := continuousOn_rayAverage D L 0 F hF ⟨P, c, hP, hc, fun t ht h hh i => by
    change ‖phase i * RayParity.gδ K δ (RayParity.Q K
      (fun v => t ^ (Module.finrank ℚ K : ℝ)⁻¹ * Real.exp ((-h).val v))
      (i : euclidean.mixedSpace K))‖ ≤ _
    simpa only [norm_mul, hphase, one_mul, one_div, zero_add] using
      (hb t ht h hh (i : euclidean.mixedSpace K)).2⟩
  refine ((continuousOn_const (c := ((RayCoset.rayUnitTorsionCard K D.m : ℂ) *
    (RayCoset.modulusCovolume K D.m : ℂ))⁻¹)).mul hav).congr ?_
  intro t ht
  change (if 0 < t then _ else _) = _
  rw [if_pos (show 0 < t from ht)]
  rfl

theorem rayTheta_locallyIntegrableOn_fδ
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    LocallyIntegrableOn (RayTheta.fδ D δ) (Set.Ioi (0 : ℝ)) volume := by
  exact (rayTheta_continuousOn_fδ D δ).locallyIntegrableOn measurableSet_Ioi

theorem rayTheta_locallyIntegrableOn_gδDual
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    LocallyIntegrableOn (RayTheta.gδDual D δ) (Set.Ioi (0 : ℝ)) volume := by
  exact (rayTheta_continuousOn_gδDual D δ).locallyIntegrableOn measurableSet_Ioi

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ParityRayUnitOrbits
section









noncomputable section

open Classical NumberField

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable {K : Type} [Field K] [NumberField K]

def orbitRepresentative (D : Data K) (x : X D) : Cx D := Quotient.out x

@[simp] theorem orbitMk_orbitRepresentative (D : Data K) (x : X D) :
    orbitMk D (orbitRepresentative D x) = x := Quotient.out_eq x

theorem orbitParametrization_bijective (D : Data K) (ρ : X D → Cx D)
    (hρ : ∀ x, orbitMk D (ρ x) = x) :
    Function.Bijective (fun p : X D × U K D.m => p.2 • ρ p.1) := by
  constructor
  · rintro ⟨x, u⟩ ⟨y, v⟩ h
    change u • ρ x = v • ρ y at h
    have horb (z : X D) (w : U K D.m) : orbitMk D (w • ρ z) = z := by
      calc
        orbitMk D (w • ρ z) = orbitMk D (ρ z) := Quotient.sound ⟨w, rfl⟩
        _ = z := hρ z
    have hxy : x = y := by
      rw [← horb x u, ← horb y v, h]
    subst y
    have hv : (u.val : 𝓞 K) = (v.val : 𝓞 K) :=
      mul_right_cancel₀ ((mem_Cnonzero_iff D _).mp (ρ x).property).2
        (congrArg Subtype.val h)
    have huv : u = v := Subtype.ext (Units.val_injective hv)
    subst v
    rfl
  · intro α
    have h : orbitMk D α = orbitMk D (ρ (orbitMk D α)) := (hρ _).symm
    obtain ⟨u, hu⟩ := Quotient.exact h
    exact ⟨(orbitMk D α, u), hu⟩

def orbitProductEquiv (D : Data K) (ρ : X D → Cx D)
    (hρ : ∀ x, orbitMk D (ρ x) = x) : X D × U K D.m ≃ Cx D :=
  Equiv.ofBijective (fun p => p.2 • ρ p.1)
    (orbitParametrization_bijective D ρ hρ)

@[simp] theorem orbitProductEquiv_apply (D : Data K) (ρ : X D → Cx D)
    (hρ : ∀ x, orbitMk D (ρ x) = x) (x : X D) (u : U K D.m) :
    orbitProductEquiv D ρ hρ (x,u) = u • ρ x := rfl

def chosenOrbitProductEquiv (D : Data K) : X D × U K D.m ≃ Cx D :=
  orbitProductEquiv D (orbitRepresentative D) (orbitMk_orbitRepresentative D)

theorem rayUnitLogMap_surjective (m : Ideal (𝓞 K)) :
    Function.Surjective (rayUnitLogMap K m) := by
  intro γ
  obtain ⟨u, hu⟩ := (rayUnitLogEmbedding K m).surjective_rangeRestrict γ.toAdd
  exact ⟨u.toMul, congrArg Multiplicative.ofAdd hu⟩

def absEmbedding (m : Ideal (𝓞 K)) (u : U K m) : InfinitePlace K → ℝ :=
  fun v => v (((u : (𝓞 K)ˣ) : 𝓞 K) : K)

private theorem Q_smul (q : InfinitePlace K → ℝ) (r : ℝ)
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace K) :
    RayParity.Q K q (r • x) = r • RayParity.Q K q x := by
  apply (Theta.traceToMixed K).injective
  simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply, map_smul]
  ext v <;> simp [NumberField.mixedEmbedding.mixedSpaceOfRealSpace, mul_smul_comm]

private theorem Q_realCoordinate (q : InfinitePlace K → ℝ)
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace K) (v : RealPlaces K) :
    Theta.traceRealCoordinateCLM K v (RayParity.Q K q x) =
      q v * Theta.traceRealCoordinateCLM K v x := by
  rw [RayParity.traceRealCoordinateCLM_eq_traceToMixed,
    RayParity.traceRealCoordinateCLM_eq_traceToMixed]
  simp [RayParity.Q, NumberField.mixedEmbedding.mixedSpaceOfRealSpace]

private theorem absEmbedding_real (m : Ideal (𝓞 K)) (u : U K m)
    (v : RealPlaces K) :
    absEmbedding m u v = realEmbedding K v (u.val : K) := by
  change v.val (u.val : K) = _
  rw [← InfinitePlace.norm_embedding_of_isReal v.property, Real.norm_eq_abs]
  exact abs_of_pos (u.property.2 (realEmbedding K v))

private theorem norm_Q_normalized (D : Data K) (q : InfinitePlace K → ℝ)
    (hq : ∀ v, q v ≠ 0) (α : 𝓞 K) :
    ‖RayParity.Q K q (normalizedEmbedding D α)‖ ^ 2 =
      normalizationScale D ^ 2 *
        ∑ v : InfinitePlace K, (v.mult : ℝ) * q v ^ 2 * (v (α : K)) ^ 2 := by
  rw [normalizedEmbedding_apply, Q_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, RayParity.Q_eq_traceRadialScale K q hq,
    Theta.norm_sq_traceRadialScale_traceEmbedding]

theorem gδ_normalizedEmbedding_smul (D : Data K)
    (δ : Finset (RealPlaces K)) (α : Cx D) (u : U K D.m)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    RayParity.gδ K δ
      (RayParity.Q K q (normalizedEmbedding D (u • α).val)) =
    RayParity.gδ K δ
      (RayParity.Q K (fun v => q v * absEmbedding D.m u v)
        (normalizedEmbedding D α.val)) := by
  have habs (v : InfinitePlace K) : 0 < absEmbedding D.m u v := by
    exact v.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr u.val.ne_zero)
  have hq' : ∀ v, q v * absEmbedding D.m u v ≠ 0 :=
    fun v => ne_of_gt (mul_pos (hq v) (habs v))
  have hn : ‖RayParity.Q K q (normalizedEmbedding D (u • α).val)‖ ^ 2 =
      ‖RayParity.Q K (fun v => q v * absEmbedding D.m u v)
        (normalizedEmbedding D α.val)‖ ^ 2 := by
    rw [norm_Q_normalized D q (fun v => (hq v).ne'),
      norm_Q_normalized D _ hq', smul_val]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    simp only [map_mul, absEmbedding]
    ring
  unfold RayParity.gδ
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    congr 1
    simp only [Q_realCoordinate, normalizedEmbedding_apply, map_smul,
      RayParity.traceRealCoordinateCLM_traceEmbedding, smul_val, map_mul,
      smul_eq_mul, absEmbedding_real]
    ring
  · simp only [Theta.latticeGaussian, ← Complex.ofReal_pow, hn]

theorem countable_Cx (D : Data K) : Countable (Cx D) := by
  letI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  letI : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  infer_instance

theorem countable_U (m : Ideal (𝓞 K)) : Countable (U K m) := by
  letI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  letI : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  letI : Countable ((𝓞 K)ˣ) := Units.val_injective.countable
  infer_instance

theorem countable_rayUnitLogLattice (m : Ideal (𝓞 K)) :
    Countable (rayUnitLogLattice K m) := by
  letI := countable_U (K := K) m
  have hc : Countable (Multiplicative (rayUnitLogLattice K m)) :=
    (rayUnitLogMap_surjective (K := K) m).countable
  exact Multiplicative.ofAdd.injective.countable

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ParityScaledMellin
section










noncomputable section

open Classical NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.ScaledMellin

variable {K : Type} [Field K] [NumberField K]

def integrand (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (q : InfinitePlace K → ℝ) : ℂ :=
  if ∀ v, 0 < q v then
    RayParity.gδ K δ
      (RayParity.Q K q (RayCoset.normalizedEmbedding D α.val)) *
      (RayParity.J K q : ℂ) ^ s
  else 0

private theorem representative_ne_zero (D : RayCoset.Data K) (α : RayCoset.Cx D) :
    (α.val : K) ≠ 0 := by
  intro h
  have := (RayCoset.mem_Cnonzero_iff D α.val).mp α.property
  exact this.2 (RingOfIntegers.coe_injective h)

private theorem normalized_real_coordinate (D : RayCoset.Data K) (α : RayCoset.Cx D)
    (v : RayCoset.RealPlaces K) :
    (Theta.traceToMixed K (RayCoset.normalizedEmbedding D α.val)).1 v =
      RayCoset.normalizationScale D * RayCoset.realEmbedding K v (α.val : K) := by
  simp only [RayCoset.normalizedEmbedding_apply, map_smul, Theta.traceEmbedding,
    ContinuousLinearEquiv.apply_symm_apply, Prod.smul_fst, Pi.smul_apply,
    smul_eq_mul, mixedEmbedding_apply_isReal, RayCoset.realEmbedding]

private theorem normalized_real_ne_zero (D : RayCoset.Data K) (α : RayCoset.Cx D) :
    ∀ v : RayCoset.RealPlaces K,
      (Theta.traceToMixed K (RayCoset.normalizedEmbedding D α.val)).1 v ≠ 0 := by
  intro v
  rw [normalized_real_coordinate]
  exact mul_ne_zero (RayCoset.normalizationScale_pos D).ne'
    ((map_ne_zero _).mpr (representative_ne_zero D α))

private theorem normalized_complex_ne_zero (D : RayCoset.Data K) (α : RayCoset.Cx D) :
    ∀ v : {w : InfinitePlace K // IsComplex w},
      (Theta.traceToMixed K (RayCoset.normalizedEmbedding D α.val)).2 v ≠ 0 := by
  intro v
  simp only [RayCoset.normalizedEmbedding_apply, map_smul, Theta.traceEmbedding,
    ContinuousLinearEquiv.apply_symm_apply, Prod.smul_snd, Pi.smul_apply,
    mixedEmbedding_apply_isComplex]
  exact smul_ne_zero (RayCoset.normalizationScale_pos D).ne'
    ((map_ne_zero _).mpr (representative_ne_zero D α))

private theorem sign_pos_mul (r a : ℝ) (hr : 0 < r) :
    Real.sign (r * a) = Real.sign a := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · rw [Real.sign_of_neg hn, Real.sign_of_neg (mul_neg_of_pos_of_neg hr hn)]
  · simp [hz]
  · rw [Real.sign_of_pos hp, Real.sign_of_pos (mul_pos hr hp)]

private theorem integrand_ae (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D) (s : ℂ) :
    integrand D δ α s =ᵐ[μ K] fun q =>
      gδ K δ (Q K q (RayCoset.normalizedEmbedding D α.val)) * (J K q : ℂ) ^ s := by
  filter_upwards [ae_positiveShape K] with q hq
  simp [integrand, hq]

theorem integrable (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (integrand D δ α s) (RayParity.μ K) := by
  exact (integrable_gδ_mellin K δ _ (normalized_real_ne_zero D α)
    (normalized_complex_ne_zero D α) s hs).congr (integrand_ae D δ α s).symm

theorem integral (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ q, integrand D δ α s q ∂(RayParity.μ K)) =
      RayParity.κδ K δ s *
        (RayCoset.signδ D δ (RayCoset.orbitMk D α) : ℂ) *
        (RayCoset.normWeight D (RayCoset.orbitMk D α) : ℂ) ^ (-s) := by
  rw [integral_congr_ae (integrand_ae D δ α s),
    integral_gδ_mellin K δ _ (normalized_real_ne_zero D α)
      (normalized_complex_ne_zero D α) s hs,
    RayCoset.normWeight_eq_archimedeanNorm]
  congr 2
  simp only [RayCoset.signδ_orbitMk, RayCoset.representativeSign, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro v hv
  rw [normalized_real_coordinate, sign_pos_mul _ _ (RayCoset.normalizationScale_pos D)]

theorem integrable_norm (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun q => ‖integrand D δ α s q‖) (RayParity.μ K) := by
  exact (integrable D δ α s hs).norm

private theorem normWeight_pos (D : RayCoset.Data K) (α : RayCoset.Cx D) :
    0 < RayCoset.normWeight D (RayCoset.orbitMk D α) := by
  rw [RayCoset.normWeight_orbitMk]
  unfold RayCoset.representativeNormWeight
  apply div_pos
  · apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_eq_zero_iff.not.mpr (representative_ne_zero D α))
  · exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr D.ideal_ne_bot)

private theorem abs_sign_one (a : ℝ) (ha : a ≠ 0) : |Real.sign a| = 1 := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · simp [Real.sign_of_neg hn]
  · simp [Real.sign_of_pos hp]

private theorem sign_norm_one (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D) :
    ‖(RayCoset.signδ D δ (RayCoset.orbitMk D α) : ℂ)‖ = 1 := by
  simp only [RayCoset.signδ_orbitMk, RayCoset.representativeSign,
    Complex.ofReal_prod, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  apply Finset.prod_eq_one
  intro v hv
  exact abs_sign_one _ ((map_ne_zero _).mpr (representative_ne_zero D α))

private theorem scaled_coordinate (D : RayCoset.Data K) (α : RayCoset.Cx D)
    (q : InfinitePlace K → ℝ) (v : RayCoset.RealPlaces K) :
    Theta.traceRealCoordinateCLM K v (Q K q (RayCoset.normalizedEmbedding D α.val)) =
      q v * (RayCoset.normalizationScale D * RayCoset.realEmbedding K v (α.val : K)) := by
  rw [traceRealCoordinateCLM_eq_traceToMixed]
  simp only [Q, ContinuousLinearEquiv.apply_symm_apply, mixedSpaceOfRealSpace_apply,
    Prod.fst_mul, Pi.mul_apply, normalized_real_coordinate]

private theorem sign_mul_abs (r a : ℝ) (hr : 0 < r) :
    Real.sign a * |r * a| = r * a := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · rw [Real.sign_of_neg hn, abs_of_neg (mul_neg_of_pos_of_neg hr hn)]
    ring
  · simp [hz]
  · rw [Real.sign_of_pos hp, abs_of_pos (mul_pos hr hp), one_mul]

private theorem gaussian_norm (x : euclidean.mixedSpace K) :
    (‖Theta.latticeGaussian Real.pi x‖ : ℂ) = Theta.latticeGaussian Real.pi x := by
  have he : -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 =
      ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [Theta.latticeGaussian, he, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_exp]

private theorem kernel_norm (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    (RayCoset.signδ D δ (RayCoset.orbitMk D α) : ℂ) *
      (‖gδ K δ (Q K q (RayCoset.normalizedEmbedding D α.val))‖ : ℂ) =
      gδ K δ (Q K q (RayCoset.normalizedEmbedding D α.val)) := by
  simp only [gδ, norm_mul, Complex.ofReal_mul, gaussian_norm]
  rw [← mul_assoc]
  congr 1
  simp only [RayCoset.signδ_orbitMk, RayCoset.representativeSign,
    Complex.ofReal_prod, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  rw [scaled_coordinate, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc]
  exact sign_mul_abs _ _ (mul_pos (hq v) (RayCoset.normalizationScale_pos D))

private theorem integrand_norm_ae (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D) (s : ℂ) :
    (fun q => (RayCoset.signδ D δ (RayCoset.orbitMk D α) : ℂ) *
      (‖integrand D δ α s q‖ : ℂ)) =ᵐ[μ K] integrand D δ α (s.re : ℂ) := by
  filter_upwards [ae_positiveShape K] with q hq
  have hj : 0 < J K q := Finset.prod_pos fun v hv => pow_pos (hq v) _
  simp only [integrand, if_pos hq, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hj, Complex.ofReal_mul,
    Complex.ofReal_cpow hj.le, ← mul_assoc]
  rw [kernel_norm D δ α q hq]

theorem integral_norm (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ q, ‖integrand D δ α s q‖ ∂(RayParity.μ K)) =
      ‖RayParity.κδ K δ (s.re : ℂ)‖ *
        RayCoset.normWeight D (RayCoset.orbitMk D α) ^ (-s.re) := by
  have he := integral_congr_ae (integrand_norm_ae D δ α s)
  rw [integral_const_mul,
    integral_complex_ofReal (μ := μ K) (f := fun q => ‖integrand D δ α s q‖),
    integral D δ α (s.re : ℂ) hs] at he
  have hn := congrArg norm he
  rw [norm_mul, sign_norm_one D δ α, one_mul,
    Complex.norm_of_nonneg (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)),
    norm_mul, norm_mul, sign_norm_one D δ α, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos (normWeight_pos D α)] at hn
  simpa only [Complex.neg_re, Complex.ofReal_re] using hn

end DedekindZetaZeroFree.AbelianQuotient.RayParity.ScaledMellin

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ParityOrbitSlabMellin
section







noncomputable section

open Classical NumberField MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.OrbitSlabMellin

variable {K : Type} [Field K] [NumberField K]

abbrev μrad : Measure ℝ := Theta.positiveRadialHaar

abbrev μB (D : RayCoset.Data K) : Measure (ℝ × RayCoset.logHyperplane K) :=
  μrad.prod ((Theta.normalizedLogHaar K).restrict
    (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot))

abbrev q (th : ℝ × RayCoset.logHyperplane K) : InfinitePlace K → ℝ :=
  fun v => th.1 ^ (1 / (Module.finrank ℚ K : ℝ)) * Real.exp (th.2.val v)

abbrev integrand (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (th : ℝ × RayCoset.logHyperplane K) : ℂ :=
  (th.1 : ℂ) ^ s *
    RayParity.gδ K δ
      (RayParity.Q K (q th) (RayCoset.normalizedEmbedding D α.val))

open scoped Pointwise

namespace RadialPullback

private theorem map_log_positiveHaar : Measure.map Real.log «μ₊» = volume := by
  have himage : Real.log '' Set.Ioi (0 : ℝ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    exact ⟨Real.exp s, Real.exp_pos s, Real.log_exp s⟩
  have hj := map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure ℝ) measurableSet_Ioi.nullMeasurableSet
    (f := Real.log) (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (t⁻¹))
    (fun t ht => (Real.hasDerivAt_log (ne_of_gt ht)).hasFDerivAt.hasFDerivWithinAt)
    (fun a ha b hb hab => Real.log_injOn_pos ha hb hab)
  rw [himage, Measure.restrict_univ] at hj
  convert hj using 1
  unfold «μ₊»
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  congr 1
  have hd : (ContinuousLinearMap.toSpanSingleton ℝ (t⁻¹)).det = t⁻¹ := by
    have he : (ContinuousLinearMap.toSpanSingleton ℝ (t⁻¹)).toLinearMap =
        t⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      ext
      simp [mul_comm]
    rw [ContinuousLinearMap.det, he, LinearMap.det_smul]
    simp
  rw [hd, abs_of_pos (inv_pos.mpr ht)]
theorem map_exp_volume_eq : Measure.map Real.exp volume = «μ₊» := by
  rw [← map_log_positiveHaar, Measure.map_map Real.continuous_exp.measurable Real.measurable_log]
  have he : Real.exp ∘ Real.log =ᵐ[«μ₊»] id := by
    filter_upwards [ae_positiveHaar_pos] with t ht
    exact Real.exp_log ht
  rw [Measure.map_congr he, Measure.map_id]
theorem map_exp_volume_pi_eq :
    Measure.map (fun x : InfinitePlace K → ℝ => fun v => Real.exp (x v)) volume = μ K := by
  letI : SigmaFinite (Measure.map Real.exp volume) := by
    rw [map_exp_volume_eq]
    infer_instance
  change Measure.map _ (Measure.pi (fun _ : InfinitePlace K => (volume : Measure ℝ))) = _
  rw [Measure.pi_map_pi (fun _ => Real.continuous_exp.measurable.aemeasurable)]
  simp only [map_exp_volume_eq, μ]
theorem q_eq_exp_positiveRadialAngularLogMap
    (th : ℝ × RayCoset.logHyperplane K) (ht : 0 < th.1) :
    q th = fun v => Real.exp (Theta.positiveRadialAngularLogMap K th v) := by
  funext v
  rw [q, Real.rpow_def_of_pos ht]
  change Real.exp (Real.log th.1 * (1 / (Module.finrank ℚ K : ℝ))) *
    Real.exp (th.2.val v) = Real.exp (Real.log th.1 / (Module.finrank ℚ K : ℝ) + th.2.val v)
  rw [mul_one_div, Real.exp_add]

theorem map_q_eq :
    Measure.map (q (K := K)) (Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar K)) = μ K := by
  have ht : ∀ᵐ th ∂(Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar K)), 0 < th.1 := by
    exact Measure.quasiMeasurePreserving_fst.ae ae_positiveHaar_pos
  have he : q (K := K) =ᵐ[Theta.positiveRadialHaar.prod (Theta.normalizedLogHaar K)]
      ((fun x : InfinitePlace K → ℝ => fun v => Real.exp (x v)) ∘
        Theta.positiveRadialAngularLogMap K) := by
    filter_upwards [ht] with th hth
    exact q_eq_exp_positiveRadialAngularLogMap th hth
  rw [Measure.map_congr he, ← Measure.map_map
    (by fun_prop : Measurable (fun x : InfinitePlace K → ℝ => fun v => Real.exp (x v)))
    (by
      unfold Theta.positiveRadialAngularLogMap Theta.radialAngularLogMap
      apply measurable_pi_lambda
      intro v
      exact (Real.measurable_log.comp measurable_fst).div_const _ |>.add
        ((measurable_pi_apply v).comp (measurable_subtype_coe.comp measurable_snd))),
    Theta.map_positiveRadialHaar_prod_normalizedLogHaar K,
    map_exp_volume_pi_eq]

end RadialPullback

namespace ProductUnfolding

 instance radSFinite : SFinite μrad := by
  change SFinite RayParity.«μ₊»
  infer_instance
 instance latticeVAddInvariant (m : Ideal (𝓞 K)) :
    VAddInvariantMeasure (RayCoset.rayUnitLogLattice K m)
      (RayCoset.logHyperplane K) (Theta.normalizedLogHaar K) :=
  ⟨fun γ s _ => measure_preimage_add _ (γ : RayCoset.logHyperplane K) s⟩
 instance latticeMeasurableVAdd (m : Ideal (𝓞 K)) :
    MeasurableConstVAdd (RayCoset.rayUnitLogLattice K m) (RayCoset.logHyperplane K) :=
  ⟨fun γ => by
    change Measurable (fun h : RayCoset.logHyperplane K => (γ : RayCoset.logHyperplane K) + h)
    exact (Homeomorph.addLeft (γ : RayCoset.logHyperplane K)).measurable⟩
private theorem slab_sum_measure (D : RayCoset.Data K) :
    Measure.sum (fun γ : RayCoset.rayUnitLogLattice K D.m =>
      μrad.prod ((Theta.normalizedLogHaar K).restrict
        (γ +ᵥ RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot))) =
      μrad.prod (Theta.normalizedLogHaar K) := by
  letI := RayCoset.countable_rayUnitLogLattice (K := K) D.m
  rw [← Measure.prod_sum_right,
    (RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot).sum_restrict]
theorem integrable_unit_slab {E : Type*} [NormedAddCommGroup E]
    (D : RayCoset.Data K) (f : ℝ × RayCoset.logHyperplane K → E)
    (hf : Integrable f (μrad.prod (Theta.normalizedLogHaar K))) (u : RayCoset.U K D.m) :
    Integrable (fun th => f (th.1, th.2 + RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ)))) (μB D) := by
  have hmp := (MeasurePreserving.id μrad).prod
    (measurePreserving_add_right (Theta.normalizedLogHaar K)
      (RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ))))
  have h := hmp.integrable_comp_of_integrable hf
  apply h.mono_measure
  exact Measure.prod_mono le_rfl Measure.restrict_le_self

private theorem slab_translate_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : RayCoset.Data K) (f : ℝ × RayCoset.logHyperplane K → E)
    (γ : RayCoset.rayUnitLogLattice K D.m) :
    (∫ th, f th ∂(μrad.prod ((Theta.normalizedLogHaar K).restrict
      (γ +ᵥ RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)))) =
    ∫ th, f (th.1, th.2 + (γ : RayCoset.logHyperplane K)) ∂μB D := by
  let S := RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot
  have hmp := (MeasurePreserving.id μrad).prod
    (measurePreserving_add_right (Theta.normalizedLogHaar K) (γ : RayCoset.logHyperplane K))
  have hemb : MeasurableEmbedding (Prod.map (id : ℝ → ℝ)
      (fun h : RayCoset.logHyperplane K => h + (γ : RayCoset.logHyperplane K))) :=
    MeasurableEmbedding.id.prodMap (Homeomorph.addRight (γ : RayCoset.logHyperplane K)).measurableEmbedding
  have himage : Prod.map (id : ℝ → ℝ) (fun h : RayCoset.logHyperplane K => h + (γ : RayCoset.logHyperplane K)) ''
      (Set.univ ×ˢ S) = Set.univ ×ˢ (γ +ᵥ S) := by
    rw [Set.prodMap_image_prod]
    simp only [Set.image_id]
    congr 1
    ext h
    simp only [Set.mem_image, Set.mem_vadd_set, Submodule.vadd_def, vadd_eq_add]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, add_comm _ _⟩
  have h := hmp.setIntegral_image_emb hemb f (Set.univ ×ˢ S)
  rw [himage, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_univ] at h
  exact h
private theorem hasSum_lattice_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : RayCoset.Data K) (f : ℝ × RayCoset.logHyperplane K → E)
    (hf : Integrable f (μrad.prod (Theta.normalizedLogHaar K))) :
    HasSum (fun γ : RayCoset.rayUnitLogLattice K D.m =>
      ∫ th, f (th.1, th.2 + (γ : RayCoset.logHyperplane K)) ∂μB D)
      (∫ th, f th ∂(μrad.prod (Theta.normalizedLogHaar K))) := by
  have h : Integrable f (Measure.sum (fun γ : RayCoset.rayUnitLogLattice K D.m =>
      μrad.prod ((Theta.normalizedLogHaar K).restrict
        (γ +ᵥ RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)))) := by
    rw [slab_sum_measure]; exact hf
  simpa only [slab_translate_integral, slab_sum_measure] using hasSum_integral_measure h

 theorem hasSum_unit_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (D : RayCoset.Data K) (f : ℝ × RayCoset.logHyperplane K → E)
    (hf : Integrable f (μrad.prod (Theta.normalizedLogHaar K))) :
    HasSum (fun u : RayCoset.U K D.m =>
      ∫ th, f (th.1, th.2 + RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ))) ∂μB D)
      (RayCoset.rayUnitTorsionCard K D.m •
        ∫ th, f th ∂(μrad.prod (Theta.normalizedLogHaar K))) := by
  letI := Fintype.ofFinite (RayCoset.rayUnitTorsion K D.m)
  let A := fun γ : RayCoset.rayUnitLogLattice K D.m =>
    ∫ th, f (th.1, th.2 + (γ : RayCoset.logHyperplane K)) ∂μB D
  have hnorm : Summable (fun γ : RayCoset.rayUnitLogLattice K D.m =>
      ∫ th, ‖f (th.1, th.2 + (γ : RayCoset.logHyperplane K))‖ ∂μB D) :=
    (hasSum_lattice_slab D (fun th => ‖f th‖) hf.norm).summable
  have ha : Summable (fun γ => ‖A γ‖) := by
    apply hnorm.of_nonneg_of_le (fun γ => norm_nonneg _)
    exact fun γ => norm_integral_le_integral_norm _
  have hp : Summable (fun p : RayCoset.rayUnitLogLattice K D.m × RayCoset.rayUnitTorsion K D.m => A p.1) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun p => norm_nonneg _)).mpr
    refine ⟨fun γ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_const, nsmul_eq_mul] using ha.mul_left (Nat.card (RayCoset.rayUnitTorsion K D.m) : ℝ)
  have heq (u : RayCoset.U K D.m) :
      A (RayCoset.rayUnitLogTorsionEquiv K D.m u).1 =
      ∫ th, f (th.1, th.2 + RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ))) ∂μB D := by
    simp only [A, RayCoset.rayUnitLogTorsionEquiv_fst, RayCoset.rayUnitLogMap_coe]
  have hpsum : HasSum (fun p : RayCoset.rayUnitLogLattice K D.m × RayCoset.rayUnitTorsion K D.m => A p.1)
      (RayCoset.rayUnitTorsionCard K D.m • ∫ th, f th ∂(μrad.prod (Theta.normalizedLogHaar K))) := by
    convert hp.hasSum using 1
    rw [hp.tsum_prod]
    simp only [tsum_const]
    have h := (hasSum_lattice_slab D f hf).nsmul (Nat.card (RayCoset.rayUnitTorsion K D.m))
    exact h.tsum_eq.symm
  have hu := (RayCoset.rayUnitLogTorsionEquiv K D.m).hasSum_iff.mpr hpsum
  simpa only [Function.comp_def, heq] using hu

end ProductUnfolding

 theorem integrand_unit_shift (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (u : RayCoset.U K D.m) (th : ℝ × RayCoset.logHyperplane K)
    (ht : 0 < th.1) :
    integrand D δ (u • α) s th =
      integrand D δ α s (th.1, th.2 + RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ))) := by
  have hq : ∀ v, 0 < q th v := fun v => mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)
  have hu (v : InfinitePlace K) : 0 < RayCoset.absEmbedding D.m u v := by
    unfold RayCoset.absEmbedding
    apply InfinitePlace.pos_iff.mpr
    exact Units.ne_zero (Units.map (algebraMap (𝓞 K) K).toMonoidHom (u : (𝓞 K)ˣ))
  have he : (fun v => q th v * RayCoset.absEmbedding D.m u v) =
      q (th.1, th.2 + RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ))) := by
    funext v
    simp only [q, Submodule.coe_add, Pi.add_apply, RayCoset.logAbs_apply]
    rw [Real.exp_add]
    change _ = th.1 ^ (1 / (Module.finrank ℚ K : ℝ)) *
      (Real.exp (th.2.val v) * Real.exp (Real.log (RayCoset.absEmbedding D.m u v)))
    rw [Real.exp_log (hu v), mul_assoc]
  change (th.1 : ℂ) ^ s * _ = (th.1 : ℂ) ^ s * _
  rw [RayCoset.gδ_normalizedEmbedding_smul D δ α u (q th) hq, he]

theorem integrand_unit_shift_ae (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (u : RayCoset.U K D.m) :
    integrand D δ (u • α) s =ᵐ[μB D]
      (fun th => integrand D δ α s
        (th.1, th.2 + RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ)))) := by
  have ht : ∀ᵐ th ∂μB D, 0 < th.1 := by
    exact Measure.quasiMeasurePreserving_fst.ae RayParity.ae_positiveHaar_pos
  filter_upwards [ht] with th hth
  exact integrand_unit_shift D δ α s u th hth

 theorem J_q (th : ℝ × RayCoset.logHyperplane K) (ht : 0 < th.1) :
    RayParity.J K (q th) = th.1 := by
  have hs : ∑ v : InfinitePlace K, (v.mult : ℝ) * th.2.val v = 0 := by
    have h : RayCoset.weightedLogSum K th.2.val = 0 := th.2.property
    simpa [RayCoset.weightedLogSum] using h
  have hdeg : (∑ v : InfinitePlace K, (v.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  unfold RayParity.J q
  simp_rw [mul_pow, ← Real.exp_nat_mul]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [hs, Real.exp_zero, mul_one]
  have hp : ∀ n : ℕ, (th.1 ^ (1 / (Module.finrank ℚ K : ℝ))) ^ n =
      th.1 ^ ((1 / (Module.finrank ℚ K : ℝ)) * n) := by
    intro n
    rw [Real.rpow_mul ht.le, Real.rpow_natCast]
  simp_rw [hp]
  rw [← Real.rpow_sum_of_nonneg ht.le]
  rw [← Finset.mul_sum, hdeg, div_mul_cancel₀ _ hn, Real.rpow_one]
  intro v hv
  positivity

theorem integrand_eq_scaledMellin_ae (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D) (s : ℂ) :
    integrand D δ α s =ᵐ[μrad.prod (Theta.normalizedLogHaar K)]
      (fun th => ScaledMellin.integrand D δ α s (q th)) := by
  have ht : ∀ᵐ th ∂μrad.prod (Theta.normalizedLogHaar K), 0 < th.1 :=
    Measure.quasiMeasurePreserving_fst.ae RayParity.ae_positiveHaar_pos
  filter_upwards [ht] with th hth
  have hq : ∀ v, 0 < q th v := fun v =>
    mul_pos (Real.rpow_pos_of_pos hth _) (Real.exp_pos _)
  simp only [ScaledMellin.integrand, if_pos hq, J_q th hth]
  exact mul_comm _ _

theorem hasSum_integral_of_integrable_full (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D) (s : ℂ)
    (hf : Integrable (integrand D δ α s) (μrad.prod (Theta.normalizedLogHaar K))) :
    HasSum (fun u : RayCoset.U K D.m => ∫ th, integrand D δ (u • α) s th ∂μB D)
      ((RayCoset.rayUnitTorsionCard K D.m : ℂ) *
        ∫ th, integrand D δ α s th ∂(μrad.prod (Theta.normalizedLogHaar K))) := by
  have h := ProductUnfolding.hasSum_unit_slab D (integrand D δ α s) hf
  simp only [nsmul_eq_mul] at h
  apply h.congr_fun
  intro u
  exact integral_congr_ae (integrand_unit_shift_ae D δ α s u)

theorem hasSum_integral_norm_of_integrable_full (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D) (s : ℂ)
    (hf : Integrable (integrand D δ α s) (μrad.prod (Theta.normalizedLogHaar K))) :
    HasSum (fun u : RayCoset.U K D.m => ∫ th, ‖integrand D δ (u • α) s th‖ ∂μB D)
      ((RayCoset.rayUnitTorsionCard K D.m : ℝ) *
        ∫ th, ‖integrand D δ α s th‖ ∂(μrad.prod (Theta.normalizedLogHaar K))) := by
  have h := ProductUnfolding.hasSum_unit_slab D (fun th => ‖integrand D δ α s th‖) hf.norm
  simp only [nsmul_eq_mul] at h
  apply h.congr_fun
  intro u
  apply integral_congr_ae
  exact (integrand_unit_shift_ae D δ α s u).fun_comp norm

theorem measurable_q : Measurable (q (K := K)) := by
  apply measurable_pi_lambda
  intro v
  exact (measurable_fst.pow_const _).mul
    (Real.measurable_exp.comp ((measurable_pi_apply v).comp
      (measurable_subtype_coe.comp measurable_snd)))

theorem measurePreserving_q : MeasurePreserving (q (K := K))
    (μrad.prod (Theta.normalizedLogHaar K)) (RayParity.μ K) :=
  ⟨measurable_q, RadialPullback.map_q_eq⟩

theorem integrable_full (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (integrand D δ α s) (μrad.prod (Theta.normalizedLogHaar K)) := by
  exact (measurePreserving_q.integrable_comp_of_integrable
    (ScaledMellin.integrable D δ α s hs)).congr
      (integrand_eq_scaledMellin_ae D δ α s).symm

theorem integral_full (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ th, integrand D δ α s th ∂(μrad.prod (Theta.normalizedLogHaar K))) =
      RayParity.κδ K δ s * (RayCoset.signδ D δ (RayCoset.orbitMk D α) : ℂ) *
        (RayCoset.normWeight D (RayCoset.orbitMk D α) : ℂ) ^ (-s) := by
  rw [integral_congr_ae (integrand_eq_scaledMellin_ae D δ α s)]
  have hm := (ScaledMellin.integrable D δ α s hs).aestronglyMeasurable
  rw [← RadialPullback.map_q_eq] at hm
  rw [← integral_map measurable_q.aemeasurable hm, RadialPullback.map_q_eq]
  exact ScaledMellin.integral D δ α s hs

theorem integral_norm_full (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ th, ‖integrand D δ α s th‖ ∂(μrad.prod (Theta.normalizedLogHaar K))) =
      ‖RayParity.κδ K δ (s.re : ℂ)‖ *
        RayCoset.normWeight D (RayCoset.orbitMk D α) ^ (-s.re) := by
  have he : (fun th => ‖integrand D δ α s th‖) =ᵐ[μrad.prod (Theta.normalizedLogHaar K)]
      (fun th => ‖ScaledMellin.integrand D δ α s (q th)‖) :=
    (integrand_eq_scaledMellin_ae D δ α s).fun_comp norm
  rw [integral_congr_ae he]
  have hm := (ScaledMellin.integrable_norm D δ α s hs).aestronglyMeasurable
  rw [← RadialPullback.map_q_eq] at hm
  rw [← integral_map measurable_q.aemeasurable hm, RadialPullback.map_q_eq]
  exact ScaledMellin.integral_norm D δ α s hs

theorem integrable (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) (u : RayCoset.U K D.m) :
    Integrable (integrand D δ (u • α) s) (μB D) := by
  exact (ProductUnfolding.integrable_unit_slab D (integrand D δ α s)
    (integrable_full D δ α s hs) u).congr (integrand_unit_shift_ae D δ α s u).symm

theorem hasSum_integral (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun u : RayCoset.U K D.m =>
      ∫ th, integrand D δ (u • α) s th ∂(μB D))
      ((RayCoset.rayUnitTorsionCard K D.m : ℂ) * RayParity.κδ K δ s *
        (RayCoset.signδ D δ (RayCoset.orbitMk D α) : ℂ) *
        (RayCoset.normWeight D (RayCoset.orbitMk D α) : ℂ) ^ (-s)) := by
  have h := hasSum_integral_of_integrable_full D δ α s (integrable_full D δ α s hs)
  rw [integral_full D δ α s hs] at h
  simpa only [mul_assoc] using h

theorem hasSum_integral_norm (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun u : RayCoset.U K D.m =>
      ∫ th, ‖integrand D δ (u • α) s th‖ ∂(μB D))
      ((RayCoset.rayUnitTorsionCard K D.m : ℝ) *
        ‖RayParity.κδ K δ (s.re : ℂ)‖ *
        RayCoset.normWeight D (RayCoset.orbitMk D α) ^ (-s.re)) := by
  have h := hasSum_integral_norm_of_integrable_full D δ α s (integrable_full D δ α s hs)
  rw [integral_norm_full D δ α s hs] at h
  simpa only [mul_assoc] using h

theorem summable_integral_norm (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : RayCoset.Cx D)
    (s : ℂ) (hs : 0 < s.re) :
    Summable (fun u : RayCoset.U K D.m =>
      ∫ th, ‖integrand D δ (u • α) s th‖ ∂(μB D)) := by
  exact (hasSum_integral_norm D δ α s hs).summable

end DedekindZetaZeroFree.AbelianQuotient.RayParity.OrbitSlabMellin

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RayUnits.LogHaarInvariance
section






/-
Adapted from
LeanPool/lean-pool, commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`,
`LeanPool/Odlyzko/CompletedZeta/UnitSlabTranslation.lean`.
Copyright (c) 2026 The FLT Project; released under the Apache 2.0 license.
-/

open NumberField MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke

theorem rayUnitPeriodicLogHaarIntegral_translation
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : RayCoset.logHyperplane F → ℂ) (hf : Continuous f)
    (hperiodic : ∀ (γ : RayCoset.rayUnitLogLattice F m)
      (h : RayCoset.logHyperplane F), f (h + (γ : RayCoset.logHyperplane F)) = f h)
    (v : RayCoset.logHyperplane F) :
    (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
      f (h + v) ∂Theta.normalizedLogHaar F) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        f h ∂Theta.normalizedLogHaar F := by
  classical
  letI := RayCoset.isZLattice_rayUnitLogLattice F m hm
  let L := RayCoset.rayUnitLogLattice F m
  let D := RayCoset.rayUnitHalfOpenDomain F m hm
  let μ := Theta.normalizedLogHaar F
  have hD : IsAddFundamentalDomain L D μ :=
    RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain F m hm
  letI : VAddInvariantMeasure L (RayCoset.logHyperplane F) μ := ⟨fun g s hs =>
    (measurePreserving_add_left μ (g : RayCoset.logHyperplane F)).measure_preimage
      hs.nullMeasurableSet⟩
  have hp : ∀ (g : L) h, f (g +ᵥ h) = f h := by
    intro g h
    change f ((g : RayCoset.logHyperplane F) + h) = f h
    rw [add_comm]
    exact hperiodic g h
  let e : RayCoset.logHyperplane F ≃ᵐ RayCoset.logHyperplane F :=
    MeasurableEquiv.addRight v
  have he : MeasurePreserving e μ μ :=
    ⟨e.measurable, by simpa [e] using map_add_right_eq_self μ v⟩
  have hT : IsAddFundamentalDomain L (e '' D) μ := by
    apply hD.image_of_equiv e.toEquiv ?_ (Equiv.refl L) ?_
    · exact (measurePreserving_add_right μ (-v)).quasiMeasurePreserving
    · intro g h
      change ((g : RayCoset.logHyperplane F) + h) + v =
        (g : RayCoset.logHyperplane F) + (h + v)
      exact add_assoc _ _ _
  calc
    _ = ∫ h in e '' D, f h ∂μ :=
      (he.setIntegral_image_emb e.measurableEmbedding f D).symm
    _ = ∫ h in D, f h ∂μ := hT.setIntegral_eq hD hp

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.CenteredLogarithmicIdealAverages
section









noncomputable section

open scoped NumberField nonZeroDivisors
open MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]

theorem mixedThetaCovolume_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    0 < DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaCovolume F I := by
  have hI : 0 < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hd : 0 < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  exact mul_pos (by exact_mod_cast hI) (Real.sqrt_pos.mpr hd)

def centeredLogShape (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : ℝ) (h : RayCoset.logHyperplane F) (v : NumberField.InfinitePlace F) : ℝ :=
  (t / DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaCovolume F I) ^
    ((Module.finrank ℚ F : ℝ)⁻¹) * Real.exp (h.val v)

theorem centeredLogShape_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {t : ℝ} (ht : 0 < t) (h : RayCoset.logHyperplane F)
    (v : NumberField.InfinitePlace F) : 0 < centeredLogShape F I t h v := by
  exact mul_pos (Real.rpow_pos_of_pos (div_pos ht (mixedThetaCovolume_pos F I)) _)
    (Real.exp_pos _)

def centeredLogIdealTheta (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : ℝ) (h : RayCoset.logHyperplane F) : ℂ :=
  if ht : 0 < t then
    DedekindZetaZeroFree.AbelianQuotient.Theta.fractionalShapeIdealTheta F I
      (centeredLogShape F I t h)
      (fun v => ne_of_gt (centeredLogShape_pos F I ht h v))
  else 0

def topLogIdealAverage (ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) : ℂ :=
  (RayCoset.rayUnitTorsionCard F ⊤ : ℂ)⁻¹ *
    ∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ ht,
      centeredLogIdealTheta F I t h
      ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.UnramifiedRayThetaLogarithmicAverage
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]

private theorem discrSqrt_pos : 0 < Real.sqrt |(NumberField.discr F : ℝ)| := by
  apply Real.sqrt_pos.mpr
  exact abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)

 def idealNormalizedEquiv (D : RayCoset.Data F) (hD : D.m = ⊤) :
    D.a ≃ RayCoset.normalizedLattice D :=
  Equiv.ofBijective
    (fun x => ⟨RayCoset.normalizedEmbedding D x,
      Submodule.mem_map.mpr ⟨x, by simpa [hD] using x.property, rfl⟩⟩)
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        have he : DedekindZetaZeroFree.AbelianQuotient.Theta.traceEmbedding F (x.val : F) =
            DedekindZetaZeroFree.AbelianQuotient.Theta.traceEmbedding F (y.val : F) :=
          (smul_right_injective _ (RayCoset.normalizationScale_pos D).ne').eq_iff.mp
            (congrArg Subtype.val h)
        apply NumberField.RingOfIntegers.coe_injective
        apply NumberField.mixedEmbedding_injective F
        simpa [DedekindZetaZeroFree.AbelianQuotient.Theta.traceEmbedding] using
          congrArg (DedekindZetaZeroFree.AbelianQuotient.Theta.traceToMixed F) he
      · intro x
        obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp x.property
        refine ⟨⟨y, by simpa [hD] using hy⟩, ?_⟩
        exact Subtype.ext he)

 def idealFractionalEquiv (D : RayCoset.Data F) :
    D.a ≃ ↥((rayIdealFractionalIdeal F D.a D.ideal_ne_bot :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
  Equiv.ofBijective
    (fun x => ⟨(x.val : F), by
      change (x.val : F) ∈ (rayIdealFractionalIdeal F D.a D.ideal_ne_bot : FractionalIdeal (𝓞 F)⁰ F)
      rw [rayIdealFractionalIdeal_coe]
      exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨x.val, x.property, rfl⟩⟩)
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        apply NumberField.RingOfIntegers.coe_injective
        exact congrArg (fun z : ↥((rayIdealFractionalIdeal F D.a D.ideal_ne_bot :
          FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) => z.val) h
      · intro x
        have hx : x.val ∈ (rayIdealFractionalIdeal F D.a D.ideal_ne_bot : FractionalIdeal (𝓞 F)⁰ F) := x.property
        simp only [rayIdealFractionalIdeal_coe] at hx
        obtain ⟨y, hy, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
        exact ⟨⟨y, hy⟩, Subtype.ext he⟩)

private theorem centeredLogShape_eq (D : RayCoset.Data F)
    (t : ℝ) (ht : 0 < t) (h : RayCoset.logHyperplane F) :
    centeredLogShape F (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) t h =
      RayCoset.normalizationScale D •
        RayTheta.q F (t / Real.sqrt |(NumberField.discr F : ℝ)|) h := by
  have ha : 0 < (Ideal.absNorm D.a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr D.ideal_ne_bot)
  have hd := discrSqrt_pos F
  funext v
  simp only [centeredLogShape, DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaCovolume,
    rayIdealFractionalIdeal_coe, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
    Pi.smul_apply, smul_eq_mul, RayTheta.q, RayCoset.normalizationScale]
  rw [Real.div_rpow ht.le (mul_pos ha hd).le, Real.mul_rpow ha.le hd.le,
    Real.rpow_neg ha.le, Real.div_rpow ht.le hd.le]
  ring

private theorem Q_smul_shape (q : NumberField.InfinitePlace F → ℝ) (r : ℝ)
    (x : euclidean.mixedSpace F) :
    RayParity.Q F q (r • x) = RayParity.Q F (r • q) x := by
  simp only [RayParity.Q, map_smul, smul_mul_assoc, mul_smul_comm]

private theorem topPrimal_integrand (D : RayCoset.Data F) (hD : D.m = ⊤)
    (t : ℝ) (ht : 0 < t) (h : RayCoset.logHyperplane F) :
    (∑' ℓ : RayCoset.normalizedLattice D,
      RayParity.gδ F ∅ (RayParity.Q F
        (RayTheta.q F (t / Real.sqrt |(NumberField.discr F : ℝ)|) h)
        (RayCoset.normalizedBasepoint D + (ℓ : euclidean.mixedSpace F)))) =
      centeredLogIdealTheta F (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) t h := by
  classical
  have hb : RayCoset.normalizedBasepoint D ∈ RayCoset.normalizedLattice D :=
    Submodule.mem_map.mpr ⟨D.b, by simpa [hD] using D.basepoint_mem, rfl⟩
  let b : RayCoset.normalizedLattice D := ⟨RayCoset.normalizedBasepoint D, hb⟩
  simp only [RayParity.gδ, Finset.prod_empty, one_mul, centeredLogIdealTheta, dif_pos ht]
  rw [show (∑' ℓ : RayCoset.normalizedLattice D,
      DedekindZetaZeroFree.AbelianQuotient.Theta.latticeGaussian Real.pi
        (RayParity.Q F (RayTheta.q F (t / Real.sqrt |(NumberField.discr F : ℝ)|) h)
          (RayCoset.normalizedBasepoint D + (ℓ : euclidean.mixedSpace F)))) =
      ∑' ℓ : RayCoset.normalizedLattice D,
        DedekindZetaZeroFree.AbelianQuotient.Theta.latticeGaussian Real.pi
          (RayParity.Q F (RayTheta.q F (t / Real.sqrt |(NumberField.discr F : ℝ)|) h) ℓ) from
    (Equiv.addLeft b).tsum_eq (fun ℓ =>
      DedekindZetaZeroFree.AbelianQuotient.Theta.latticeGaussian Real.pi
        (RayParity.Q F (RayTheta.q F (t / Real.sqrt |(NumberField.discr F : ℝ)|) h) ℓ))]
  rw [← (idealNormalizedEquiv F D hD).tsum_eq,
    DedekindZetaZeroFree.AbelianQuotient.Theta.fractionalShapeIdealTheta_eq_tsum_mixedGaussian,
    ← (idealFractionalEquiv F D).tsum_eq]
  apply tsum_congr
  intro x
  change DedekindZetaZeroFree.AbelianQuotient.Theta.latticeGaussian Real.pi
    (RayParity.Q F (RayTheta.q F (t / Real.sqrt |(NumberField.discr F : ℝ)|) h)
      (RayCoset.normalizedEmbedding D x.val)) =
    DedekindZetaZeroFree.AbelianQuotient.Theta.mixedGaussian F (x.val : F)
      (centeredLogShape F (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) t h)
  rw [RayCoset.normalizedEmbedding_apply, Q_smul_shape,
    ← centeredLogShape_eq F D t ht h,
    DedekindZetaZeroFree.AbelianQuotient.Theta.mixedGaussian_eq_latticeGaussian F _ _
      (fun v => ne_of_gt (centeredLogShape_pos F _ ht h v)),
    RayParity.Q_eq_traceRadialScale]

theorem topPrimal_eq_topLogIdealAverage
    (D : RayCoset.Data F) (hD : D.m = ⊤)
    (htop : (⊤ : Ideal (𝓞 F)) ≠ ⊥) (t : ℝ) (ht : 0 < t) :
    RayTheta.fδ D ∅ (t / Real.sqrt |(NumberField.discr F : ℝ)|) =
      topLogIdealAverage F htop
        (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) t := by
  rw [RayTheta.fδ, if_pos (div_pos ht (discrSqrt_pos F))]
  simp_rw [topPrimal_integrand F D hD t ht]
  unfold topLogIdealAverage
  cases D
  cases hD
  rfl

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.CompactSupport.IteratedDerivatives
section






open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem contDiff_iteratedDeriv (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n h) := by
  rw [iteratedDeriv_eq_iterate]
  exact hh.iterate_deriv n

theorem hasCompactSupport_iteratedDeriv (h : ℝ → ℂ) (hh : HasCompactSupport h)
    (n : ℕ) : HasCompactSupport (iteratedDeriv n h) := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.SourceDerivativePositiveStripBounds
section






noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped NumberField Classical ContDiff Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma contDiff_iteratedDeriv_of_smooth {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n h) := by
  rw [iteratedDeriv_eq_iterate]
  exact hh.iterate_deriv n

private lemma hasCompactSupport_iteratedDeriv_of_compact {h : ℝ → ℂ} (hh : HasCompactSupport h)
    (n : ℕ) : HasCompactSupport (iteratedDeriv n h) := by
  rw [iteratedDeriv_eq_iterate]
  induction n with
  | zero => simpa using hh
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.deriv

private lemma eventually_eq_zero_atTop_of_hasCompactSupport {f : ℝ → ℂ}
    (hf : HasCompactSupport f) : ∀ᶠ t : ℝ in atTop, f t = 0 := by
  obtain ⟨K, hKc, hK0⟩ := exists_compact_iff_hasCompactSupport.mpr hf
  obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn continuousOn_id
  refine eventually_atTop.2 ⟨R + 1, fun t ht => hK0 t fun htK => ?_⟩
  have h1 : ‖t‖ ≤ R := by simpa using hR t htK
  rw [Real.norm_eq_abs, abs_le] at h1
  linarith [h1.2]

private lemma isBigO_exp_atTop_of_hasCompactSupport {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    f =O[atTop] (fun t : ℝ => Real.exp (-1 * t)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [eventually_eq_zero_atTop_of_hasCompactSupport hf] with t ht
  simp [ht]

private lemma isBigO_rpow_zero_atZero {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  refine IsBigO.of_bound (max C 1) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_zero, norm_one, mul_one]
  exact (hC t).trans (le_max_left _ _)

private lemma isBigO_rpow_zero_atZero' {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  simpa only [neg_zero] using isBigO_rpow_zero_atZero hf hc

private lemma integral_Ioc_rpow' (R : ℝ) (hR : 0 < R) (r : ℝ) (hr : 0 < r) :
    ∫ t in Ioc (0 : ℝ) R, t ^ (r - 1) = R ^ r / r := by
  rw [← intervalIntegral.integral_of_le hR.le]
  rw [integral_rpow (Or.inl (by linarith : -1 < r - 1))]
  rw [Real.zero_rpow (by linarith : r - 1 + 1 ≠ 0), sub_zero, sub_add_cancel]

private lemma integral_indicator_rpow_bound (M R a b : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (ha : 0 < a) (hb : 0 < b) :
    ∫ t, (Ioc (0 : ℝ) R).indicator (fun t : ℝ => M * (t ^ (a - 1) + t ^ (b - 1))) t
        ∂(volume.restrict (Ioi 0)) = M * (R ^ a / a + R ^ b / b) := by
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  rw [integral_const_mul]
  congr 1
  rw [integral_add]
  · rw [integral_Ioc_rpow' R hR a ha, integral_Ioc_rpow' R hR b hb]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1))
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b - 1))

theorem mellinConvergent_iteratedDeriv_of_pos {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (iteratedDeriv n h) s := by
  have hfcont : Continuous (iteratedDeriv n h) := (contDiff_iteratedDeriv_of_smooth hh n).continuous
  have hfcomp : HasCompactSupport (iteratedDeriv n h) := hasCompactSupport_iteratedDeriv_of_compact hcompact n
  exact mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos
    (hfcont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (isBigO_exp_atTop_of_hasCompactSupport hfcomp)
    (isBigO_rpow_zero_atZero' hfcont hfcomp) hs

theorem differentiableAt_mellin_iteratedDeriv_of_pos {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (iteratedDeriv n h)) s := by
  have hfcont : Continuous (iteratedDeriv n h) := (contDiff_iteratedDeriv_of_smooth hh n).continuous
  have hfcomp : HasCompactSupport (iteratedDeriv n h) := hasCompactSupport_iteratedDeriv_of_compact hcompact n
  exact mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos
    (hfcont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (isBigO_exp_atTop_of_hasCompactSupport hfcomp)
    (isBigO_rpow_zero_atZero' hfcont hfcomp) hs

theorem mellin_iteratedDeriv_positive_strip_bound {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin (iteratedDeriv n h) s‖ ≤ C := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hfcont : Continuous (iteratedDeriv n h) := (contDiff_iteratedDeriv_of_smooth hh n).continuous
  have hfcomp : HasCompactSupport (iteratedDeriv n h) := hasCompactSupport_iteratedDeriv_of_compact hcompact n
  obtain ⟨C₀, hC₀⟩ := hfcomp.exists_bound_of_continuous hfcont
  set M : ℝ := max C₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ t : ℝ, ‖iteratedDeriv n h t‖ ≤ M := fun t => (hC₀ t).trans (le_max_left _ _)
  obtain ⟨K, hKc, hK0⟩ := exists_compact_iff_hasCompactSupport.mpr hfcomp
  obtain ⟨R₀, hR₀⟩ := hKc.exists_bound_of_continuousOn continuousOn_id
  set R : ℝ := max R₀ 1 with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : ∀ t : ℝ, iteratedDeriv n h t ≠ 0 → t ≤ R := by
    intro t ht
    have htK : t ∈ K := by
      by_contra hcon
      exact ht (hK0 t hcon)
    have h1 : ‖t‖ ≤ R₀ := by simpa using hR₀ t htK
    rw [Real.norm_eq_abs, abs_le] at h1
    linarith [h1.2, le_max_left R₀ 1]
  refine ⟨M * (R ^ a / a + R ^ b / b) + 1, ?_, ?_⟩
  · have h1 : 0 ≤ M * (R ^ a / a + R ^ b / b) :=
      mul_nonneg hM0 (add_nonneg (div_nonneg (Real.rpow_nonneg hRpos.le a) ha.le)
        (div_nonneg (Real.rpow_nonneg hRpos.le b) hb.le))
    linarith
  · intro s hs1 hs2
    have hpt : ∀ t : ℝ, 0 < t →
        ‖(t : ℂ) ^ (s - 1) • iteratedDeriv n h t‖ ≤
          (Ioc (0 : ℝ) R).indicator (fun t : ℝ => M * (t ^ (a - 1) + t ^ (b - 1))) t := by
      intro t ht0
      by_cases hft : iteratedDeriv n h t = 0
      · rw [hft, smul_zero, norm_zero]
        by_cases hmem : t ∈ Ioc (0 : ℝ) R
        · rw [Set.indicator_of_mem hmem]
          exact mul_nonneg hM0
            (add_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg ht0.le _))
        · rw [Set.indicator_of_notMem hmem]
      · have htR : t ≤ R := hsupp t hft
        rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) R from ⟨ht0, htR⟩), norm_smul,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
        have hcmp : t ^ (s.re - 1) ≤ t ^ (a - 1) + t ^ (b - 1) := by
          rcases le_or_gt t 1 with hle | hlt
          · have h := Real.rpow_le_rpow_of_exponent_ge ht0 hle (by linarith : a - 1 ≤ s.re - 1)
            linarith [Real.rpow_nonneg ht0.le (b - 1)]
          · have h := Real.rpow_le_rpow_of_exponent_le hlt.le (by linarith : s.re - 1 ≤ b - 1)
            linarith [Real.rpow_nonneg ht0.le (a - 1)]
        calc t ^ (s.re - 1) * ‖iteratedDeriv n h t‖
            ≤ t ^ (s.re - 1) * M :=
              mul_le_mul_of_nonneg_left (hM t) (Real.rpow_nonneg ht0.le _)
          _ ≤ (t ^ (a - 1) + t ^ (b - 1)) * M := mul_le_mul_of_nonneg_right hcmp hM0
          _ = M * (t ^ (a - 1) + t ^ (b - 1)) := by ring
    have hgint : IntegrableOn (fun t : ℝ => M * (t ^ (a - 1) + t ^ (b - 1)))
        (Ioc (0 : ℝ) R) volume := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Ioc (0 : ℝ) R) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hRpos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1))
      have h2 : IntegrableOn (fun t : ℝ => t ^ (b - 1)) (Ioc (0 : ℝ) R) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hRpos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < b - 1))
      exact (h1.add h2).const_mul M
    have hg : Integrable ((Ioc (0 : ℝ) R).indicator
        (fun t : ℝ => M * (t ^ (a - 1) + t ^ (b - 1)))) (volume.restrict (Ioi 0)) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (by simpa only [IntegrableOn, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
              using hgint)
    have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
        ‖(t : ℂ) ^ (s - 1) • iteratedDeriv n h t‖ ≤
          (Ioc (0 : ℝ) R).indicator (fun t : ℝ => M * (t ^ (a - 1) + t ^ (b - 1))) t :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hpt t ht)
    have hmain : ‖mellin (iteratedDeriv n h) s‖ ≤ M * (R ^ a / a + R ^ b / b) := by
      have h1 : ‖mellin (iteratedDeriv n h) s‖
          = ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • iteratedDeriv n h t‖ := by
        rw [mellin]
      rw [h1]
      calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • iteratedDeriv n h t‖
          ≤ ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) R).indicator
              (fun t : ℝ => M * (t ^ (a - 1) + t ^ (b - 1))) t :=
            MeasureTheory.norm_integral_le_of_norm_le hg hae
        _ = M * (R ^ a / a + R ^ b / b) :=
            integral_indicator_rpow_bound M R a b hM0 hRpos ha hb
    linarith

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.DerivativeIntegrationByParts
section






noncomputable section
open MeasureTheory Filter Set
open scoped NumberField Classical ContDiff Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem mellin_deriv_eq_neg_mul (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (s : ℂ) (hs : 0 < s.re) :
    mellin (deriv h) (s + 1) = -s * mellin h s := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hsne : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]; linarith
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x :=
    fun x hx => hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hsne
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt h (deriv h x) x :=
    fun x _ => (hh1.differentiable_one x).hasDerivAt
  have huv' : IntegrableOn (fun x : ℝ => (x : ℂ) ^ s * deriv h x) (Ioi 0) := by
    have h := mellinConvergent_iteratedDeriv_of_pos hh hc 1 hs1
    simpa [MellinConvergent, iteratedDeriv_one, smul_eq_mul, add_sub_cancel_right] using h
  have hu'v : IntegrableOn (fun x : ℝ => (s * (x : ℂ) ^ (s - 1)) * h x) (Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * h x) (Ioi 0) := by
      have h := mellinConvergent_iteratedDeriv_of_pos hh hc 0 hs
      simpa [MellinConvergent, iteratedDeriv_zero, smul_eq_mul] using h
    have h1 : Integrable (fun x : ℝ => s * ((x : ℂ) ^ (s - 1) * h x))
        (volume.restrict (Ioi 0)) := h0.const_mul s
    simpa only [mul_assoc, IntegrableOn] using h1
  have hzero : Tendsto (fun x : ℝ => (x : ℂ) ^ s * h x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) ^ s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have h := (Complex.continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).tendsto
      simp only [Complex.ofReal_zero] at h
      rw [Complex.zero_cpow hsne] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
      hh1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1.mul h2
  have hinfty : Tendsto (fun x : ℝ => (x : ℂ) ^ s * h x) atTop (𝓝 0) := by
    have hev : h =ᶠ[atTop] (0 : ℝ → ℂ) := by
      rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hc
      exact hc.filter_mono atTop_le_cocompact
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with x hx
    simp [hx]
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := fun x : ℝ => (x : ℂ) ^ s) (u' := fun x : ℝ => s * (x : ℂ) ^ (s - 1))
    (v := h) (v' := deriv h) (a' := 0) (b' := 0)
    hu hv huv' hu'v hzero hinfty
  simp only [mellin]
  rw [show ((s + 1) - 1) = s by ring]
  simp only [smul_eq_mul]
  rw [key]
  have key2 : (∫ x : ℝ in Ioi (0 : ℝ), (s * (x : ℂ) ^ (s - 1)) * h x)
      = s * ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * h x := by
    simp only [mul_assoc]
    rw [integral_const_mul]
  rw [key2]
  ring

theorem integral_Ioi_deriv_eq_neg_at_zero (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (∫ x : ℝ in Set.Ioi 0, deriv h x) = -h 0 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  exact hc.integral_Ioi_deriv_eq hh1 0

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Gamma.ReciprocalRecurrenceAndRisingProducts
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem inverse_Gammaℂ_recurrence (s : ℂ) :
    (Complex.Gammaℂ s)⁻¹ =
      (s / (2 * (Real.pi : ℂ))) * (Complex.Gammaℂ (s + 1))⁻¹ := by
  have hA : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def]
  simp only [mul_inv]
  rw [Complex.cpow_neg, inv_inv, Complex.cpow_neg, inv_inv,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s,
    Complex.cpow_add s 1 hA, Complex.cpow_one]
  set G : ℂ := (Complex.Gamma (s + 1))⁻¹
  rw [div_eq_mul_inv]
  field_simp

theorem Gammaℂ_add_nat_rising_product (s : ℂ) (n : ℕ) (hs : s.im ≠ 0) :
    Complex.Gammaℂ (s + (n : ℂ)) =
      Complex.Gammaℂ s * (∏ j ∈ Finset.range n, (s + (j : ℂ))) /
        (2 * (Real.pi : ℂ)) ^ n := by
  have hA : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : s + (n : ℂ) ≠ 0 := by
      intro h
      apply hs
      have := congrArg Complex.im h
      simpa using this
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
      Complex.Gammaℂ_add_one hne, ih, Finset.prod_range_succ, pow_succ]
    field_simp

theorem rising_product_norm_lower_bound (σ t : ℝ) (n : ℕ) (ht : 1 ≤ |t|) :
    |t| ^ n ≤
      ‖∏ j ∈ Finset.range n, ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))‖ := by
  have hnorm : ∀ j ∈ Finset.range n,
      |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)‖ := by
    intro j _
    have h := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))
    rwa [show ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)).im = t by
      simp [Complex.add_im, Complex.mul_I_im]] at h
  rw [Complex.norm_prod]
  calc |t| ^ n = ∏ _j ∈ Finset.range n, |t| := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range n, ‖(σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)‖ :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg t) hnorm

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.OriginContinuationCharts
section







noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def originMellinChart (h : ℝ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) *
    mellin (iteratedDeriv n h) (s + (n : ℂ)) *
    (Complex.Gammaℂ (s + (n : ℂ)))⁻¹

theorem originMellinChart_differentiableAt (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (n : ℕ) (s : ℂ)
    (hs : -(n : ℝ) < s.re) :
    DifferentiableAt ℂ (originMellinChart h n) s := by
  have ht : 0 < (s + (n : ℂ)).re := by
    rw [show (s + (n : ℂ)).re = s.re + (n : ℝ) by simp [Complex.add_re]]
    linarith
  have hm : DifferentiableAt ℂ
      (fun z : ℂ => mellin (iteratedDeriv n h) (z + (n : ℂ))) s :=
    (differentiableAt_comp_add_const (f := mellin (iteratedDeriv n h))
      (a := s) (b := (n : ℂ))).2
      (differentiableAt_mellin_iteratedDeriv_of_pos hh hc n ht)
  have hg : DifferentiableAt ℂ
      (fun z : ℂ => (Complex.Gammaℂ (z + (n : ℂ)))⁻¹) s :=
    (differentiableAt_comp_add_const (f := fun w : ℂ => (Complex.Gammaℂ w)⁻¹)
      (a := s) (b := (n : ℂ))).2
      (Complex.differentiable_Gammaℂ_inv.differentiableAt)
  have hmain : DifferentiableAt ℂ
      (fun z : ℂ => ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) *
        mellin (iteratedDeriv n h) (z + (n : ℂ)) *
        (Complex.Gammaℂ (z + (n : ℂ)))⁻¹) s :=
    ((differentiableAt_const ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n)).mul hm).mul hg
  rw [show originMellinChart h n = (fun z : ℂ =>
      ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) *
        mellin (iteratedDeriv n h) (z + (n : ℂ)) *
        (Complex.Gammaℂ (z + (n : ℂ)))⁻¹) from rfl]
  exact hmain

theorem originMellinChart_succ (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (n : ℕ) (s : ℂ)
    (hs : -(n : ℝ) < s.re) :
    originMellinChart h (n + 1) s = originMellinChart h n s := by
  have ht : 0 < (s + (n : ℂ)).re := by
    rw [show (s + (n : ℂ)).re = s.re + (n : ℝ) by simp [Complex.add_re]]
    linarith
  have hg : ContDiff ℝ ∞ (iteratedDeriv n h) := contDiff_iteratedDeriv h hh n
  have hgc : HasCompactSupport (iteratedDeriv n h) := hasCompactSupport_iteratedDeriv h hc n
  have hcast : s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 := by push_cast; ring
  have hA : originMellinChart h (n + 1) s =
      ((-1 : ℂ) ^ (n + 1) / (2 * (Real.pi : ℂ)) ^ (n + 1)) *
        (-(s + (n : ℂ)) * mellin (iteratedDeriv n h) (s + (n : ℂ))) *
        (Complex.Gammaℂ ((s + (n : ℂ)) + 1))⁻¹ := by
    simp only [originMellinChart, hcast, iteratedDeriv_succ]
    rw [mellin_deriv_eq_neg_mul (iteratedDeriv n h) hg hgc (s + (n : ℂ)) ht]
  have hCn : ((-1 : ℂ) ^ (n + 1) / (2 * (Real.pi : ℂ)) ^ (n + 1)) * (-(s + (n : ℂ)))
      = ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) *
          ((s + (n : ℂ)) / (2 * (Real.pi : ℂ))) := by
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this
    rw [pow_succ, pow_succ]
    field_simp
  rw [hA, show originMellinChart h n s =
      ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) *
        mellin (iteratedDeriv n h) (s + (n : ℂ)) *
        (Complex.Gammaℂ (s + (n : ℂ)))⁻¹ from rfl,
    inverse_Gammaℂ_recurrence (s + (n : ℂ))]
  exact calc
    ((-1 : ℂ) ^ (n + 1) / (2 * (Real.pi : ℂ)) ^ (n + 1)) *
        (-(s + (n : ℂ)) * mellin (iteratedDeriv n h) (s + (n : ℂ))) *
        (Complex.Gammaℂ ((s + (n : ℂ)) + 1))⁻¹
      = (((-1 : ℂ) ^ (n + 1) / (2 * (Real.pi : ℂ)) ^ (n + 1)) * (-(s + (n : ℂ)))) *
          (mellin (iteratedDeriv n h) (s + (n : ℂ)) *
            (Complex.Gammaℂ ((s + (n : ℂ)) + 1))⁻¹) := by ring
    _ = (((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) *
            ((s + (n : ℂ)) / (2 * (Real.pi : ℂ)))) *
          (mellin (iteratedDeriv n h) (s + (n : ℂ)) *
            (Complex.Gammaℂ ((s + (n : ℂ)) + 1))⁻¹) := by rw [hCn]
    _ = ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) *
          mellin (iteratedDeriv n h) (s + (n : ℂ)) *
          (((s + (n : ℂ)) / (2 * (Real.pi : ℂ))) *
            (Complex.Gammaℂ ((s + (n : ℂ)) + 1))⁻¹) := by ring

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.EntireRegularizedQuotient
section






noncomputable section
open Filter
open scoped NumberField Classical ContDiff Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def originMellinShift (s : ℂ) : ℕ :=
  Nat.ceil (max 0 (-s.re)) + 1

theorem originMellinShift_spec (s : ℂ) :
    -(originMellinShift s : ℝ) < s.re := by
  have hceil : max 0 (-s.re) ≤ ((Nat.ceil (max 0 (-s.re)) : ℕ) : ℝ) := Nat.le_ceil _
  have hcast : ((originMellinShift s : ℕ) : ℝ) =
      ((Nat.ceil (max 0 (-s.re)) : ℕ) : ℝ) + 1 := by
    rw [originMellinShift, Nat.cast_add, Nat.cast_one]
  have hmax : -s.re ≤ max 0 (-s.re) := le_max_right _ _
  linarith

def originMellinQ (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  originMellinChart h (originMellinShift s) s

private theorem originMellinChart_eq_of_lt (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) {m n : ℕ} {s : ℂ}
    (hm : -(m : ℝ) < s.re) (hn : -(n : ℝ) < s.re) :
    originMellinChart h m s = originMellinChart h n s := by
  suffices key : ∀ n m : ℕ, m ≤ n → -(m : ℝ) < s.re → -(n : ℝ) < s.re →
      originMellinChart h n s = originMellinChart h m s by
    have hk1 : m ≤ max m n := le_max_left _ _
    have hk2 : n ≤ max m n := le_max_right _ _
    have hmk : -((max m n : ℕ) : ℝ) < s.re := by
      have : ((m : ℕ) : ℝ) ≤ ((max m n : ℕ) : ℝ) := by exact_mod_cast hk1
      linarith
    exact (key (max m n) m hk1 hm hmk).symm.trans (key (max m n) n hk2 hn hmk)
  intro n
  induction n with
  | zero =>
      intro m hm _ _
      rw [Nat.le_zero.mp hm]
  | succ n ih =>
      intro m hm hms hns
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hn' : -(n : ℝ) < s.re := by
          have : ((m : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hmn
          linarith
        rw [originMellinChart_succ h hh hc n s hn']
        exact ih m hmn hms hn'

theorem originMellinQ_differentiable (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Differentiable ℂ (originMellinQ h) := by
  intro s
  have hn : -((originMellinShift s : ℕ) : ℝ) < s.re := originMellinShift_spec s
  have hchart : DifferentiableAt ℂ
      (originMellinChart h (originMellinShift s)) s :=
    originMellinChart_differentiableAt h hh hc (originMellinShift s) s hn
  refine hchart.congr_of_eventuallyEq ?_
  have hmem : {z : ℂ | -((originMellinShift s : ℕ) : ℝ) < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hn
  filter_upwards [hmem] with z hz
  exact originMellinChart_eq_of_lt h hh hc (originMellinShift_spec z) hz

theorem originMellinQ_eq_chart (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (n : ℕ) (s : ℂ)
    (hs : -(n : ℝ) < s.re) :
    originMellinQ h s = originMellinChart h n s := by
  exact originMellinChart_eq_of_lt h hh hc (originMellinShift_spec s) hs

theorem originMellinQ_eq_mellin_div_Gammaℂ (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (s : ℂ) (hs : 0 < s.re) :
    originMellinQ h s = mellin h s / Complex.Gammaℂ s := by
  rw [originMellinQ_eq_chart h hh hc 0 s (by simpa using hs)]
  simp [originMellinChart, div_eq_mul_inv]

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.RegularizedGammaProduct
section






noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma Gammaℂ_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  · intro h0
    rw [Complex.Gamma_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    exact hs (by rw [hm]; simp)

private lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
    (Complex.Gamma_ne_zero_of_re_pos hs)

theorem originMellinQ_zero (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    originMellinQ h 0 = h 0 / (2 : ℂ) := by
  rw [originMellinQ_eq_chart h hh hc 1 0 (by norm_num)]
  rw [originMellinChart]
  have hm : mellin (deriv h) (1 : ℂ) = -h 0 := by
    rw [mellin]
    simp only [sub_self, Complex.cpow_zero, one_smul]
    exact integral_Ioi_deriv_eq_neg_at_zero h hh hc
  simp only [iteratedDeriv_one, pow_one, zero_add, Nat.cast_one]
  rw [hm, Complex.Gammaℂ_one]
  field_simp

theorem Gammaℂ_mul_originMellinQ_eq_mellin (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (s : ℂ) (hs : 0 < s.re) :
    Complex.Gammaℂ s * originMellinQ h s = mellin h s := by
  rw [originMellinQ_eq_mellin_div_Gammaℂ h hh hc s hs]
  field_simp [Gammaℂ_ne_zero_of_re_pos hs]

theorem Gammaℂ_mul_originMellinQ_eq_shift (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (n : ℕ) (s : ℂ) (hs : -(n : ℝ) < s.re) (hsi : s.im ≠ 0) :
    Complex.Gammaℂ s * originMellinQ h s =
      ((-1 : ℂ) ^ n * mellin (iteratedDeriv n h) (s + (n : ℂ))) /
        (∏ j ∈ Finset.range n, (s + (j : ℂ))) := by
  rw [originMellinQ_eq_chart h hh hc n s hs, originMellinChart]
  have hGamS : Complex.Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_im_ne_zero hsi
  have hkey : Complex.Gammaℂ s * (Complex.Gammaℂ (s + (n : ℂ)))⁻¹ =
      (2 * (Real.pi : ℂ)) ^ n / (∏ j ∈ Finset.range n, (s + (j : ℂ))) := by
    rw [Gammaℂ_add_nat_rising_product s n hsi]
    field_simp
  calc Complex.Gammaℂ s *
        (((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) * mellin (iteratedDeriv n h) (s + (n : ℂ)) *
          (Complex.Gammaℂ (s + (n : ℂ)))⁻¹)
      = ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) * mellin (iteratedDeriv n h) (s + (n : ℂ)) *
          (Complex.Gammaℂ s * (Complex.Gammaℂ (s + (n : ℂ)))⁻¹) := by ring
    _ = ((-1 : ℂ) ^ n / (2 * (Real.pi : ℂ)) ^ n) * mellin (iteratedDeriv n h) (s + (n : ℂ)) *
          ((2 * (Real.pi : ℂ)) ^ n / (∏ j ∈ Finset.range n, (s + (j : ℂ)))) := by rw [hkey]
    _ = ((-1 : ℂ) ^ n * mellin (iteratedDeriv n h) (s + (n : ℂ))) /
          (∏ j ∈ Finset.range n, (s + (j : ℂ))) := by
        field_simp

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.RegularizedVerticalDecay
section






noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem Gammaℂ_mul_originMellinQ_rapid_decay (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (u v : ℝ) (huv : u ≤ v) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ,
      u ≤ σ → σ ≤ v → 1 ≤ |t| →
        (1 + |t|) ^ k *
            ‖Complex.Gammaℂ ((σ : ℂ) + t * Complex.I) *
              originMellinQ h ((σ : ℂ) + t * Complex.I)‖ ≤ C := by

  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (-u)
  set n : ℕ := max k n₀ with hn
  have hkn : k ≤ n := le_max_left k n₀
  have hn₀n : (n₀ : ℝ) ≤ (n : ℝ) := by
    rw [hn]; exact_mod_cast le_max_right k n₀
  have hnu : -((n : ℝ)) < u := by
    have : -u < (n : ℝ) := lt_of_lt_of_le hn₀ hn₀n
    linarith

  obtain ⟨C₀, hC₀pos, hC₀⟩ :=
    mellin_iteratedDeriv_positive_strip_bound hh hc n (u + (n : ℝ)) (v + (n : ℝ))
      (by linarith) (by linarith)
  refine ⟨2 ^ k * C₀ + 1, by positivity, ?_⟩
  intro σ t huσ hσv ht
  have ht1 : (1 : ℝ) ≤ |t| := ht
  have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  have htne : t ≠ 0 := by
    intro h0; rw [h0, abs_zero] at ht1; linarith
  have hre : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
  have him : (((σ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
  have hsre : -((n : ℝ)) < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
    rw [hre]; linarith
  have hsim : (((σ : ℂ) + (t : ℂ) * Complex.I)).im ≠ 0 := by
    rw [him]; exact htne

  have hnum :
      ‖mellin (iteratedDeriv n h) (((σ : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))‖ ≤ C₀ := by
    have hre2 : (((σ : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ)).re = σ + n := by
      rw [Complex.add_re, hre, Complex.natCast_re]
    exact hC₀ _ (by rw [hre2]; linarith) (by rw [hre2]; linarith)

  have hden :
      |t| ^ n ≤ ‖∏ j ∈ Finset.range n,
        (((σ : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))‖ := by
    simpa only [Complex.ofReal_re, Complex.ofReal_im] using
      (rising_product_norm_lower_bound σ t n ht)

  have hnorm :
      ‖Complex.Gammaℂ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          originMellinQ h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₀ / |t| ^ n := by
    rw [Gammaℂ_mul_originMellinQ_eq_shift h hh hc n _ hsre hsim]
    rw [norm_div]
    have hone : ‖(-1 : ℂ) ^ n *
        mellin (iteratedDeriv n h) (((σ : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))‖ =
        ‖mellin (iteratedDeriv n h) (((σ : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))‖ := by
      simp
    rw [hone]
    have hPpos : 0 < ‖∏ j ∈ Finset.range n,
        (((σ : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))‖ :=
      lt_of_lt_of_le (pow_pos htpos n) hden
    calc ‖mellin (iteratedDeriv n h) (((σ : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))‖ /
          ‖∏ j ∈ Finset.range n, (((σ : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))‖
        ≤ C₀ / ‖∏ j ∈ Finset.range n, (((σ : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))‖ :=
          div_le_div_of_nonneg_right hnum (le_of_lt hPpos)
      _ ≤ C₀ / |t| ^ n :=
          div_le_div_of_nonneg_left (le_of_lt hC₀pos) (pow_pos htpos n) hden

  have hpow : (1 + |t|) ^ k ≤ 2 ^ k * |t| ^ k := by
    calc (1 + |t|) ^ k ≤ (2 * |t|) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * |t| ^ k := by rw [mul_pow]
  have hmono : |t| ^ k ≤ |t| ^ n := pow_le_pow_right₀ ht1 hkn
  calc (1 + |t|) ^ k *
        ‖Complex.Gammaℂ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          originMellinQ h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (1 + |t|) ^ k * (C₀ / |t| ^ n) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 2 ^ k * C₀ := by
        rw [mul_div_assoc', div_le_iff₀ (pow_pos htpos n)]
        calc (1 + |t|) ^ k * C₀ ≤ (2 ^ k * |t| ^ k) * C₀ :=
              mul_le_mul_of_nonneg_right hpow (le_of_lt hC₀pos)
          _ = 2 ^ k * C₀ * |t| ^ k := by ring
          _ ≤ 2 ^ k * C₀ * |t| ^ n :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ 2 ^ k * C₀ + 1 := by linarith

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.SourceJetVerticalBounds
section







noncomputable section

open scoped NumberField Classical ContDiff
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma iteratedDeriv_eq_zero_of_gt (b : ℝ) (h : ℝ → ℂ)
    (hpos : PositiveSideSupport b h) :
    ∀ (n : ℕ) (x : ℝ), b < x → iteratedDeriv n h x = 0 := by
  intro n
  induction n with
  | zero => intro x hx; exact hpos x hx
  | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n h =ᶠ[nhds x] (fun _ : ℝ => (0 : ℂ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact ih y hy
      rw [hev.deriv_eq]
      simp

private lemma S_nonneg_aux (b : ℝ) (hb : 0 < b) (N : ℕ) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) : 0 ≤ S b N h := by
  unfold S
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hbd : BddAbove ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) :=
    (isCompact_Icc.image (contDiff_iteratedDeriv h hh i).continuous.norm).bddAbove
  have hmem : ‖iteratedDeriv i h 0‖ ∈
      ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) :=
    ⟨0, ⟨le_rfl, le_of_lt hb⟩, rfl⟩
  exact le_trans (norm_nonneg _) (le_csSup hbd hmem)

private lemma jet_le_S (b : ℝ) (hb : 0 < b) (N : ℕ) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (i : ℕ) (hi : i ≤ N) (x : ℝ) (hx : x ∈ Set.Icc 0 b) :
    ‖iteratedDeriv i h x‖ ≤ S b N h := by
  have hbd : BddAbove ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) :=
    (isCompact_Icc.image (contDiff_iteratedDeriv h hh i).continuous.norm).bddAbove
  have hmem : ‖iteratedDeriv i h x‖ ∈
      ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) := ⟨x, hx, rfl⟩
  have h1 : ‖iteratedDeriv i h x‖ ≤
      sSup ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) := le_csSup hbd hmem
  have hnonneg : ∀ j ∈ Finset.range (N + 1),
      0 ≤ sSup ((fun y : ℝ => ‖iteratedDeriv j h y‖) '' Set.Icc 0 b) := by
    intro j _
    have hbdj : BddAbove ((fun y : ℝ => ‖iteratedDeriv j h y‖) '' Set.Icc 0 b) :=
      (isCompact_Icc.image (contDiff_iteratedDeriv h hh j).continuous.norm).bddAbove
    have hmem0 : ‖iteratedDeriv j h 0‖ ∈
        ((fun y : ℝ => ‖iteratedDeriv j h y‖) '' Set.Icc 0 b) :=
      ⟨0, ⟨le_rfl, le_of_lt hb⟩, rfl⟩
    exact le_trans (norm_nonneg _) (le_csSup hbdj hmem0)
  have h2 : sSup ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) ≤ S b N h := by
    unfold S
    exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  linarith

private lemma norm_mellin_le (f : ℝ → ℂ) (b a M : ℝ) (hb : 0 < b) (ha : 0 < a)
    (hM : 0 ≤ M) (hf0 : ∀ x : ℝ, b < x → f x = 0)
    (hfM : ∀ x ∈ Set.Icc 0 b, ‖f x‖ ≤ M)
    (w : ℂ) (hw : w.re = a) :
    ‖mellin f w‖ ≤ M * (b ^ a / a) := by
  have hb0 : (0 : ℝ) ≤ b := le_of_lt hb
  have hrpow : Integrable (fun x : ℝ => x ^ (a - 1)) (volume.restrict (Set.Ioc 0 b)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
      (by linarith : -1 < a - 1)).1
  have hInt : IntegrableOn (fun y : ℝ => M * y ^ (a - 1)) (Set.Ioc 0 b) volume :=
    hrpow.const_mul M
  have hGint : Integrable
      ((Set.Ioc (0 : ℝ) b).indicator (fun y : ℝ => M * y ^ (a - 1))) volume :=
    IntegrableOn.integrable_indicator hInt measurableSet_Ioc
  have hbound : ∀ x : ℝ,
      ‖(Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => (y : ℂ) ^ (w - 1) • f y) x‖ ≤
        (Set.Ioc (0 : ℝ) b).indicator (fun y : ℝ => M * y ^ (a - 1)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · by_cases hxb : x ∈ Set.Ioc (0 : ℝ) b
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxb]
        have hnorm : ‖(x : ℂ) ^ (w - 1) • f x‖ = x ^ (a - 1) * ‖f x‖ := by
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re,
            Complex.one_re, hw]
        rw [hnorm, mul_comm (x ^ (a - 1)) ‖f x‖]
        exact mul_le_mul_of_nonneg_right (hfM x ⟨le_of_lt hxb.1, hxb.2⟩)
          (Real.rpow_nonneg (le_of_lt hx) _)
      · have hbx : b < x := by
          simp only [Set.mem_Ioi] at hx
          simp only [Set.mem_Ioc, not_and, not_le] at hxb
          exact hxb hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hxb,
          hf0 x hbx, smul_zero, norm_zero]
    · rw [Set.indicator_of_notMem hx]
      by_cases hxb : x ∈ Set.Ioc (0 : ℝ) b
      · rw [Set.indicator_of_mem hxb, norm_zero]
        exact mul_nonneg hM (Real.rpow_nonneg (le_of_lt hxb.1) _)
      · rw [Set.indicator_of_notMem hxb]; simp
  have hmain := MeasureTheory.norm_integral_le_of_norm_le hGint
    (Filter.Eventually.of_forall hbound)
  have hmell : mellin f w =
      ∫ x, (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => (y : ℂ) ^ (w - 1) • f y) x := by
    rw [mellin]
    exact (MeasureTheory.integral_indicator measurableSet_Ioi).symm
  rw [hmell]
  refine le_trans hmain ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.integral_const_mul,
    ← intervalIntegral.integral_of_le hb0,
    integral_rpow (Or.inl (by linarith : -1 < a - 1))]
  have ha1 : a - 1 + 1 = a := by ring
  rw [ha1, Real.zero_rpow (ne_of_gt ha), sub_zero]

private lemma rpow_le_endpoints (b : ℝ) (hb : 0 < b) {u v σ : ℝ}
    (hσ : σ ∈ Set.Icc u v) : b ^ σ ≤ max (b ^ u) (b ^ v) := by
  rcases le_total 1 b with hb1 | hb1
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le hb1 hσ.2) (le_max_right _ _)
  · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hb hb1 hσ.1) (le_max_left _ _)

theorem originMellin_source_vertical_bound
    (b : ℝ) (hb : 0 < b) (u v : ℝ) (huv : u ≤ v) (k : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (h : ℝ → ℂ), ContDiff ℝ ∞ h → HasCompactSupport h →
        PositiveSideSupport b h →
        ∀ (σ t : ℝ), σ ∈ Set.Icc u v → 1 ≤ |t| →
          (1 + |t|) ^ k *
            ‖Complex.Gammaℂ ((σ : ℂ) + (t : ℂ) * Complex.I) *
              originMellinQ h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * S b N h := by
  set m : ℕ := k + Nat.ceil (-u) + 1 with hmdef
  have hmk : k ≤ m := by omega
  have hceil : -u ≤ (Nat.ceil (-u) : ℝ) := Nat.le_ceil (-u)
  have hmcast : (m : ℝ) = (k : ℝ) + (Nat.ceil (-u) : ℝ) + 1 := by
    rw [hmdef]; push_cast; ring
  have hum : 0 < u + (m : ℝ) := by rw [hmcast]; linarith
  set C_D : ℝ := max (b ^ (u + (m : ℝ))) (b ^ (v + (m : ℝ))) / (u + (m : ℝ)) with hCDdef
  have hCDpos : 0 < C_D := by
    rw [hCDdef]
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hb _) (le_max_left _ _)) hum
  refine ⟨m, (2 : ℝ) ^ k * C_D, mul_pos (pow_pos (by norm_num) k) hCDpos, ?_⟩
  intro h hh hc hpos σ t hσ ht
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hs_ne : -(m : ℝ) < s.re := by rw [hsre]; linarith [hσ.1]
  have hsim_ne : s.im ≠ 0 := by
    rw [hsim]
    exact abs_pos.mp (lt_of_lt_of_le zero_lt_one ht)
  have hshift := Gammaℂ_mul_originMellinQ_eq_shift h hh hc m s hs_ne hsim_ne
  have hS : 0 ≤ S b m h := S_nonneg_aux b hb m h hh
  have hnum : ‖mellin (iteratedDeriv m h) (s + (m : ℂ))‖ ≤ S b m h * C_D := by
    have hbase := norm_mellin_le (iteratedDeriv m h) b (σ + (m : ℝ)) (S b m h) hb
      (by linarith [hσ.1]) hS
      (fun x hx => iteratedDeriv_eq_zero_of_gt b h hpos m x hx)
      (fun x hx => jet_le_S b hb m h hh m le_rfl x hx)
      (s + (m : ℂ)) (by simp [hsdef])
    refine le_trans hbase (mul_le_mul_of_nonneg_left ?_ hS)
    have hσm : σ + (m : ℝ) ∈ Set.Icc (u + (m : ℝ)) (v + (m : ℝ)) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have h1 : b ^ (σ + (m : ℝ)) ≤ max (b ^ (u + (m : ℝ))) (b ^ (v + (m : ℝ))) :=
      rpow_le_endpoints b hb hσm
    have h2 : 1 / (σ + (m : ℝ)) ≤ 1 / (u + (m : ℝ)) :=
      one_div_le_one_div_of_le (by linarith [hum]) (by linarith [hσ.1])
    rw [hCDdef]
    calc b ^ (σ + (m : ℝ)) / (σ + (m : ℝ))
        ≤ max (b ^ (u + (m : ℝ))) (b ^ (v + (m : ℝ))) / (σ + (m : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by linarith [hσ.1])
      _ ≤ max (b ^ (u + (m : ℝ))) (b ^ (v + (m : ℝ))) / (u + (m : ℝ)) :=
          div_le_div_of_nonneg_left (le_trans (Real.rpow_nonneg hb.le _) (le_max_left _ _))
            (by linarith [hum]) (by linarith [hσ.1])
  have hden : |t| ^ m ≤ ‖∏ j ∈ Finset.range m, (s + (j : ℂ))‖ := by
    rw [norm_prod]
    calc |t| ^ m = ∏ _j ∈ Finset.range m, |t| := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range m, ‖s + (j : ℂ)‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
          have him : (s + (j : ℂ)).im = t := by simp [hsdef]
          calc |t| = |(s + (j : ℂ)).im| := by rw [him]
            _ ≤ ‖s + (j : ℂ)‖ := by simpa using RCLike.abs_im_le_norm (s + (j : ℂ))
  have hprod : ‖Complex.Gammaℂ s * originMellinQ h s‖ ≤ S b m h * C_D / |t| ^ m := by
    rw [hshift, norm_div, norm_mul]
    have hone : ‖(-1 : ℂ) ^ m‖ = 1 := by simp
    rw [hone, one_mul]
    have htposm : 0 < |t| ^ m := by
      rw [← hsim]; exact pow_pos (abs_pos.mpr hsim_ne) m
    exact le_trans (div_le_div_of_nonneg_right hnum (norm_nonneg _))
      (div_le_div_of_nonneg_left (mul_nonneg hS hCDpos.le) htposm hden)
  have ht1 : 1 ≤ |t| := ht
  have htpos : 0 < |t| ^ m := pow_pos (lt_of_lt_of_le zero_lt_one ht1) m
  have hratio : (1 + |t|) ^ k / |t| ^ m ≤ 2 ^ k := by
    rw [div_le_iff₀ htpos]
    calc (1 + |t|) ^ k ≤ 2 ^ k * |t| ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * |t| ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hmk) (by positivity)
  calc (1 + |t|) ^ k * ‖Complex.Gammaℂ s * originMellinQ h s‖
      ≤ (1 + |t|) ^ k * (S b m h * C_D / |t| ^ m) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = S b m h * C_D * ((1 + |t|) ^ k / |t| ^ m) := by ring
    _ ≤ S b m h * C_D * 2 ^ k :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hS hCDpos.le)
    _ = (2 : ℝ) ^ k * C_D * S b m h := by ring

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.PositiveLineInversion
section






noncomputable section

open MeasureTheory

open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem mellin_inversion_positive_line (h : ℝ → ℂ)
    (h_smooth : ContDiff ℝ ∞ h) (h_compact : HasCompactSupport h)
    (σ : ℝ) (hσ : 0 < σ) :
    Complex.VerticalIntegrable (mellin h) σ MeasureTheory.volume ∧
      ∀ x : ℝ, 0 < x → mellinInv σ (mellin h) x = h x := by

  have hF : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (mellin h) s := by
    intro s hs
    have hd := differentiableAt_mellin_iteratedDeriv_of_pos (h := h) h_smooth h_compact 0 hs
    rwa [iteratedDeriv_zero] at hd
  have hcont : Continuous fun t : ℝ => mellin h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hF _ (by simp [hσ])).continuousAt.comp (by fun_prop)

  obtain ⟨C, hCpos, hC⟩ :=
    Gammaℂ_mul_originMellinQ_rapid_decay h h_smooth h_compact σ σ le_rfl 2
  have hbound : ∀ t : ℝ, 1 ≤ |t| →
      ‖mellin h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    intro t ht
    have hre : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ]
    have h1 := hC σ t le_rfl le_rfl ht
    rw [Gammaℂ_mul_originMellinQ_eq_mellin h h_smooth h_compact
      ((σ : ℂ) + (t : ℂ) * Complex.I) hre] at h1
    set d : ℝ := (1 + |t|) ^ 2 with hd
    have hdpos : 0 < d := by positivity
    have h3 : d⁻¹ * (d * ‖mellin h ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤ d⁻¹ * C :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hdpos), one_mul] at h3
    have hdt : d⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
      rw [hd]
      exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg t, sq_abs t])
    calc ‖mellin h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ d⁻¹ * C := h3
      _ = C * d⁻¹ := by ring
      _ ≤ C * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hdt hCpos.le
  have hgi : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) volume := by
    simpa [smul_eq_mul] using integrable_inv_one_add_sq.const_mul C

  have hIic : IntegrableOn (fun t : ℝ => mellin h ((σ : ℂ) + (t : ℂ) * Complex.I))
      (Set.Iic (-1)) volume := by
    refine Integrable.mono' hgi.integrableOn
      (hcont.stronglyMeasurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact hbound t (by
      have ht' : t ≤ -1 := ht
      rw [abs_of_nonpos (by linarith)]
      linarith)
  have hIci : IntegrableOn (fun t : ℝ => mellin h ((σ : ℂ) + (t : ℂ) * Complex.I))
      (Set.Ici 1) volume := by
    refine Integrable.mono' hgi.integrableOn
      (hcont.stronglyMeasurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact hbound t (le_trans ht (le_abs_self t))

  have hIcc : IntegrableOn (fun t : ℝ => mellin h ((σ : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc (-1) 1) volume := hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hVI : Complex.VerticalIntegrable (mellin h) σ MeasureTheory.volume := by
    have hIic1 : IntegrableOn (fun t : ℝ => mellin h ((σ : ℂ) + (t : ℂ) * Complex.I))
        (Set.Iic 1) volume := by
      rw [← Set.Iic_union_Icc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hIic.union hIcc
    have huniv : IntegrableOn (fun t : ℝ => mellin h ((σ : ℂ) + (t : ℂ) * Complex.I))
        Set.univ volume := by
      rw [← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hIic1.union hIci
    have : Integrable (fun t : ℝ => mellin h ((σ : ℂ) + (t : ℂ) * Complex.I)) volume := by
      rwa [IntegrableOn, Measure.restrict_univ] at huniv
    exact this
  refine ⟨hVI, fun x hx => ?_⟩
  have hconv : MellinConvergent h σ := by
    have hd := mellinConvergent_iteratedDeriv_of_pos (h := h) h_smooth h_compact 0
      (s := (σ : ℂ)) (by simpa using hσ)
    rwa [iteratedDeriv_zero] at hd
  exact mellinInv_mellin_eq σ h hx hconv hVI (h_smooth.continuous.continuousAt)

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.OriginRegularization
section






noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def originMellinH (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  Complex.Gammaℂ s * originMellinQ h s

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Gamma.QuotientBounds
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Reference only; no source code copied.
-/

noncomputable section
open scoped NumberField Classical
open scoped Real
open scoped ComplexConjugate
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def gammaQuotient (r : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℂ s ^ r * (Complex.Gammaℂ (1 - s))⁻¹ ^ r

theorem gammaQuotient_eq_div (r : ℕ) (s : ℂ) :
    gammaQuotient r s = (Complex.Gammaℂ s / Complex.Gammaℂ (1 - s)) ^ r := by
  simp [gammaQuotient, div_eq_mul_inv, mul_pow]

theorem gammaQuotient_differentiableOn (r : ℕ) :
    DifferentiableOn ℂ (gammaQuotient r) {s : ℂ | 0 < s.re} := by
  intro s hs
  simp only [Set.mem_setOf_eq] at hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hGam : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m h => ?_
    have h2 : s.re = -(m:ℝ) := by rw [h]; simp
    have hm : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    rw [h2] at hs
    linarith
  have hnum : DifferentiableAt ℂ (fun s : ℂ => Complex.Gammaℂ s) s := by
    have heq : (fun s : ℂ => Complex.Gammaℂ s)
        = fun s : ℂ => (2:ℂ) * (2 * (Real.pi:ℂ)) ^ (-s) * Complex.Gamma s := by
      funext s; rw [Complex.Gammaℂ_def]
    rw [heq]
    exact ((differentiableAt_const (2:ℂ)).mul (differentiableAt_id.neg.const_cpow
      (Or.inl (by norm_num : (2 * (Real.pi:ℂ)) ≠ 0)))).mul hGam
  have hden : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℂ (1 - s))⁻¹) s :=
    Complex.differentiable_Gammaℂ_inv.differentiableAt.comp s
      ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)
  exact ((hnum.pow r).mul (hden.pow r))

private lemma norm_cpow_ofReal_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {w : ℂ}
    (hw : 0 ≤ w.re) : ‖(y:ℂ)^w‖ ≤ 1 := by
  rcases hy0.lt_or_eq with h | h
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos h]
    exact Real.rpow_le_one hy0 hy1 hw
  · subst h
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · rw [Complex.ofReal_zero, Complex.zero_cpow hw0]; simp

private lemma norm_betaIntegral_le {u : ℂ} {d a : ℝ} (hu : 0 < u.re) (ha : 0 < a)
    (hau : a ≤ u.re) (hd : 1 ≤ d) :
    ‖Complex.betaIntegral u (d:ℂ)‖ ≤ 1 / a := by
  rw [Complex.betaIntegral]
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hg : IntervalIntegrable (fun x : ℝ => x ^ (a - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)
  refine (intervalIntegral.norm_integral_le_of_norm_le h01 ?_ hg).trans ?_
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [norm_mul]
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have h1 : ‖(x:ℂ)^(u-1)‖ ≤ x ^ (a - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have : a - 1 ≤ (u - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 this
    have h2 : ‖(1 - (x:ℂ))^((d:ℂ)-1)‖ ≤ 1 := by
      have hcast : (1 - (x:ℂ)) = ((1 - x : ℝ):ℂ) := by push_cast; ring
      rw [hcast]
      refine norm_cpow_ofReal_le_one (by linarith) (by linarith) ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]; linarith
    calc ‖(x:ℂ)^(u-1)‖ * ‖(1 - (x:ℂ))^((d:ℂ)-1)‖ ≤ x ^ (a-1) * 1 := by gcongr
      _ = x ^ (a-1) := by ring
  · have h1 : a - 1 + 1 = a := by ring
    rw [integral_rpow (Or.inl (by linarith : -1 < a - 1)), h1, Real.one_rpow,
      Real.zero_rpow ha.ne']
    simp

private lemma norm_ofReal_eq_abs (x : ℝ) : ‖(x:ℂ)‖ = |x| := by
  have h : ‖(x:ℂ)‖^2 = x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : |‖(x:ℂ)‖| = |x| := by rw [← sq_eq_sq_iff_abs_eq_abs, h]
  rwa [abs_of_nonneg (norm_nonneg _)] at h2

private lemma ascPochhammer_eval_prod (N : ℕ) (z : ℂ) :
    (ascPochhammer ℂ N).eval z = ∏ j ∈ Finset.range N, (z + (j:ℂ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ]
    congr 1
    simp

private lemma norm_ascPochhammer_eval_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (N : ℕ) (s : ℂ)
    (hs : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖(ascPochhammer ℂ N).eval (1 - s)‖ ≤ ((b + 1 + N) * (1 + |s.im|))^N := by
  rw [ascPochhammer_eval_prod]
  have hprod : ‖∏ j ∈ Finset.range N, ((1 - s) + (j:ℂ))‖
      = ∏ j ∈ Finset.range N, ‖((1 - s) + (j:ℂ))‖ := norm_prod _ _
  rw [hprod]
  calc ∏ j ∈ Finset.range N, ‖((1 - s) + (j:ℂ))‖
      ≤ ∏ j ∈ Finset.range N, ((b + 1 + N) * (1 + |s.im|)) := by
        gcongr with j hj
        have hjN : (j:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hj)
        have hre : |1 - s.re + (j:ℝ)| ≤ b + 1 + N := by
          have hb1 : |1 - s.re| ≤ b + 1 := by
            rw [abs_le]; constructor <;> linarith
          have hjabs : |(j:ℝ)| = (j:ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
          calc |1 - s.re + (j:ℝ)| ≤ |1 - s.re| + |(j:ℝ)| := abs_add_le _ _
            _ = |1 - s.re| + (j:ℝ) := by rw [hjabs]
            _ ≤ (b + 1) + N := by linarith
        have hre' : ((1 - s) + (j:ℂ)).re = 1 - s.re + (j:ℝ) := by
          simp [Complex.add_re, Complex.sub_re]
        have him' : ((1 - s) + (j:ℂ)).im = -s.im := by
          simp [Complex.add_im, Complex.sub_im]
        calc ‖((1 - s) + (j:ℂ))‖ ≤ |((1 - s) + (j:ℂ)).re| + |((1 - s) + (j:ℂ)).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |1 - s.re + (j:ℝ)| + |s.im| := by rw [hre', him', abs_neg]
          _ ≤ (b + 1 + N) + |s.im| := by linarith
          _ ≤ (b + 1 + N) * (1 + |s.im|) := by
              have h1 : (1:ℝ) ≤ b + 1 + N := by
                have h2 : (0:ℝ) ≤ b := le_trans ha.le hab
                push_cast; linarith
              nlinarith [abs_nonneg s.im]
    _ = ((b + 1 + N) * (1 + |s.im|))^N := by
        rw [Finset.prod_const, Finset.card_range]

private lemma gamma_ratio_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Complex.Gamma s / Complex.Gamma (1 - s)‖ ≤
        C * (1 + |s.im|) ^ (Nat.ceil (2 * b) + 1) := by
  set N : ℕ := Nat.ceil (2 * b) + 1 with hNdef
  have hN : 2 * b + 1 ≤ (N:ℝ) := by
    have h := Nat.le_ceil (2 * b)
    rw [hNdef]; push_cast; linarith
  have hCval : 0 < (1/a) * (b + 1 + N)^N + 1 := by
    have h1 : (0:ℝ) < 1/a := by positivity
    have h2 : (0:ℝ) ≤ (b + 1 + N)^N :=
      pow_nonneg (by linarith [ha, hab] : (0:ℝ) ≤ b + 1 + N) N
    have h3 : (0:ℝ) ≤ 1/a * (b + 1 + N)^N := mul_nonneg h1.le h2
    linarith
  refine ⟨(1/a) * (b + 1 + N)^N + 1, hCval, ?_⟩
  intro s hs hsb
  by_cases hpole : ∃ k : ℕ, 1 - s = -(k:ℂ)
  · obtain ⟨k, hk⟩ := hpole
    have hz : Complex.Gamma (1 - s) = 0 := by rw [hk, Complex.Gamma_neg_nat_eq_zero]
    rw [hz, div_zero, norm_zero]
    exact mul_nonneg hCval.le (by positivity)
  · push Not at hpole
    have hPne : (ascPochhammer ℂ N).eval (1 - s) ≠ 0 := by
      rw [ascPochhammer_eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      exact fun h => hpole j ((eq_neg_iff_add_eq_zero).mpr h)
    have hGne : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hpole
    have hG1N : Complex.Gamma (1 - s + N) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      linarith [hs, hN, hab]
    have hG1 : Complex.Gamma (1 - s)
        = Complex.Gamma (1 - s + N) / (ascPochhammer ℂ N).eval (1 - s) := by
      rw [eq_div_iff hPne, mul_comm]
      rw [← Complex.Gamma_add_nat_div_Gamma_eq (1 - s) hpole]
      rw [div_mul_cancel₀ _ hGne]
    have hratio : Complex.Gamma s / Complex.Gamma (1 - s)
        = Complex.Gamma s / Complex.Gamma (1 - s + N) * (ascPochhammer ℂ N).eval (1 - s) := by
      rw [hG1]
      field_simp
    set d : ℝ := 1 - 2 * s.re + N with hddef
    have hd1 : 1 ≤ d := by rw [hddef]; push_cast; linarith [hsb, hN]
    have hd2 : 2 ≤ d := by rw [hddef]; push_cast; linarith [hsb, hN]
    have hd0 : 0 < d := by linarith
    have hs0 : 0 < s.re := lt_of_lt_of_le ha hs
    have hconj : conj (1 - s + N) = s + (d:ℂ) := by
      rw [hddef]
      apply Complex.ext <;>
        simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
          Complex.conj_im] <;> ring
    have hnormG : ‖Complex.Gamma (1 - s + N)‖ = ‖Complex.Gamma (s + (d:ℂ))‖ := by
      rw [← Complex.norm_conj (Complex.Gamma (1 - s + N)),
        ← Complex.Gamma_conj (1 - s + N), hconj]
    have hGsd : Complex.Gamma (s + (d:ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith)
    have hGd : Complex.Gamma (d:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hd0)
    have hkey : Complex.Gamma s / Complex.Gamma (s + (d:ℂ))
        = Complex.betaIntegral s (d:ℂ) / Complex.Gamma (d:ℂ) := by
      rw [eq_div_iff hGd, div_mul_eq_mul_div, Complex.Gamma_mul_Gamma_eq_betaIntegral hs0 hd0,
        mul_div_cancel_left₀ _ hGsd]
    have hratio2 : ‖Complex.Gamma s / Complex.Gamma (1 - s + N)‖ ≤ 1 / a := by
      have h1 : ‖Complex.Gamma s / Complex.Gamma (1 - s + N)‖
          = ‖Complex.Gamma s / Complex.Gamma (s + (d:ℂ))‖ := by
        rw [norm_div, norm_div, hnormG]
      rw [h1, hkey, norm_div]
      have hB : ‖Complex.betaIntegral s (d:ℂ)‖ ≤ 1 / a := norm_betaIntegral_le hs0 ha hs hd1
      have hGd1 : 1 ≤ ‖Complex.Gamma (d:ℂ)‖ := by
        rw [Complex.Gamma_ofReal, norm_ofReal_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hd0)]
        have hmono : Real.Gamma 2 ≤ Real.Gamma d :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2:ℝ) ∈ Set.Ici 2 by norm_num)
            (show d ∈ Set.Ici 2 from hd2) hd2
        exact le_trans (le_of_eq Real.Gamma_two.symm) hmono
      rw [div_le_iff₀ (by linarith : (0:ℝ) < ‖Complex.Gamma (d:ℂ)‖)]
      calc ‖Complex.betaIntegral s (d:ℂ)‖ ≤ 1 / a := hB
        _ ≤ 1 / a * ‖Complex.Gamma (d:ℂ)‖ := by
            have : (0:ℝ) ≤ 1/a := by positivity
            nlinarith [hGd1]
    calc ‖Complex.Gamma s / Complex.Gamma (1 - s)‖
        = ‖Complex.Gamma s / Complex.Gamma (1 - s + N)‖
            * ‖(ascPochhammer ℂ N).eval (1 - s)‖ := by rw [hratio, norm_mul]
      _ ≤ (1/a) * ((b + 1 + N) * (1 + |s.im|))^N :=
          mul_le_mul hratio2 (norm_ascPochhammer_eval_le ha hab N s hs hsb)
            (norm_nonneg _) (by positivity)
      _ = (1/a) * (b + 1 + N)^N * (1 + |s.im|)^N := by rw [mul_pow]; ring
      _ ≤ ((1/a) * (b + 1 + N)^N + 1) * (1 + |s.im|)^N := by
          have h1 : (0:ℝ) ≤ (1 + |s.im|)^N := by positivity
          nlinarith [h1]

theorem gammaQuotient_polynomial_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (r : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖(Complex.Gammaℂ s / Complex.Gammaℂ (1 - s)) ^ r‖ ≤
        C * (1 + |s.im|) ^ k := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := gamma_ratio_bound ha hab
  refine ⟨(C₀ * (2*π)^(1-2*a) + 1)^r, (Nat.ceil (2*b)+1) * r, by positivity, ?_⟩
  intro s hs hsb
  have hne : (2*π:ℂ) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    exact_mod_cast (ne_of_gt (by positivity : (0:ℝ) < π))
  have hcpow : (2*π:ℂ)^(-s) / (2*π:ℂ)^(-(1-s)) = (2*π:ℂ)^(1-2*s) := by
    rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hne]
    congr 1
    ring
  have hdecomp : Complex.Gammaℂ s / Complex.Gammaℂ (1 - s)
      = (2*π:ℂ)^(1-2*s) * (Complex.Gamma s / Complex.Gamma (1 - s)) := by
    rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, ← div_mul_div_comm,
      mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0), hcpow]
  have hnormx : ‖Complex.Gammaℂ s / Complex.Gammaℂ (1 - s)‖ ≤
      (C₀ * (2*π)^(1-2*a)) * (1 + |s.im|)^(Nat.ceil (2*b)+1) := by
    rw [hdecomp, norm_mul]
    have h2 : ‖(2*π:ℂ)^(1-2*s)‖ ≤ (2*π)^(1-2*a) := by
      have hbase : (2:ℂ) * (π:ℂ) = ((2*π : ℝ):ℂ) := by push_cast; ring
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2*π)]
      have hre : (1 - 2*s).re = 1 - 2*s.re := by
        simp [Complex.sub_re, Complex.one_re, Complex.mul_re]
      rw [hre]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*π)
        (by linarith)
    calc ‖(2*π:ℂ)^(1-2*s)‖ * ‖Complex.Gamma s / Complex.Gamma (1 - s)‖
        ≤ (2*π)^(1-2*a) * (C₀ * (1 + |s.im|)^(Nat.ceil (2*b)+1)) :=
          mul_le_mul h2 (hC₀ s hs hsb) (norm_nonneg _) (by positivity)
      _ = C₀ * (2*π)^(1-2*a) * (1 + |s.im|)^(Nat.ceil (2*b)+1) := by ring
  rw [norm_pow]
  calc ‖Complex.Gammaℂ s / Complex.Gammaℂ (1 - s)‖ ^ r
      ≤ ((C₀ * (2*π)^(1-2*a)) * (1 + |s.im|)^(Nat.ceil (2*b)+1))^r :=
        pow_le_pow_left₀ (norm_nonneg _) hnormx r
    _ = (C₀ * (2*π)^(1-2*a))^r * ((1 + |s.im|)^(Nat.ceil (2*b)+1))^r := by rw [mul_pow]
    _ = (C₀ * (2*π)^(1-2*a))^r * (1 + |s.im|)^((Nat.ceil (2*b)+1) * r) := by rw [← pow_mul]
    _ ≤ (C₀ * (2*π)^(1-2*a) + 1)^r * (1 + |s.im|)^((Nat.ceil (2*b)+1) * r) := by
        have h1 : (0:ℝ) ≤ (1 + |s.im|)^((Nat.ceil (2*b)+1) * r) := by positivity
        have h2 : (0:ℝ) ≤ C₀ * (2*π)^(1-2*a) := by positivity
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ h2 (by linarith : C₀ * (2*π)^(1-2*a) ≤ C₀ * (2*π)^(1-2*a) + 1) r) h1

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ReflectedSquareGammaDuplication
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma gamma_ne_zero_of_im_ne (z : ℂ) (hz : z.im ≠ 0) : Complex.Gamma z ≠ 0 := by
  intro h
  rw [Complex.Gamma_eq_zero_iff] at h
  obtain ⟨m, rfl⟩ := h
  simpa using hz

private lemma sqrt_pi_ne_zero : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 Real.pi_pos))

private lemma gamma_mul_half (s : ℂ) :
    Complex.Gamma (s / 2) * Complex.Gamma ((1 + s) / 2) =
      Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ↑(Real.sqrt Real.pi) := by
  have h := Complex.Gamma_mul_Gamma_add_half (s / 2)
  rw [show 2 * (s / 2) = s by ring, show s / 2 + 1 / 2 = (1 + s) / 2 by ring] at h
  exact h

private lemma gamma_one_sub_mul (s : ℂ) :
    Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2) =
      Complex.Gamma (1 - s) * (2 : ℂ) ^ s * ↑(Real.sqrt Real.pi) := by
  have h := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
  rw [show 2 * ((1 - s) / 2) = 1 - s by ring, show (1 - s) / 2 + 1 / 2 = 1 - s / 2 by ring] at h
  rw [show (1 : ℂ) - (1 - s) = s by ring] at h
  exact h

private lemma two_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem reflected_square_gamma_duplication (s : ℂ) (hs : s.im ≠ 0) :
    Complex.Gammaℂ s * Complex.Gammaℂ ((1 - s) / 2) /
        (Complex.Gammaℂ (1 - s) * Complex.Gammaℂ ((1 + s) / 2)) =
      (2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) /
        Complex.Gammaℂ (1 - s / 2) := by
  have hGs2 : Complex.Gamma (s / 2) ≠ 0 :=
    gamma_ne_zero_of_im_ne _ (by simp [Complex.div_im, hs])
  have hG1ps2 : Complex.Gamma ((1 + s) / 2) ≠ 0 :=
    gamma_ne_zero_of_im_ne _ (by simp [Complex.div_im, Complex.add_im, hs])
  have hG1s2 : Complex.Gamma ((1 - s) / 2) ≠ 0 :=
    gamma_ne_zero_of_im_ne _ (by simp [Complex.div_im, Complex.sub_im, hs])
  have hG1ms2 : Complex.Gamma (1 - s / 2) ≠ 0 :=
    gamma_ne_zero_of_im_ne _ (by simp [Complex.div_im, Complex.sub_im, hs])
  have hG2ms2 : Complex.Gamma ((2 - s) / 2) ≠ 0 :=
    gamma_ne_zero_of_im_ne _ (by simp [Complex.div_im, Complex.sub_im, hs])
  have hGs_eq : Complex.Gamma s = Complex.Gamma (s / 2) * Complex.Gamma ((1 + s) / 2) /
      ((2 : ℂ) ^ (1 - s) * ↑(Real.sqrt Real.pi)) := by
    rw [eq_div_iff (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)) sqrt_pi_ne_zero)]
    rw [← mul_assoc, ← gamma_mul_half s]
  have hG1s_eq : Complex.Gamma (1 - s) = Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2) /
      ((2 : ℂ) ^ s * ↑(Real.sqrt Real.pi)) := by
    rw [eq_div_iff (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)) sqrt_pi_ne_zero)]
    rw [← mul_assoc, ← gamma_one_sub_mul s]
  rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, Complex.Gammaℂ_def, Complex.Gammaℂ_def,
    Complex.Gammaℂ_def, Complex.Gammaℂ_def]
  rw [hGs_eq, hG1s_eq]
  field_simp [two_pi_ne_zero, two_ne_zero, sqrt_pi_ne_zero, hGs2, hG1ps2, hG1s2, hG1ms2, hG2ms2,
    Complex.cpow_ne_zero_iff.mpr (Or.inl two_pi_ne_zero), Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)]
  simp only [Complex.cpow_def_of_ne_zero two_pi_ne_zero, Complex.cpow_def_of_ne_zero two_ne_zero]
  simp only [← Complex.exp_add]
  congr 1
  ring

def reflectedSquareGammaContinuation (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) *
    (Complex.Gammaℂ (1 - s / 2))⁻¹

private lemma gamma_half_differentiableAt (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
  refine (Complex.differentiableAt_Gamma (s / 2) ?_).comp s
    (differentiableAt_id.div_const (2 : ℂ))
  intro m h
  have hpos : 0 < (s / 2).re := by
    rw [show (s / 2).re = s.re / 2 by simp [Complex.div_re]]
    linarith
  rw [h] at hpos
  simp at hpos
  exact absurd hpos (not_lt.mpr (Nat.cast_nonneg m))

theorem reflectedSquareGammaContinuation_differentiableOn :
    DifferentiableOn ℂ reflectedSquareGammaContinuation {s : ℂ | 0 < s.re} := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ => (2 : ℂ) ^ (2 * s - 1)) {s : ℂ | 0 < s.re} :=
    DifferentiableOn.const_cpow (f := fun s : ℂ => 2 * s - 1)
      ((differentiable_id.const_mul 2).sub_const 1).differentiableOn (Or.inl two_ne_zero)
  have h2 : DifferentiableOn ℂ (fun s : ℂ => Complex.Gammaℂ (s / 2)) {s : ℂ | 0 < s.re} := by
    change DifferentiableOn ℂ
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(s / 2)) * Complex.Gamma (s / 2))
      {s : ℂ | 0 < s.re}
    have hA2 : DifferentiableOn ℂ (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-(s / 2)))
        {s : ℂ | 0 < s.re} :=
      DifferentiableOn.const_cpow (f := fun s : ℂ => -(s / 2))
        ((differentiable_id.div_const (2 : ℂ)).neg).differentiableOn (Or.inl two_pi_ne_zero)
    have hG : DifferentiableOn ℂ (fun s : ℂ => Complex.Gamma (s / 2)) {s : ℂ | 0 < s.re} :=
      fun s hs => (gamma_half_differentiableAt s hs).differentiableWithinAt
    exact ((differentiable_const (c := (2 : ℂ))).differentiableOn.mul hA2).mul hG
  have h3 : DifferentiableOn ℂ (fun s : ℂ => (Complex.Gammaℂ (1 - s / 2))⁻¹)
      {s : ℂ | 0 < s.re} :=
    (Complex.differentiable_Gammaℂ_inv.comp
      ((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const (2 : ℂ)))).differentiableOn
  change DifferentiableOn ℂ (fun s : ℂ => (2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) *
      (Complex.Gammaℂ (1 - s / 2))⁻¹) {s : ℂ | 0 < s.re}
  exact (h1.mul h2).mul h3

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.MellinVerticalIntegral
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Reference only; no source code copied.
-/

noncomputable section
open MeasureTheory
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def verticalIntegral (c : ℝ) (f : ℂ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, f ((c : ℂ) + t * Complex.I)

theorem verticalIntegral_add (c : ℝ) (f g : ℂ → ℂ)
    (hf : Complex.VerticalIntegrable f c) (hg : Complex.VerticalIntegrable g c) :
    verticalIntegral c (fun s => f s + g s) =
      verticalIntegral c f + verticalIntegral c g := by
  unfold verticalIntegral
  rw [integral_add hf hg, mul_add]

theorem verticalIntegral_const_mul (c : ℝ) (z : ℂ) (f : ℂ → ℂ)
    (hf : Complex.VerticalIntegrable f c) :
    verticalIntegral c (fun s => z * f s) = z * verticalIntegral c f := by
  unfold verticalIntegral
  rw [integral_const_mul]
  ring

theorem verticalIntegral_one_sub (c : ℝ) (f : ℂ → ℂ) :
    verticalIntegral c (fun s => f (1 - s)) = verticalIntegral (1 - c) f := by
  unfold verticalIntegral
  congr 1
  have harg (t : ℝ) : (1 : ℂ) - ((c : ℂ) + t * Complex.I) =
      ((1 - c : ℝ) : ℂ) + (-t : ℝ) * Complex.I := by
    push_cast
    ring
  simp_rw [harg]
  exact integral_neg_eq_self (fun t : ℝ => f (((1 - c : ℝ) : ℂ) + t * Complex.I)) volume

theorem mellinInv_eq_verticalIntegral (c : ℝ) (f : ℂ → ℂ) {x : ℝ} (hx : 0 < x) :
    mellinInv c f x = verticalIntegral c (fun s => (x : ℂ) ^ (-s) * f s) := by
  simp [mellinInv, verticalIntegral, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_mul]

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end
