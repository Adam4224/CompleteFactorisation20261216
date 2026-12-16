-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0426
public import DZ436.P0416
public import DZ436.P0422
public import DZ436.P0219
public import DZ436.P0228

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.PrimitiveConductors.SexticSupport
section








open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.PrimitiveRay

variable {F : Type} [Field F] [NumberField F]

theorem primitiveRay_exists (hc : NumberField.IsTotallyComplex F)
    (Φ : IdeleClassGroup F →ₜ* ℂˣ)
    (ho : ∃ n : ℕ, 0 < n ∧ ∀ c : IdeleClassGroup F, Φ c ^ n = 1) :
    ∃ (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
      (ρ : ClassFieldTheory.RayClassGroup (RayClassBridge.narrowIdealModulus F m hm) →* ℂˣ)
      (χ : RayClassCharacter F m),
      χ.IsPrimitive ∧
      (∀ I : Ideal (𝓞 F), χ I =
        if h : I ≠ ⊥ ∧ I ⊔ m = ⊤ then
          (ρ (RayClassBridge.integralRayClass F m hm I h.1 h.2) : ℂ)
        else 0) ∧
      (∀ c : IdeleClassGroup F,
        ρ ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
          F (RayClassBridge.narrowIdealModulus F m hm)).symm
            (QuotientGroup.mk'
              (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
                F (RayClassBridge.narrowIdealModulus F m hm)).congruenceSubgroup c)) = Φ c) ∧
      (∀ c : IdeleClassGroup F,
        RayClassBridge.ideleClassCharacter F hc m hm χ c = Φ c) ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        IsLeast {k : ℕ | ∀ t : (v.adicCompletion F)ˣ,
          t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k →
            Φ (IdeleGroup.finitePlaceIdeleClass v t) = 1}
          ((RayClassBridge.narrowIdealModulus F m hm).finitePart v)) := by
  obtain ⟨_, _, m, hm, _, hdefining, hleast⟩ := conductorKernel hc Φ ho
  obtain ⟨ρ, _, χ, _, hzero, hρ, hχ⟩ :=
    rayDescent hc Φ.toMonoidHom m hm hdefining
  refine ⟨m, hm, ρ, χ, ?_, hzero, hρ, hχ, hleast⟩
  apply (primitive_iff_local_isLeast hc m hm χ).mpr
  intro v
  simp only [hχ]
  exact hleast v

theorem primitiveRay_support (hc : NumberField.IsTotallyComplex F)
    (Φ : IdeleClassGroup F →ₜ* ℂˣ)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (χ : RayClassCharacter F m)
    (hprimitive : χ.IsPrimitive)
    (hχ : ∀ c : IdeleClassGroup F,
      RayClassBridge.ideleClassCharacter F hc m hm χ c = Φ c)
    (v : HeightOneSpectrum (𝓞 F))
    (hunram : ∀ t : (v.adicCompletion F)ˣ,
      t ∈ (v.adicCompletionIntegers F).units →
        Φ (IdeleGroup.finitePlaceIdeleClass v t) = 1) :
    ¬ m ≤ v.asIdeal := by
  have hleast := (primitive_iff_local_isLeast hc m hm χ).mp hprimitive v
  have hzero : 0 ∈ {k : ℕ | ∀ t : (v.adicCompletion F)ˣ,
      t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k →
        RayClassBridge.ideleClassCharacter F hc m hm χ
          (IdeleGroup.finitePlaceIdeleClass v t) = 1} := by
    intro t ht
    rw [ClassFieldTheory.rayLocalHigherUnitGroup_zero] at ht
    rw [hχ]
    exact hunram t ht
  have he := Nat.eq_zero_of_le_zero (hleast.2 hzero)
  intro hdiv
  have hsupport : v ∈ (RayClassBridge.narrowIdealModulus F m hm).finitePart.support := by
    change v ∈ (↑(RayClassBridge.narrowIdealModulus F m hm).finitePart.support :
      Set (HeightOneSpectrum (𝓞 F)))
    rw [RayClassBridge.narrowIdealModulus_support]
    exact hdiv
  exact (Finsupp.mem_support_iff.mp hsupport) he

end DedekindZetaZeroFree.PrimitiveRay

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.Sextic.ArithmeticArtinCharacter
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.PrimitiveRay
variable {F : Type} [Field F] [NumberField F]

def arithmeticSexticArtinCharacter (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : F →+* ℂ) (u : Fˣ) : IdeleClassGroup F →ₜ* ℂˣ :=
  (sexticArtinCharacter ζ hζ σ u)⁻¹

@[simp] theorem arithmeticSexticArtinCharacter_apply
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (σ : F →+* ℂ)
    (u : Fˣ) (c : IdeleClassGroup F) :
    arithmeticSexticArtinCharacter ζ hζ σ u c =
      (sexticArtinCharacter ζ hζ σ u c)⁻¹ := rfl

theorem arithmeticSexticArtinCharacter_prime
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (σ : F →+* ℂ)
    (u : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hSix : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hu : v.valuation F (u : F) = 1) :
    ∃ j : Fin 6,
      v.valuation F ((u : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
        (ζ ^ 2) ^ j.val) < 1 ∧
      (arithmeticSexticArtinCharacter ζ hζ σ u
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
          (IdeleGroup.finitePrimeIdele v)) : ℂ) = σ ((ζ ^ 2) ^ j.val) := by
  obtain ⟨j, hj, he⟩ := sexticArtinCharacter_prime ζ hζ σ u v hSix hu
  refine ⟨j, hj, ?_⟩
  rw [arithmeticSexticArtinCharacter_apply, Units.val_inv_eq_inv_val, he, inv_inv]

theorem arithmeticSexticArtinCharacter_pow_six
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (σ : F →+* ℂ)
    (u : Fˣ) (c : IdeleClassGroup F) :
    arithmeticSexticArtinCharacter ζ hζ σ u c ^ 6 = 1 := by
  rw [arithmeticSexticArtinCharacter_apply, inv_pow,
    sexticArtinCharacter_pow_six, inv_one]

theorem arithmeticSexticArtinCharacter_unramified
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (σ : F →+* ℂ)
    (u : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hSix : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hu : v.valuation F (u : F) = 1)
    (t : (v.adicCompletion F)ˣ)
    (ht : t ∈ (v.adicCompletionIntegers F).units) :
    arithmeticSexticArtinCharacter ζ hζ σ u (IdeleGroup.finitePlaceIdeleClass v t) = 1 := by
  rw [arithmeticSexticArtinCharacter_apply,
    sexticArtinCharacter_unramified ζ hζ σ u v hSix hu t ht, inv_one]

theorem arithmeticSextic_primitiveRay_support
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (σ : F →+* ℂ)
    (u : Fˣ) (hc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (χ : RayClassCharacter F m)
    (hprimitive : χ.IsPrimitive)
    (hχ : ∀ c : IdeleClassGroup F,
      RayClassBridge.ideleClassCharacter F hc m hm χ c =
        arithmeticSexticArtinCharacter ζ hζ σ u c)
    (v : HeightOneSpectrum (𝓞 F))
    (hSix : (Ideal.absNorm v.asIdeal).Coprime 6)
    (hu : v.valuation F (u : F) = 1) : ¬ m ≤ v.asIdeal := by
  exact primitiveRay_support hc (arithmeticSexticArtinCharacter ζ hζ σ u) m hm χ
    hprimitive hχ v (arithmeticSexticArtinCharacter_unramified ζ hζ σ u v hSix hu)

end DedekindZetaZeroFree.PrimitiveRay

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.FrequencyClassesAndCharacterRigidity
section








section

open scoped NumberField Classical
open IsDedekindDomain
namespace DedekindZetaZeroFree.Detector.FrequencyCharacterRigidity
variable {F : Type} [Field F] [NumberField F]

private theorem character_one_of_factors (m : Ideal (𝓞 F)) (χ : RayClassCharacter F m)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → χ v.asIdeal = 1) : χ I = 1 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hI rfl).elim
  | h₂ I hu =>
    have he : I = ⊤ := by simpa using (isUnit_iff_eq_one.mp hu)
    rw [he, χ.map_top']
  | h₃ I p hI0 hp ih =>
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    rw [χ.map_mul', h v (dvd_mul_right p I), ih hI0 (fun w hw =>
      h w (dvd_mul_of_dvd_right hw p)), one_mul]

theorem prime_witness (m : Ideal (𝓞 F)) (p : HeightOneSpectrum (𝓞 F))
    (hp : ¬ m ≤ p.asIdeal) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ a - 1 ∈ m ∧ a ∈ p.asIdeal ∧ a ∉ p.asIdeal ^ 2 ∧
      ∀ v ∈ T, v ≠ p → ¬ m ≤ v.asIdeal → a ∉ v.asIdeal := by
  classical
  let B := (insert p T).filter (fun v => ¬ m ≤ v.asIdeal)
  have hpB : p ∈ B := by simp [B, hp]
  obtain ⟨b, hb, hb2⟩ := Ideal.exists_mem_pow_notMem_pow_succ p.asIdeal p.ne_bot
    p.isMaximal.ne_top 1
  simp only [pow_one] at hb
  let J : Option B → Ideal (𝓞 F) := fun i => match i with
    | none => m
    | some v => v.val.asIdeal ^ (if v.val = p then 2 else 1)
  let x : Option B → 𝓞 F := fun i => match i with
    | none => 1
    | some v => if v.val = p then b else 1
  have hpair : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some v =>
        have hv : ¬ m ≤ v.val.asIdeal := (Finset.mem_filter.mp v.property).2
        have hc : m ⊔ v.val.asIdeal = ⊤ := by
          rw [sup_comm]
          exact v.val.isMaximal.out.2 _
            (lt_of_le_of_ne le_sup_left (fun h => hv (h ▸ le_sup_right)))
        exact (Ideal.isCoprime_iff_sup_eq.mpr hc).pow_right
    | some v =>
      cases j with
      | none =>
        have hv : ¬ m ≤ v.val.asIdeal := (Finset.mem_filter.mp v.property).2
        have hc : v.val.asIdeal ⊔ m = ⊤ := v.val.isMaximal.out.2 _
          (lt_of_le_of_ne le_sup_left (fun h => hv (h ▸ le_sup_right)))
        exact (Ideal.isCoprime_iff_sup_eq.mpr hc).pow_left
      | some w =>
        apply HeightOneSpectrum.isCoprime_pow_of_ne
        intro he
        exact hij (congrArg some (Subtype.ext he))
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hpair x
  have ham : a - 1 ∈ m := ha none
  have hap : a - b ∈ p.asIdeal ^ 2 := by
    simpa [J, x] using ha (some ⟨p, hpB⟩)
  have ha2 : a ∉ p.asIdeal ^ 2 := by
    intro h
    apply hb2
    simpa only [sub_sub_cancel] using (p.asIdeal ^ 2).sub_mem h hap
  have ha0 : a ≠ 0 := by intro h; exact ha2 (h ▸ Submodule.zero_mem _)
  have ha1 : a ∈ p.asIdeal := by
    have hh := p.asIdeal.add_mem (Ideal.pow_le_self (by norm_num : (2 : ℕ) ≠ 0) hap) hb
    simpa only [sub_add_cancel] using hh
  refine ⟨a, ha0, ham, ha1, ha2, ?_⟩
  intro v hv hne hm
  have hvB : v ∈ B := by simp [B, hv, hm]
  have hh : a - 1 ∈ v.asIdeal := by simpa [J, x, hne] using ha (some ⟨v, hvB⟩)
  intro hav
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    simpa only [sub_sub_cancel] using v.asIdeal.sub_mem hav hh
  exact v.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem prime_values_one_of_cofinite [NumberField.IsTotallyComplex F]
    (m : Ideal (𝓞 F)) (χ : RayClassCharacter F m)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, χ v.asIdeal = 1)
    (p : HeightOneSpectrum (𝓞 F)) (hp : p.asIdeal ⊔ m = ⊤) : χ p.asIdeal = 1 := by
  classical
  let T := (Filter.eventually_cofinite.mp h).toFinset
  have hpm : ¬ m ≤ p.asIdeal := by
    intro hh
    have he : p.asIdeal ⊔ m = p.asIdeal := sup_eq_left.mpr hh
    exact p.isMaximal.ne_top (he.symm.trans hp)
  obtain ⟨a, ha, ham, hap, hap2, haT⟩ := prime_witness m p hpm T
  have hpdiv : p.asIdeal ∣ Ideal.span {a} := Ideal.dvd_span_singleton.mpr hap
  obtain ⟨I, hI⟩ := hpdiv
  have hI0 : I ≠ ⊥ := by
    intro hh
    rw [hh, Ideal.mul_bot] at hI
    exact ha (Ideal.span_singleton_eq_bot.mp hI)
  have hpI : ¬ p.asIdeal ∣ I := by
    intro hh
    apply hap2
    apply Ideal.dvd_span_singleton.mp
    rw [hI, pow_two]
    exact mul_dvd_mul_left p.asIdeal hh
  have hgood : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → χ v.asIdeal = 1 := by
    intro v hv
    have hdiv : v.asIdeal ∣ Ideal.span {a} := hI ▸ dvd_mul_of_dvd_right hv p.asIdeal
    have hav : a ∈ v.asIdeal := Ideal.dvd_span_singleton.mp hdiv
    have hne : v ≠ p := by intro hh; subst v; exact hpI hv
    have hm : ¬ m ≤ v.asIdeal := by
      intro hh
      have hsub : a - 1 ∈ v.asIdeal := hh ham
      have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
        simpa only [sub_sub_cancel] using v.asIdeal.sub_mem hav hsub
      exact v.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hvT : v ∉ T := fun hh => haT v hh hne hm hav
    simpa [T] using hvT
  have hχI := character_one_of_factors m χ I hI0 hgood
  have hpos : ∀ φ : F →+* ℝ, 0 < φ (a : F) := by
    intro φ
    exfalso
    apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ)
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext z
    simp [NumberField.ComplexEmbedding.conjugate]
  have he := χ.map_span' a ha ham hpos
  rw [hI, χ.map_mul', hχI, mul_one] at he
  exact he

theorem principal_of_cofinite_prime_values [NumberField.IsTotallyComplex F]
    (m : Ideal (𝓞 F)) (χ : RayClassCharacter F m)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, χ v.asIdeal = 1) :
    χ.IsPrincipal := by
  intro I hI hcop
  apply character_one_of_factors m χ I hI
  intro v hv
  apply prime_values_one_of_cofinite m χ h v
  apply top_le_iff.mp
  rw [← hcop]
  exact sup_le_sup_right (Ideal.dvd_iff_le.mp hv) m

end DedekindZetaZeroFree.Detector.FrequencyCharacterRigidity

end

section

open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector

noncomputable def frequencyGamma (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Subgroup Fˣ :=
  (S.unit F).map (powMonoidHom 6)

def frequencyEquivalent (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x y : Fˣ) : Prop :=
  x / y ∈ frequencyGamma F S

def sixthPowerFreeFrequency (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (u : Fˣ) : Prop :=
  (u : F) ∈ S.integer F ∧
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ∃ e : Fin 6, v.valuation F (u : F) = WithZero.exp (-(e.val : ℤ))

structure FrequencyRepresentatives (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) where
  carrier : Set Fˣ
  one_mem : (1 : Fˣ) ∈ carrier
  power_free : ∀ u ∈ carrier, sixthPowerFreeFrequency F S u
  represents : ∀ x : Fˣ, sixthPowerFreeFrequency F S x →
    ∃! u : carrier, frequencyEquivalent F S x u.val

theorem frequency_representatives_power_injective
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (U : FrequencyRepresentatives F S) (u v : U.carrier)
    (hPower : ∃ x : Fˣ, u.val / v.val = x ^ (6 : ℕ)) :
    u = v := by
  obtain ⟨x, hx⟩ := hPower
  have hxS : x ∈ S.unit F := by
    change ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S → w.valuation F (x : F) = 1
    intro w hw
    obtain ⟨a, ha⟩ := (U.power_free u.val u.property).2 w hw
    obtain ⟨b, hb⟩ := (U.power_free v.val v.property).2 w hw
    have heq := congrArg (fun y : Fˣ => w.valuation F (y : F)) hx
    simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      map_div₀, map_pow, ha, hb] at heq
    have hlog := congrArg WithZero.log heq
    rw [WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero,
      WithZero.log_exp, WithZero.log_exp, WithZero.log_pow] at hlog
    have hz : WithZero.log (w.valuation F (x : F)) = 0 := by
      simp only [nsmul_eq_mul] at hlog
      have ha' := a.isLt
      have hb' := b.isLt
      omega
    have hn : w.valuation F (x : F) ≠ 0 := by
      exact (map_ne_zero (w.valuation F)).mpr x.ne_zero
    rw [← WithZero.exp_log hn, hz, WithZero.exp_zero]
  have huv : frequencyEquivalent F S u.val v.val := by
    change u.val / v.val ∈ (S.unit F).map (powMonoidHom 6)
    exact ⟨x, hxS, hx.symm⟩
  obtain ⟨w, hw, huniq⟩ := U.represents u.val (U.power_free u.val u.property)
  have hu : frequencyEquivalent F S u.val u.val := by
    change u.val / u.val ∈ frequencyGamma F S
    simp
  exact (huniq u hu).trans (huniq v huv).symm

private theorem ratio_sixth (G : Type*) [CommGroup G] (u v x r s a b : G)
    (ha : x / (u * r ^ 6) = a ^ 6)
    (hb : x / (v * s ^ 6) = b ^ 6) :
    u / v = (b * s / (a * r)) ^ 6 := by
  have hu : u = x / (a ^ 6 * r ^ 6) := by
    have ha' := congrArg (fun z : G => z * (u * r ^ 6)) ha
    simp only [div_mul_cancel] at ha'
    apply (eq_div_iff_mul_eq'').mpr
    calc
      (a ^ 6 * r ^ 6) * u = a ^ 6 * (u * r ^ 6) := by ac_rfl
      _ = x := ha'.symm
  have hv : v = x / (b ^ 6 * s ^ 6) := by
    have hb' := congrArg (fun z : G => z * (v * s ^ 6)) hb
    simp only [div_mul_cancel] at hb'
    apply (eq_div_iff_mul_eq'').mpr
    calc
      (b ^ 6 * s ^ 6) * v = b ^ 6 * (v * s ^ 6) := by ac_rfl
      _ = x := hb'.symm
  rw [hu, hv]
  simp only [mul_pow, div_pow]
  simp [div_div_div_cancel_left]
private theorem unit_of_sixth {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (y : Fˣ)
    (hy : y ^ 6 ∈ S.unit F) : y ∈ S.unit F := by
  intro w hw
  have h := hy w hw
  simp only [Units.val_pow_eq_pow_val, map_pow] at h
  have hn : w.valuation F (y : F) ≠ 0 := (map_ne_zero (w.valuation F)).mpr y.ne_zero
  have hz := congrArg WithZero.log h
  rw [WithZero.log_pow] at hz
  simp only [WithZero.log_one, nsmul_eq_mul] at hz
  have hh : WithZero.log (w.valuation F (y : F)) = 0 := by omega
  rw [← WithZero.exp_log hn, hh, WithZero.exp_zero]

private theorem frequency_presentation_unique
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (U : FrequencyRepresentatives F S) (x : Fˣ)
    (p q : U.carrier × {J : Ideal (S.integer F) // J ≠ ⊥})
    (hp : ∃ r : S.integer F, r ≠ 0 ∧ Ideal.span {r} = p.2.val ∧
        ∃ rF : Fˣ, (rF : F) = (r : F) ∧ frequencyEquivalent F S x (p.1.val * rF ^ 6))
    (hq : ∃ r : S.integer F, r ≠ 0 ∧ Ideal.span {r} = q.2.val ∧
        ∃ rF : Fˣ, (rF : F) = (r : F) ∧ frequencyEquivalent F S x (q.1.val * rF ^ 6)) : p = q := by
  obtain ⟨r, hr, hrJ, rF, hrF, heqr⟩ := hp
  obtain ⟨s, hs, hsJ, sF, hsF, heqs⟩ := hq
  obtain ⟨a, haS, ha⟩ := heqr
  obtain ⟨b, hbS, hb⟩ := heqs
  change a ^ 6 = x / (p.1.val * rF ^ 6) at ha
  change b ^ 6 = x / (q.1.val * sF ^ 6) at hb
  have heq := ratio_sixth Fˣ p.1.val q.1.val x rF sF a b ha.symm hb.symm
  have huv : p.1 = q.1 := frequency_representatives_power_injective F S U p.1 q.1
    ⟨b * sF / (a * rF), heq⟩
  have hy6 : (b * sF / (a * rF)) ^ 6 = 1 := by
    rw [← heq, huv]
    simp
  have hyS := unit_of_sixth S (b * sF / (a * rF)) (hy6.symm ▸ (S.unit F).one_mem)
  have hsr : sF / rF ∈ S.unit F := by
    have hh : sF / rF = (b * sF / (a * rF)) * a / b := by
      symm
      calc
        (b * sF / (a * rF)) * a / b = (sF / rF) * (a * a⁻¹) * (b * b⁻¹) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ac_rfl
        _ = sF / rF := by simp
    rw [hh]
    exact (S.unit F).div_mem ((S.unit F).mul_mem hyS haS) hbS
  let t : (S.integer F)ˣ := Set.unitEquivUnitsInteger S F ⟨sF / rF, hsr⟩
  have ht : (t : S.integer F) * r = s := by
    apply Subtype.ext
    change ((sF / rF : Fˣ) : F) * (r : F) = (s : F)
    rw [Units.val_div_eq_div_val, ← hrF, ← hsF]
    exact div_mul_cancel₀ _ rF.ne_zero
  have hJ : p.2 = q.2 := by
    apply Subtype.ext
    rw [← hrJ, ← hsJ, ← ht]
    exact (Ideal.span_singleton_mul_left_unit t.isUnit r).symm
  exact Prod.ext huv hJ

noncomputable section
variable {F : Type} [Field F] [NumberField F]
variable (S : Set (HeightOneSpectrum (𝓞 F))) [IsPrincipalIdealRing (S.integer F)]

 def frequencyExteriorPrime (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) : Ideal (S.integer F) where
  carrier := {a | v.valuation F (a : F) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change v.valuation F ((a + b : S.integer F) : F) < 1
    change v.valuation F ((a : F) + (b : F)) < 1
    exact lt_of_le_of_lt (ValuationClass.map_add_le_max _ _ _) (max_lt ha hb)
  smul_mem' := by
    intro a b hb
    change v.valuation F ((a * b : S.integer F) : F) < 1
    change v.valuation F ((a : F) * (b : F)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (a.property v hv) zero_le) (by simpa using hb)

private theorem frequency_exists_exterior_generator (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    ∃ p : S.integer F, p ≠ 0 ∧
      v.valuation F (p : F) = WithZero.exp (-1 : ℤ) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S → w ≠ v →
        w.valuation F (p : F) = 1 := by
  let P := frequencyExteriorPrime S v hv
  let p := Submodule.IsPrincipal.generator P
  have hP : Ideal.span {p} = P := Submodule.IsPrincipal.span_singleton_generator P
  have hpP : p ∈ P := by rw [← hP]; exact Ideal.subset_span (by simp)
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  let πR : S.integer F := ⟨(π : F), fun w _ => w.valuation_le_one π⟩
  have hvπ : v.valuation F (πR : F) = WithZero.exp (-1 : ℤ) := by
    simpa [πR, HeightOneSpectrum.valuation_of_algebraMap] using hπ
  have hπP : πR ∈ P := by
    change v.valuation F (πR : F) < 1
    rw [hvπ]
    simp
  have hdvd : p ∣ πR := by
    rw [← Ideal.mem_span_singleton, hP]
    exact hπP
  have hp0 : p ≠ 0 := by
    intro h
    have : πR = 0 := zero_dvd_iff.mp (h ▸ hdvd)
    have hh := congrArg (fun a : S.integer F => v.valuation F (a : F)) this
    simp [hvπ] at hh
  have hval : v.valuation F (p : F) = WithZero.exp (-1 : ℤ) := by
    have hlt : v.valuation F (p : F) < 1 := hpP
    obtain ⟨a, ha⟩ := hdvd
    have hh := congrArg (fun z : S.integer F => v.valuation F (z : F)) ha
    simp only [map_mul, Subalgebra.coe_mul] at hh
    have ha1 := Set.integer_valuation_le_one S F a hv
    have hpne : v.valuation F (p : F) ≠ 0 :=
      (map_ne_zero (v.valuation F)).mpr (by exact_mod_cast hp0)
    have hle : WithZero.exp (-1 : ℤ) ≤ v.valuation F (p : F) := by
      rw [← hvπ, hh]
      exact mul_le_of_le_one_right zero_le ha1
    apply le_antisymm ?_ hle
    rw [← WithZero.exp_log hpne, WithZero.exp_le_exp]
    have hz : WithZero.log (v.valuation F (p : F)) < 0 := by
      exact (WithZero.log_lt_iff_lt_exp hpne).mpr (by simpa using hlt)
    omega
  refine ⟨p, hp0, hval, ?_⟩
  intro w hw hwv
  have hvw : ¬ v.asIdeal ≤ w.asIdeal := by
    intro h
    exact hwv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h).symm)
  obtain ⟨a, hav, haw⟩ := SetLike.not_le_iff_exists.mp hvw
  let aR : S.integer F := ⟨(a : F), fun z _ => z.valuation_le_one a⟩
  have haP : aR ∈ P := by
    change v.valuation F (a : F) < 1
    exact (v.valuation_lt_one_iff_mem a).mpr hav
  have hpa : p ∣ aR := by rw [← Ideal.mem_span_singleton, hP]; exact haP
  obtain ⟨b, hb⟩ := hpa
  have ha1 : w.valuation F (aR : F) = 1 := by
    exact w.valuation_eq_one_iff_notMem.mpr haw
  have hh := congrArg (fun z : S.integer F => w.valuation F (z : F)) hb
  simp only [map_mul, Subalgebra.coe_mul, ha1] at hh
  have hb1 := Set.integer_valuation_le_one S F b hw
  have hp1 := Set.integer_valuation_le_one S F p hw
  have : 1 ≤ w.valuation F (p : F) := by
    rw [hh]
    exact mul_le_of_le_one_right zero_le hb1
  exact le_antisymm hp1 this

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem frequency_sixth_free_decomposition (x : S.integer F) (hx : x ≠ 0) :
    ∃ y r : S.integer F, y ≠ 0 ∧ r ≠ 0 ∧ x = y * r ^ 6 ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        ∃ e : Fin 6, v.valuation F (y : F) = WithZero.exp (-(e.val : ℤ)) := by
  classical
  induction x using (wellFounded_dvdNotUnit (α := S.integer F)).induction with
  | h x ih =>
    by_cases hfree : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        ∃ e : Fin 6, v.valuation F (x : F) = WithZero.exp (-(e.val : ℤ))
    · exact ⟨x, 1, hx, one_ne_zero, by simp, hfree⟩
    · push_neg at hfree
      obtain ⟨v, hv, hbad⟩ := hfree
      obtain ⟨p, hp0, hpv, hpw⟩ := frequency_exists_exterior_generator S v hv
      have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
      have hpF : (p : F) ≠ 0 := by exact_mod_cast hp0
      have hvalne : v.valuation F (x : F) ≠ 0 := (map_ne_zero _).mpr hxF
      have hlog : WithZero.log (v.valuation F (x : F)) ≤ -6 := by
        have hle : WithZero.log (v.valuation F (x : F)) ≤ 0 :=
          (WithZero.log_le_iff_le_exp hvalne).mpr (by simpa using x.property v hv)
        by_contra hh
        have hn : 0 ≤ -WithZero.log (v.valuation F (x : F)) ∧
            -WithZero.log (v.valuation F (x : F)) < 6 := by omega
        let e : Fin 6 := ⟨(-WithZero.log (v.valuation F (x : F))).toNat, by omega⟩
        apply hbad e
        rw [← WithZero.exp_log hvalne]
        congr 1
        dsimp [e]
        omega
      have hqint : (x : F) / (p : F) ^ 6 ∈ S.integer F := by
        intro w hw
        rw [map_div₀, map_pow]
        by_cases hwv : w = v
        · subst w
          rw [hpv, ← WithZero.exp_log hvalne, ← WithZero.exp_nsmul,
            ← WithZero.exp_sub]
          simp only [nsmul_eq_mul]
          rw [WithZero.exp_le_one_iff]
          omega
        · rw [hpw w hw hwv]
          simpa using x.property w hw
      let q : S.integer F := ⟨(x : F) / (p : F) ^ 6, hqint⟩
      have hq0 : q ≠ 0 := by
        intro hh
        have := congrArg (fun a : S.integer F => (a : F)) hh
        exact (div_ne_zero hxF (pow_ne_zero _ hpF)) this
      have hxq : x = q * p ^ 6 := by
        apply Subtype.ext
        exact (div_mul_cancel₀ (x : F) (pow_ne_zero 6 hpF)).symm
      have hpnu : ¬ IsUnit (p ^ 6) := by
        intro hu
        have hpu : IsUnit p := (isUnit_pow_iff (by omega)).mp hu
        obtain ⟨pu, hpu⟩ := hpu
        have hone : v.valuation F (pu : F) = 1 := by
          have ha := (pu.val).property v hv
          have hb := (pu.inv).property v hv
          have heq : v.valuation F (pu : F) * v.valuation F (pu.inv : F) = 1 := by
            rw [← map_mul]
            change v.valuation F ((pu.val * pu.inv : S.integer F) : F) = 1
            rw [pu.val_inv]
            exact map_one _
          exact eq_one_of_one_le_mul_left ha hb heq.ge
        rw [hpu, hpv] at hone
        simpa using hone
      obtain ⟨y, r, hy0, hr0, hqy, hy⟩ := ih q ⟨hq0, p ^ 6, hpnu, hxq⟩ hq0
      refine ⟨y, r * p, hy0, mul_ne_zero hr0 hp0, ?_, hy⟩
      rw [hxq, hqy, mul_pow, mul_assoc]
private theorem frequency_presentation_exists
    (U : FrequencyRepresentatives F S) (x : Fˣ)
    (hx : (x : F) ∈ S.integer F) :
    ∃ p : U.carrier × {J : Ideal (S.integer F) // J ≠ ⊥},
      ∃ r : S.integer F, r ≠ 0 ∧ Ideal.span {r} = p.2.val ∧
        ∃ rF : Fˣ, (rF : F) = (r : F) ∧
          frequencyEquivalent F S x (p.1.val * rF ^ (6 : ℕ)) := by
  let xR : S.integer F := ⟨(x : F), hx⟩
  have hxR : xR ≠ 0 := by
    intro h
    have hh := congrArg (fun a : S.integer F => (a : F)) h
    exact x.ne_zero (by simpa [xR] using hh)
  obtain ⟨y, r, hy0, hr0, hxy, hy⟩ := frequency_sixth_free_decomposition S xR hxR
  let yF : Fˣ := Units.mk0 (y : F) (by exact_mod_cast hy0)
  let rF : Fˣ := Units.mk0 (r : F) (by exact_mod_cast hr0)
  have hyF : sixthPowerFreeFrequency F S yF := by
    refine ⟨y.property, ?_⟩
    intro v hv
    simpa [yF] using hy v hv
  obtain ⟨u, hu, _⟩ := U.represents yF hyF
  obtain ⟨a, haS, ha⟩ := hu
  have hxyF : x = yF * rF ^ 6 := by
    apply Units.ext
    have hh := congrArg (fun a : S.integer F => (a : F)) hxy
    simpa [xR, yF, rF] using hh
  let J : Ideal (S.integer F) := Ideal.span {r}
  have hJ : J ≠ ⊥ := by
    intro hh
    have hr : r ∈ (⊥ : Ideal (S.integer F)) := by
      rw [← hh]
      exact Ideal.subset_span (by simp)
    exact hr0 (by simpa using hr)
  refine ⟨⟨u, ⟨J, hJ⟩⟩, r, hr0, rfl, rF, by simp [rF], ?_⟩
  change x / (u.val * rF ^ 6) ∈ (S.unit F).map (powMonoidHom 6)
  refine ⟨a, haS, ?_⟩
  rw [ha, hxyF]
  simp only [div_eq_mul_inv, mul_inv_rev]
  symm
  calc
    yF * rF ^ 6 * ((rF ^ 6)⁻¹ * u.val⁻¹) =
        (yF * u.val⁻¹) * (rF ^ 6 * (rF ^ 6)⁻¹) := by ac_rfl
    _ = yF * u.val⁻¹ := by simp

end

theorem frequency_unique_presentation
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    [IsPrincipalIdealRing (S.integer F)]
    (U : FrequencyRepresentatives F S) (x : Fˣ)
    (hx : (x : F) ∈ S.integer F) :
    ∃! p : U.carrier × {J : Ideal (S.integer F) // J ≠ ⊥},
      ∃ r : S.integer F, r ≠ 0 ∧ Ideal.span {r} = p.2.val ∧
        ∃ rF : Fˣ, (rF : F) = (r : F) ∧
          frequencyEquivalent F S x (p.1.val * rF ^ (6 : ℕ)) := by
  have hexists : ∃ p : U.carrier × {J : Ideal (S.integer F) // J ≠ ⊥},
      ∃ r : S.integer F, r ≠ 0 ∧ Ideal.span {r} = p.2.val ∧
        ∃ rF : Fˣ, (rF : F) = (r : F) ∧
          frequencyEquivalent F S x (p.1.val * rF ^ (6 : ℕ)) := by
    exact frequency_presentation_exists S U x hx
  obtain ⟨p, hp⟩ := hexists
  refine ⟨p, hp, ?_⟩
  intro q hq
  exact frequency_presentation_unique F S U x q p hq hp

structure PrimitiveFrequencyCharacter (F : Type) [Field F] [NumberField F] where
  conductor : Ideal (𝓞 F)
  conductor_ne_zero : conductor ≠ ⊥
  character : RayClassCharacter F conductor
  primitive : character.IsPrimitive

def samePrimitiveFrequencyCharacter (F : Type) [Field F] [NumberField F]
    (χ ψ : PrimitiveFrequencyCharacter F) : Prop :=
  ∀ n : Ideal (𝓞 F), χ.character n = ψ.character n

def IsKummerFrequencyCharacter (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (ι : F →+* ℂ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (u : Fˣ) (χ : PrimitiveFrequencyCharacter F) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F (u : F) = 1 →
    v.asIdeal ⊔ χ.conductor = ⊤ ∧
      ∃ j : Fin 6,
        v.valuation F ((u : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
          (ζ12 ^ (2 : ℕ)) ^ j.val) < 1 ∧
        χ.character v.asIdeal = ι ((ζ12 ^ (2 : ℕ)) ^ j.val)

structure KummerFrequencyFamily (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (ι : F →+* ℂ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (U : FrequencyRepresentatives F S) where
  numerator : U.carrier → PrimitiveFrequencyCharacter F
  kummer : ∀ u : U.carrier,
    IsKummerFrequencyCharacter F ζ12 ι S u.val (numerator u)

theorem kummer_frequency_family_exists
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (U : FrequencyRepresentatives F S) :
    Nonempty (KummerFrequencyFamily F ζ12 ι S U) := by
  classical
  let hc := primitive12_totallyComplex F ζ12 hζ12
  have hex : ∀ u : U.carrier, ∃ χ : PrimitiveFrequencyCharacter F,
      IsKummerFrequencyCharacter F ζ12 ι S u.val χ := by
    intro u
    obtain ⟨m, hm, ρ, χ, hp, _, _, hχ, _⟩ := PrimitiveRay.primitiveRay_exists hc
      (PrimitiveRay.arithmeticSexticArtinCharacter ζ12 hζ12 ι u.val)
      ⟨6, by norm_num, PrimitiveRay.arithmeticSexticArtinCharacter_pow_six ζ12 hζ12 ι u.val⟩
    refine ⟨⟨m, hm, χ, hp⟩, ?_⟩
    intro v hv hu
    have h6 : (Ideal.absNorm v.asIdeal).Coprime 6 := by
      by_contra h
      exact hv (hSix v h)
    have hn := PrimitiveRay.arithmeticSextic_primitiveRay_support ζ12 hζ12 ι u.val
      hc m hm χ hp hχ v h6 hu
    have hcop : v.asIdeal ⊔ m = ⊤ := by
      exact v.isMaximal.out.2 _
        (lt_of_le_of_ne le_sup_left (fun h => hn (h ▸ le_sup_right)))
    refine ⟨hcop, ?_⟩
    obtain ⟨j, hj, he⟩ := PrimitiveRay.arithmeticSexticArtinCharacter_prime
      ζ12 hζ12 ι u.val v h6 hu
    refine ⟨j, hj, ?_⟩
    have hv' : v ∉ (RayClassBridge.narrowIdealModulus F m hm).finitePart.support := by
      simpa only [← Finset.mem_coe, RayClassBridge.narrowIdealModulus_support,
        Set.mem_setOf_eq] using hn
    rw [← RayClassBridge.ideleClassCharacter_finitePrimeIdele F hc m hm χ v hv', hχ]
    exact he
  exact ⟨⟨fun u => (hex u).choose, fun u => (hex u).choose_spec⟩⟩

def IsPrimitiveFrequencyTwist (F : Type) [Field F] [NumberField F]
    (η χ ψ : PrimitiveFrequencyCharacter F) : Prop :=
  ∀ n : Ideal (𝓞 F), n ≠ ⊥ →
    n ⊔ (η.conductor * χ.conductor * ψ.conductor) = ⊤ →
      ψ.character n = η.character n * (starRingEnd ℂ) (χ.character n)

structure TwistedFrequencyFamily (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (ι : F →+* ℂ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (U : FrequencyRepresentatives F S)
    (K : KummerFrequencyFamily F ζ12 ι S U) (η : PrimitiveFrequencyCharacter F) where
  denominator : U.carrier → PrimitiveFrequencyCharacter F
  induces : ∀ u : U.carrier,
    IsPrimitiveFrequencyTwist F η (K.numerator u) (denominator u)

theorem twisted_frequency_family_exists
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
    (η : PrimitiveFrequencyCharacter F) :
    Nonempty (TwistedFrequencyFamily F ζ12 ι S U K η) := by
  classical
  let hc := primitive12_totallyComplex F ζ12 hζ12
  let lift (χ : PrimitiveFrequencyCharacter F) : IdeleClassGroup F →ₜ* ℂˣ :=
    ⟨RayClassBridge.ideleClassCharacter F hc χ.conductor χ.conductor_ne_zero χ.character,
      RayClassBridge.ideleClassCharacter_continuous F hc χ.conductor
        χ.conductor_ne_zero χ.character⟩
  let exponent (χ : PrimitiveFrequencyCharacter F) : ℕ :=
    Nat.card (ClassFieldTheory.RayClassGroup
      (RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero))
  have hexpos (χ : PrimitiveFrequencyCharacter F) : 0 < exponent χ :=
    RayClassBridge.ideleClassCharacter_exponent_pos F χ.conductor χ.conductor_ne_zero
  have hexpow (χ : PrimitiveFrequencyCharacter F) (c : IdeleClassGroup F) :
      lift χ c ^ exponent χ = 1 :=
    RayClassBridge.ideleClassCharacter_pow_card F hc χ.conductor χ.conductor_ne_zero
      χ.character c
  have hex : ∀ u : U.carrier, ∃ ψ : PrimitiveFrequencyCharacter F,
      IsPrimitiveFrequencyTwist F η (K.numerator u) ψ := by
    intro u
    let χ := K.numerator u
    let Φ : IdeleClassGroup F →ₜ* ℂˣ := lift η * (lift χ)⁻¹
    have hpow : ∀ c : IdeleClassGroup F,
        Φ c ^ (exponent η * exponent χ) = 1 := by
      intro c
      change (lift η c * (lift χ c)⁻¹) ^ (exponent η * exponent χ) = 1
      rw [mul_pow, pow_mul, hexpow, one_pow, inv_pow,
        Nat.mul_comm, pow_mul, hexpow, one_pow, inv_one, one_mul]
    obtain ⟨m, hm, ρ, ψ, hp, _, _, hψ, _⟩ := PrimitiveRay.primitiveRay_exists hc Φ
      ⟨exponent η * exponent χ, Nat.mul_pos (hexpos η) (hexpos χ), hpow⟩
    refine ⟨⟨m, hm, ψ, hp⟩, ?_⟩
    intro I hI hcop
    have hηcop : I ⊔ η.conductor = ⊤ := by
      apply top_le_iff.mp
      rw [← hcop]
      exact sup_le_sup_left (le_trans Ideal.mul_le_left Ideal.mul_le_left) I
    have hχcop : I ⊔ χ.conductor = ⊤ := by
      apply top_le_iff.mp
      rw [← hcop]
      exact sup_le_sup_left (le_trans Ideal.mul_le_left Ideal.mul_le_right) I
    have hψcop : I ⊔ m = ⊤ := by
      apply top_le_iff.mp
      rw [← hcop]
      exact sup_le_sup_left Ideal.mul_le_right I
    let c : IdeleClassGroup F := QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
      (RayClassBridge.idealIdele F I hI)
    have eη : (lift η c : ℂ) = η.character I :=
      RayClassBridge.ideleClassCharacter_idealIdele F hc η.conductor η.conductor_ne_zero
        η.character I hI hηcop
    have eχ : (lift χ c : ℂ) = χ.character I :=
      RayClassBridge.ideleClassCharacter_idealIdele F hc χ.conductor χ.conductor_ne_zero
        χ.character I hI hχcop
    have en : ‖(lift χ c : ℂ)‖ = 1 :=
      RayClassBridge.ideleClassCharacter_norm F hc χ.conductor χ.conductor_ne_zero
        χ.character c
    rw [← RayClassBridge.ideleClassCharacter_idealIdele F hc m hm ψ I hI hψcop]
    change (RayClassBridge.ideleClassCharacter F hc m hm ψ c : ℂ) = _
    rw [hψ]
    change ((lift η c * (lift χ c)⁻¹ : ℂˣ) : ℂ) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Complex.inv_eq_conj en, eη, eχ]
  exact ⟨⟨fun u => (hex u).choose, fun u => (hex u).choose_spec⟩⟩

private theorem frequency_ratio_residue
    {F : Type} [Field F] [NumberField F]
    (ζ12 : F) (ι : F →+* ℂ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (u w : Fˣ) (χ ψ : PrimitiveFrequencyCharacter F)
    (hχ : IsKummerFrequencyCharacter F ζ12 ι S u χ)
    (hψ : IsKummerFrequencyCharacter F ζ12 ι S w ψ)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
    (hu : v.valuation F (u : F) = 1) (hw : v.valuation F (w : F) = 1)
    (heq : χ.character v.asIdeal = ψ.character v.asIdeal) :
    v.valuation F (((u / w : Fˣ) : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - 1) < 1 := by
  obtain ⟨_, i, hi, hci⟩ := hχ v hv hu
  obtain ⟨_, j, hj, hcj⟩ := hψ v hv hw
  have hij : (ζ12 ^ 2) ^ i.val = (ζ12 ^ 2) ^ j.val := by
    apply ι.injective
    exact hci.symm.trans (heq.trans hcj)
  rw [← hij] at hj
  have hd : v.valuation F ((u : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
      (w : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6)) < 1 := by
    convert (v.valuation F).map_sub_lt hi hj using 1
    congr 1
    ring
  have hn : (w : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) ≠ 0 := pow_ne_zero _ w.ne_zero
  have he : (((u / w : Fˣ) : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - 1) =
      ((u : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) -
        (w : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6)) /
          (w : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) := by
    simp only [Units.val_div_eq_div_val, div_pow]
    rw [sub_div, div_self hn]
  rw [he, map_div₀, map_pow, hw, one_pow, div_one]
  exact hd

private theorem frequency_injective_of_cofinite_prime_equality
    {F : Type} [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
    (u w : U.carrier)
    (heq : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      (K.numerator u).character v.asIdeal = (K.numerator w).character v.asIdeal) : u = w := by
  have hmu : (primitiveRoots 6 F).Nonempty :=
    ⟨ζ12 ^ 2, (mem_primitiveRoots (by norm_num : 0 < 6)).mpr
      (IsPrimitiveRoot.pow (by norm_num : 0 < 12) hζ12 (by norm_num : 12 = 2 * 6))⟩
  have hs : ∀ᶠ v in Filter.cofinite, v ∉ S := Filter.eventually_cofinite.mpr (by simpa using hS)
  have hr : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F (((u.val / w.val : Fˣ) : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - 1) < 1 := by
    filter_upwards [hs, FrequencyDetection.valuation_unit_cofinite u.val,
      FrequencyDetection.valuation_unit_cofinite w.val, heq] with v hv hu hw he
    exact frequency_ratio_residue ζ12 ι S u.val w.val (K.numerator u) (K.numerator w)
      (K.kummer u) (K.kummer w) v hv hu hw he
  obtain ⟨x, hx⟩ := FrequencyDetection.global_power_of_cofinite_residue (6 : ℕ+) hmu
    (u.val / w.val) hr
  exact frequency_representatives_power_injective F S U u w ⟨x, hx.symm⟩

private theorem frequency_coprime_cofinite
    {F : Type} [Field F] [NumberField F] (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.asIdeal ⊔ m = ⊤ := by
  apply Filter.eventually_cofinite.mpr
  apply (Ideal.finite_factors hm).subset
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  apply Ideal.dvd_iff_le.mpr
  have hvmax : v.asIdeal.IsMaximal := v.isMaximal
  exact (hvmax.eq_of_le hv (show v.asIdeal ≤ v.asIdeal ⊔ m from le_sup_left)).symm ▸
    (show m ≤ v.asIdeal ⊔ m from le_sup_right)

theorem twisted_frequency_character_injective
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
    (η : PrimitiveFrequencyCharacter F) (T : TwistedFrequencyFamily F ζ12 ι S U K η)
    (u v : U.carrier)
    (hψ : samePrimitiveFrequencyCharacter F (T.denominator u) (T.denominator v)) :
    u = v := by
  apply frequency_injective_of_cofinite_prime_equality ζ12 hζ12 ι S hS U K u v
  filter_upwards [frequency_coprime_cofinite η.conductor η.conductor_ne_zero,
    frequency_coprime_cofinite (K.numerator u).conductor (K.numerator u).conductor_ne_zero,
    frequency_coprime_cofinite (K.numerator v).conductor (K.numerator v).conductor_ne_zero,
    frequency_coprime_cofinite (T.denominator u).conductor (T.denominator u).conductor_ne_zero,
    frequency_coprime_cofinite (T.denominator v).conductor (T.denominator v).conductor_ne_zero]
    with w hη hKu hKv hTu hTv
  have hm₁ : w.asIdeal ⊔ (η.conductor * (K.numerator u).conductor *
      (T.denominator u).conductor) = ⊤ := by
    rw [mul_assoc, Ideal.sup_mul_eq_of_coprime_left hη,
      Ideal.sup_mul_eq_of_coprime_left hKu, hTu]
  have hm₂ : w.asIdeal ⊔ (η.conductor * (K.numerator v).conductor *
      (T.denominator v).conductor) = ⊤ := by
    rw [mul_assoc, Ideal.sup_mul_eq_of_coprime_left hη,
      Ideal.sup_mul_eq_of_coprime_left hKv, hTv]
  have hη0 : η.character w.asIdeal ≠ 0 := by
    intro hz
    rcases (η.character.eq_zero_iff' w.asIdeal).mp hz with hz | hz
    · exact w.ne_bot hz
    · exact hz hη
  have heq : (starRingEnd ℂ) ((K.numerator u).character w.asIdeal) =
      (starRingEnd ℂ) ((K.numerator v).character w.asIdeal) := by
    apply mul_left_cancel₀ hη0
    exact (T.induces u w.asIdeal w.ne_bot hm₁).symm.trans
      ((hψ w.asIdeal).trans (T.induces v w.asIdeal w.ne_bot hm₂))
  simpa using congrArg (starRingEnd ℂ) heq

theorem twisted_frequency_at_most_one_principal
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
    (η : PrimitiveFrequencyCharacter F) (T : TwistedFrequencyFamily F ζ12 ι S U K η)
    (u v : U.carrier) (hu : (T.denominator u).character.IsPrincipal)
    (hv : (T.denominator v).character.IsPrincipal) : u = v := by
  have htop : ∀ (χ : PrimitiveFrequencyCharacter F),
      χ.character.IsPrincipal → χ.conductor = ⊤ := by
    intro χ hχ
    by_contra h
    obtain ⟨α, hα, _, _, hprime, hne⟩ :=
      χ.primitive ⊤ (lt_top_iff_ne_top.mpr h)
    exact hne (hχ _ (by simpa using hα) hprime)
  have huc := htop (T.denominator u) hu
  have hvc := htop (T.denominator v) hv
  apply twisted_frequency_character_injective F ζ12 hζ12 ι S hS hSix U K η T u v
  intro n
  by_cases hn : n = ⊥
  · subst n
    have h0u := ((T.denominator u).character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    have h0v := ((T.denominator v).character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    exact h0u.trans h0v.symm
  · exact (hu n hn (by simp [huc])).trans (hv n hn (by simp [hvc])).symm

end DedekindZetaZeroFree.Detector

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ExteriorIdealAndRepresentativeCounting
section







section

namespace DedekindZetaZeroFree.ProbeExteriorPrincipalIdealFibers

theorem finite_preimage_card_bound {ι κ : Type*} (f : ι → κ) (M : ℕ)
    (hf : ∀ b : κ, {i : ι | f i = b}.Finite ∧ Nat.card {i : ι // f i = b} ≤ M)
    (B : Set κ) (hB : B.Finite) :
    {i : ι | f i ∈ B}.Finite ∧
      Nat.card {i : ι // f i ∈ B} ≤ M * Nat.card B := by
  classical
  have hEq : {i : ι | f i ∈ B} = ⋃ b ∈ B, {i : ι | f i = b} := by
    ext i
    simp
  have hfin : {i : ι | f i ∈ B}.Finite := by
    rw [hEq]
    exact hB.biUnion fun b _ => (hf b).1
  refine ⟨hfin, ?_⟩
  have hcard : Nat.card {i : ι // f i ∈ B} = ({i : ι | f i ∈ B} : Set ι).ncard :=
    Nat.card_coe_set_eq {i : ι | f i ∈ B}
  rw [hcard, hEq]
  have h1 : (⋃ b ∈ B, {i : ι | f i = b}).ncard ≤
      ∑ b ∈ hB.toFinset, ({i : ι | f i = b} : Set ι).ncard := by
    simpa [hB.coe_toFinset] using
      Finset.set_ncard_biUnion_le hB.toFinset (fun b => {i : ι | f i = b})
  have hb : ∀ b ∈ hB.toFinset, ({i : ι | f i = b} : Set ι).ncard ≤ M := by
    intro b _
    exact (hf b).2
  have h2 : ∑ b ∈ hB.toFinset, ({i : ι | f i = b} : Set ι).ncard ≤
      ∑ _b ∈ hB.toFinset, M :=
    Finset.sum_le_sum hb
  have h3 : ∑ _b ∈ hB.toFinset, M = M * Nat.card B := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card B hB, Nat.mul_comm]
  exact h1.trans (h2.trans h3.le)

end DedekindZetaZeroFree.ProbeExteriorPrincipalIdealFibers

end

section

noncomputable section
open scoped NumberField Classical WithZero NNReal
open IsDedekindDomain

namespace DedekindZetaZeroFree.ProbeExteriorPrincipalIdealFibers

variable (F : Type) [Field F] [NumberField F]

def exteriorPrincipalIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) (x : Fˣ) :
    Ideal (𝓞 F) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v ∈ S then (⊤ : Ideal (𝓞 F))
    else v.asIdeal ^ (-WithZero.log (v.valuation F (x : F))).toNat

private theorem localNorm (S : Finset (HeightOneSpectrum (𝓞 F))) (x : Fˣ)
    (hx : (x : F) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    idealNorm (v.asIdeal ^ (-WithZero.log (v.valuation F (x : F))).toNat) =
      (NumberField.FinitePlace.mk v (x : F))⁻¹ := by
  have h0 := (v.valuation F).ne_zero_iff.mpr x.ne_zero
  have hl : WithZero.log (v.valuation F (x : F)) ≤ 0 := by
    simpa using (WithZero.log_le_log h0 (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0)).mpr (hx v hv)
  have hn : ((-WithZero.log (v.valuation F (x : F))).toNat : ℤ) =
      -WithZero.log (v.valuation F (x : F)) := Int.toNat_of_nonneg (neg_nonneg.mpr hl)
  rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ h0]
  simp only [idealNorm, map_pow, Nat.cast_pow, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [← zpow_natCast, hn, zpow_neg]

private theorem finiteAbv (x : Fˣ) :
    (fun v : HeightOneSpectrum (𝓞 F) => NumberField.FinitePlace.mk v (x : F)).HasFiniteMulSupport := by
  exact (NumberField.FinitePlace.hasFiniteMulSupport x.ne_zero).comp_of_injective
    NumberField.FinitePlace.equivHeightOneSpectrum.symm.injective

theorem exteriorPrincipalIdeal_norm (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : Fˣ) (hx : (x : F) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).integer F) :
    exteriorPrincipalIdeal F S x ≠ ⊥ ∧
      idealNorm (exteriorPrincipalIdeal F S x) =
        (∏ v : NumberField.InfinitePlace F, v (x : F) ^ v.mult) *
          ∏ v ∈ S, NumberField.FinitePlace.mk v (x : F) := by
  let a := fun v : HeightOneSpectrum (𝓞 F) => NumberField.FinitePlace.mk v (x : F)
  let f := fun v : HeightOneSpectrum (𝓞 F) =>
    if v ∈ S then (⊤ : Ideal (𝓞 F))
    else v.asIdeal ^ (-WithZero.log (v.valuation F (x : F))).toNat
  let e := fun v : HeightOneSpectrum (𝓞 F) => if v ∈ S then (1 : ℝ) else a v
  let s := fun v : HeightOneSpectrum (𝓞 F) => if v ∈ S then a v else (1 : ℝ)
  have ha : a.HasFiniteMulSupport := finiteAbv F x
  have hlocal (v : HeightOneSpectrum (𝓞 F)) : idealNorm (f v) = (e v)⁻¹ := by
    by_cases hv : v ∈ S
    · simp [f, e, hv, idealNorm]
    · simpa [f, e, a, hv] using localNorm F S x hx v hv
  have hf : f.HasFiniteMulSupport := by
    apply ha.subset
    intro v hv
    change a v ≠ 1
    intro hav
    have hn : idealNorm (f v) = 1 := by
      rw [hlocal]
      simp [e, hav]
    have hn' : Ideal.absNorm (f v) = 1 := by
      unfold idealNorm at hn
      exact_mod_cast hn
    have ht : f v = ⊤ := Ideal.absNorm_eq_one_iff.mp hn'
    exact hv (by simpa using ht)
  have he : e.HasFiniteMulSupport := by
    apply ha.subset
    intro v hv
    by_cases h : v ∈ S <;> simp_all [e, Function.mem_mulSupport]
  have hs : s.HasFiniteMulSupport := by
    apply S.finite_toSet.subset
    intro v hv
    by_contra h
    exact hv (by simp [s, show v ∉ S from h])
  constructor
  · change (∏ᶠ v, f v) ≠ ⊥
    apply finprod_ne_zero
    intro v
    by_cases hv : v ∈ S
    · simp [f, hv]
    · simpa [f, hv] using pow_ne_zero
        (-WithZero.log (v.valuation F (x : F))).toNat v.ne_bot
  · have hn : idealNorm (exteriorPrincipalIdeal F S x) = (∏ᶠ v, e v)⁻¹ := by
      change ((Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom)
        (∏ᶠ v, f v) = _
      rw [MonoidHom.map_finprod _ hf]
      simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe]
      change (∏ᶠ v, idealNorm (f v)) = _
      simp_rw [hlocal]
      exact finprod_inv_distrib e
    have hp : (∏ᶠ v, a v) = (∏ᶠ v, e v) * ∏ v ∈ S, a v := by
      calc
        (∏ᶠ v, a v) = ∏ᶠ v, e v * s v := by
          apply finprod_congr
          intro v
          by_cases hv : v ∈ S <;> simp [e, s, hv]
        _ = (∏ᶠ v, e v) * ∏ᶠ v, s v := finprod_mul_distrib he hs
        _ = _ := by
          congr 1
          rw [finprod_eq_prod_of_mulSupport_subset s]
          · apply Finset.prod_congr rfl
            intro v hv
            simp [s, hv]
          · intro v hv
            by_contra h
            exact hv (by simp [s, show v ∉ S from h])
    have hpf := NumberField.prod_abs_eq_one x.ne_zero
    rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm] at hpf
    change (∏ v : NumberField.InfinitePlace F, v (x : F) ^ v.mult) *
      (∏ᶠ v, a v) = 1 at hpf
    rw [hp] at hpf
    rw [hn]
    apply inv_eq_of_mul_eq_one_left
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hpf

end DedekindZetaZeroFree.ProbeExteriorPrincipalIdealFibers

end

end

section

noncomputable section
open scoped NumberField Classical nonZeroDivisors
open IsDedekindDomain

namespace DedekindZetaZeroFree.ProbeExteriorPrincipalIdealFibers

private theorem val_support (F : Type) [Field F] [NumberField F] (a : F) (ha : a ≠ 0) :
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.valuation F a) := by
  have hfin := (NumberField.FinitePlace.hasFiniteMulSupport ha).comp_of_injective
    (NumberField.FinitePlace.equivHeightOneSpectrum.symm.injective)
  apply hfin.subset
  intro v hv
  change NumberField.FinitePlace.mk v a ≠ 1
  rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding']
  intro h
  apply hv
  have h' : (WithZeroMulInt.toNNReal (e := (Ideal.absNorm v.asIdeal : NNReal))
      (ne_of_gt (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))))
      (v.valuation F a) = 1 := by exact_mod_cast h
  exact (WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))).mp h'

private theorem ideal_count (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x : Fˣ) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ S) :
    FractionalIdeal.count F v (exteriorPrincipalIdeal F S x : FractionalIdeal (𝓞 F)⁰ F) =
      ((-WithZero.log (v.valuation F (x : F))).toNat : ℤ) := by
  let e : HeightOneSpectrum (𝓞 F) → ℤ := fun w =>
    if w ∈ S then 0 else ((-WithZero.log (w.valuation F (x : F))).toNat : ℤ)
  have he : ∀ᶠ w in Filter.cofinite, e w = 0 := by
    have h := val_support F (x : F) x.ne_zero
    filter_upwards [Filter.eventually_cofinite.mpr h] with w hw
    have hw' : w.valuation F (x : F) = 1 := by
      simpa only [Function.mem_mulSupport, not_not] using hw
    simp [e, hw']
  have hcast : (exteriorPrincipalIdeal F S x : FractionalIdeal (𝓞 F)⁰ F) =
      ∏ᶠ w : HeightOneSpectrum (𝓞 F), (w.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ e w := by
    rw [exteriorPrincipalIdeal, FractionalIdeal.coeIdeal_finprod (𝓞 F)⁰ F le_rfl]
    apply finprod_congr
    intro w
    by_cases hw : w ∈ S
    · simp [e, hw]
    · simp only [e, if_neg hw, FractionalIdeal.coeIdeal_pow, zpow_natCast]
  rw [hcast, FractionalIdeal.count_finprod F v e he]
  simp [e, hv]

private theorem equal_ideal_unit (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (U : Detector.FrequencyRepresentatives F (S : Set (HeightOneSpectrum (𝓞 F))))
    (u w : U.carrier) (h : exteriorPrincipalIdeal F S u.val = exteriorPrincipalIdeal F S w.val) :
    u.val / w.val ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
  intro v hv
  obtain ⟨a, ha⟩ := (U.power_free u.val u.property).2 v hv
  obtain ⟨b, hb⟩ := (U.power_free w.val w.property).2 v hv
  have he := congrArg (fun I : Ideal (𝓞 F) =>
    FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) h
  rw [ideal_count F S u.val v hv, ideal_count F S w.val v hv, ha, hb] at he
  simp only [WithZero.log_exp, neg_neg, Int.toNat_natCast] at he
  rw [Units.val_div_eq_div_val, map_div₀, ha, hb]
  have hab : a.val = b.val := by exact_mod_cast he
  rw [hab, div_self WithZero.exp_ne_zero]

theorem representative_ideal_fibers (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ M : ℕ, ∀ U : Detector.FrequencyRepresentatives F (S : Set (HeightOneSpectrum (𝓞 F))),
      ∀ I : NonzeroIdeal F,
        {u : U.carrier | exteriorPrincipalIdeal F S u.val = I.val}.Finite ∧
        Nat.card {u : U.carrier // exteriorPrincipalIdeal F S u.val = I.val} ≤ M := by
  let H := SUnitGroup (K := F) S
  let P : Subgroup H := (powMonoidHom 6 : H →* H).range
  let Q := H ⧸ P
  haveI : Finite Q := KummerTheory.finite_sUnit_nthPowerQuotient S (6 : ℕ+)
  refine ⟨Nat.card Q, ?_⟩
  intro U I
  let B := {u : U.carrier // exteriorPrincipalIdeal F S u.val = I.val}
  by_cases hB : Nonempty B
  · let b : B := Classical.choice hB
    let r : B → H := fun u => ⟨u.val.val / b.val.val,
      equal_ideal_unit F S U u.val b.val (u.property.trans b.property.symm)⟩
    let f : B → Q := fun u => QuotientGroup.mk (r u)
    have hf : Function.Injective f := by
      intro u w huw
      have hp : r u / r w ∈ P := QuotientGroup.eq_iff_div_mem.mp huw
      obtain ⟨a, ha⟩ := hp
      apply Subtype.ext
      apply Detector.frequency_representatives_power_injective F (S : Set (HeightOneSpectrum (𝓞 F))) U
      refine ⟨a.val, ?_⟩
      have h := congrArg (fun z : H => z.val) ha
      change a.val ^ 6 = (u.val.val / b.val.val) / (w.val.val / b.val.val) at h
      simpa only [div_div_div_cancel_right] using h.symm
    haveI : Finite B := Finite.of_injective f hf
    refine ⟨?_, Nat.card_le_card_of_injective f hf⟩
    exact Set.finite_coe_iff.mp (show Finite B from inferInstance)
  · haveI : IsEmpty B := not_nonempty_iff.mp hB
    refine ⟨?_, ?_⟩
    · exact Set.finite_coe_iff.mp (show Finite B from inferInstance)
    · change Nat.card B ≤ Nat.card Q
      simp

end DedekindZetaZeroFree.ProbeExteriorPrincipalIdealFibers

end

end

section

noncomputable section
set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree.ProbeExteriorIdealCount

open scoped NumberField
open IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]

def elementNorm (S : Finset (HeightOneSpectrum (𝓞 F))) (x : Fˣ) : ℝ :=
  (∏ v : NumberField.InfinitePlace F, v (x : F) ^ v.mult) *
    ∏ v ∈ S, NumberField.FinitePlace.mk v (x : F)

theorem ideal_count_linear (cS : Ideal (𝓞 F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      {a : ExteriorIdeal cS | idealNorm a.val ≤ T}.Finite ∧
      (Nat.card {a : ExteriorIdeal cS // idealNorm a.val ≤ T} : ℝ) ≤ C * T := by
  classical
  unfold ExteriorIdeal
  obtain ⟨C, C', hC, _, hbound⟩ := ideal_counting_harmonic_bounds F
  refine ⟨C, hC.le, ?_⟩
  intro T hT
  let f : ExteriorIdeal cS → NonzeroIdeal F := fun a => ⟨a.val, a.property.1⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : NonzeroIdeal F => z.val) h)
  have hfinite : {a : ExteriorIdeal cS | idealNorm a.val ≤ T}.Finite :=
    (normBoundedIdeals_finite F T).preimage hf.injOn
  refine ⟨hfinite, ?_⟩
  change (Nat.card ↥{a : ExteriorIdeal cS | idealNorm a.val ≤ T} : ℝ) ≤ C * T
  rw [Nat.card_coe_set_eq]
  have hn := Set.ncard_le_ncard_of_injOn (s := {a : ExteriorIdeal cS | idealNorm a.val ≤ T})
    f (fun a ha => ha) hf.injOn
    (normBoundedIdeals_finite F T)
  have hb := (hbound Set.univ).1 T hT
  simp only [Set.univ_inter] at hb
  exact (Nat.cast_le.mpr hn).trans hb

theorem ideal_norm_summable (cS : Ideal (𝓞 F)) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun a : ExteriorIdeal cS => (idealNorm a.val) ^ (-σ)) := by
  let f : ExteriorIdeal cS → NonzeroIdeal F := fun a => ⟨a.val, a.property.1⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun z : NonzeroIdeal F => z.val) h)
  change Summable ((fun I : NonzeroIdeal F => idealNorm I.val ^ (-σ)) ∘ f)
  simpa only [Real.rpow_eq_pow] using
    (ideal_norm_rpow_summable F σ hσ).comp_injective hf

theorem ideal_count_annulus (cS : Ideal (𝓞 F))
    (c₀ c₁ : ℝ) (hc₀ : 0 < c₀) (hc : c₀ ≤ c₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      {a : ExteriorIdeal cS | c₀ * Y ≤ idealNorm a.val ∧ idealNorm a.val ≤ c₁ * Y}.Finite ∧
      (Nat.card {a : ExteriorIdeal cS //
        c₀ * Y ≤ idealNorm a.val ∧ idealNorm a.val ≤ c₁ * Y} : ℝ) ≤ C * Y := by
  classical
  unfold ExteriorIdeal
  obtain ⟨C, hC, hbound⟩ := ideal_count_linear F cS
  refine ⟨C * max c₁ 1, mul_nonneg hC (le_max_of_le_right zero_le_one), ?_⟩
  intro Y hY
  have hMY : 1 ≤ max c₁ 1 * Y := by
    nlinarith [le_max_right c₁ (1 : ℝ)]
  obtain ⟨hf, hb⟩ := hbound (max c₁ 1 * Y) hMY
  have hsub : {a : ExteriorIdeal cS | c₀ * Y ≤ idealNorm a.val ∧ idealNorm a.val ≤ c₁ * Y} ⊆
      {a : ExteriorIdeal cS | idealNorm a.val ≤ max c₁ 1 * Y} := by
    intro a ha
    exact ha.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  refine ⟨hf.subset hsub, ?_⟩
  change (Nat.card ↥{a : ExteriorIdeal cS | c₀ * Y ≤ idealNorm a.val ∧ idealNorm a.val ≤ c₁ * Y} : ℝ) ≤ _
  change (Nat.card ↥{a : ExteriorIdeal cS | idealNorm a.val ≤ max c₁ 1 * Y} : ℝ) ≤ _ at hb
  rw [Nat.card_coe_set_eq] at hb ⊢
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hf)).trans (by simpa [mul_assoc] using hb)

theorem representative_count_linear (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ U : Detector.FrequencyRepresentatives F (S : Set (HeightOneSpectrum (𝓞 F))),
      ∀ T : ℝ, 1 ≤ T →
        {u : U.carrier | elementNorm F S u.val ≤ T}.Finite ∧
        (Nat.card {u : U.carrier // elementNorm F S u.val ≤ T} : ℝ) ≤ C * T := by
  classical
  obtain ⟨M, hM⟩ := ProbeExteriorPrincipalIdealFibers.representative_ideal_fibers F S
  obtain ⟨K, K', hK, _, hcount⟩ := ideal_counting_harmonic_bounds F
  refine ⟨(M : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK.le, ?_⟩
  intro U T hT
  let f : U.carrier → NonzeroIdeal F := fun u =>
    ⟨ProbeExteriorPrincipalIdealFibers.exteriorPrincipalIdeal F S u.val,
      (ProbeExteriorPrincipalIdealFibers.exteriorPrincipalIdeal_norm F S u.val
        (U.power_free u.val u.property).1).1⟩
  have hnorm (u : U.carrier) : idealNorm (f u).val = elementNorm F S u.val :=
    (ProbeExteriorPrincipalIdealFibers.exteriorPrincipalIdeal_norm F S u.val
      (U.power_free u.val u.property).1).2
  have hf : ∀ I : NonzeroIdeal F,
      {u : U.carrier | f u = I}.Finite ∧ Nat.card {u : U.carrier // f u = I} ≤ M := by
    intro I
    have he : ∀ u : U.carrier, f u = I ↔
        ProbeExteriorPrincipalIdealFibers.exteriorPrincipalIdeal F S u.val = I.val := by
      intro u
      exact Subtype.ext_iff
    simpa only [he] using hM U I
  obtain ⟨hfinite, hcard⟩ := ProbeExteriorPrincipalIdealFibers.finite_preimage_card_bound
    f M hf (normBoundedIdeals F T) (normBoundedIdeals_finite F T)
  have he : ∀ u : U.carrier, f u ∈ normBoundedIdeals F T ↔ elementNorm F S u.val ≤ T := by
    intro u
    change idealNorm (f u).val ≤ T ↔ _
    rw [hnorm]
  simp only [he] at hfinite hcard
  refine ⟨hfinite, ?_⟩
  have hb : (Nat.card (normBoundedIdeals F T) : ℝ) ≤ K * T := by
    rw [Nat.card_coe_set_eq]
    simpa using (hcount Set.univ).1 T hT
  have hcast : (Nat.card {u : U.carrier // elementNorm F S u.val ≤ T} : ℝ) ≤
      (M : ℝ) * (Nat.card (normBoundedIdeals F T) : ℝ) := by
    exact_mod_cast hcard
  exact hcast.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg M))

end DedekindZetaZeroFree.ProbeExteriorIdealCount

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.SexticCharacterOrder
section






open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.Conductor
private theorem no_real (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : IsEmpty (F →+* ℝ) := by
  constructor
  intro φ
  have h : IsPrimitiveRoot (φ ζ) 12 := hζ.map_of_injective φ.injective
  have he : (φ ζ) ^ 12 = 1 := h.pow_eq_one
  have hs : (φ ζ) ^ 2 = 1 := by
    have he' : ((φ ζ)^2)^6 = 1^6 := by simpa [← pow_mul] using he
    exact (pow_left_inj₀ (sq_nonneg _) (by norm_num) (by norm_num : (6:ℕ) ≠ 0)).mp he'
  have hd := h.dvd_of_pow_eq_one 2 hs
  norm_num at hd

private theorem support_finite (F : Type) [Field F] [NumberField F] (u : Fˣ) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F (u : F) ≠ 1}.Finite := by
  apply ((HeightOneSpectrum.Support.finite (𝓞 F) (u : F)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) ((u : F)⁻¹))).subset
  intro v hv
  change 1 < v.valuation F (u : F) ∨ 1 < v.valuation F ((u : F)⁻¹)
  rcases lt_or_gt_of_ne hv with h | h
  · right
    rw [Valuation.map_inv]
    exact (one_lt_inv₀ (lt_of_le_of_ne bot_le (Ne.symm (by simpa using (Units.ne_zero (Units.map (v.valuation F).toMonoidWithZeroHom.toMonoidHom u)))))).mpr h
  · exact Or.inl h

private theorem prime_coprime (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (RayClassBridge.narrowIdealModulus F m hm).finitePart.support) :
    v.asIdeal ⊔ m = ⊤ := by
  have hn : ¬ m ≤ v.asIdeal := by
    intro h
    apply hv
    change v ∈ (↑(RayClassBridge.narrowIdealModulus F m hm).finitePart.support : Set _)
    rw [RayClassBridge.narrowIdealModulus_support F m hm]
    exact h
  exact (Ideal.isMaximal_def.mp v.isMaximal).2 _
    (lt_of_le_of_ne le_sup_left (fun he => hn (he ▸ le_sup_right)))

theorem global_kummer_sixth_power
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (u : Fˣ) (χ : PrimitiveFrequencyCharacter F)
    (hχ : IsKummerFrequencyCharacter F ζ12 ι S u χ) :
    ∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ χ.conductor = ⊤ →
      χ.character n ^ (6 : ℕ) = 1 := by
  classical
  letI := no_real F ζ12 hζ12
  have hc : NumberField.IsTotallyComplex F := ⟨fun v =>
    NumberField.InfinitePlace.not_isReal_iff_isComplex.mp (fun h =>
      isEmptyElim (NumberField.InfinitePlace.embedding_of_isReal h))⟩

  let m := RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero
  let bad := (hS.union (support_finite F u)).toFinset
  let a : HeightOneSpectrum (𝓞 F) →₀ ℕ := Finsupp.indicator bad (fun _ _ => 1)
  let M : ClassFieldTheory.RayClassModulus F :=
    { finitePart := m.finitePart + a, infinitePart := m.infinitePart }
  have hmM : m ≤ M := ⟨by intro v; simp [M], le_rfl⟩
  let R := RayClassBridge.rayCharacter F hc χ.conductor χ.conductor_ne_zero χ.character
  let P := ClassFieldTheory.rayClassIdealModulusProjection F hmM

  have hR : (powMonoidHom 6).comp (R.comp P) = 1 := by
    apply ClassFieldTheory.rayClassGroup_hom_ext_finitePrime F M
    intro v hv
    have hvM : v ∉ m.finitePart.support := by
      intro h
      apply hv
      exact Finsupp.mem_support_iff.mpr (by
        have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
        change m.finitePart v + a v ≠ 0
        omega)
    have hvbad : v ∉ bad := by
      intro h
      apply hv
      apply Finsupp.mem_support_iff.mpr
      change m.finitePart v + a v ≠ 0
      have ha : a v = 1 := by simp [a, Finsupp.indicator, h]
      omega
    have hvS : v ∉ S := by
      intro h
      exact hvbad (by simp [bad, h])
    have hvu : v.valuation F (u : F) = 1 := by
      by_contra h
      exact hvbad (by simp [bad, h])
    have hcop := prime_coprime F χ.conductor χ.conductor_ne_zero v hvM
    have hid : ClassFieldTheory.rayClassOfFinitePrime m v hvM =
        RayClassBridge.integralRayClass F χ.conductor χ.conductor_ne_zero
          v.asIdeal v.ne_bot hcop := by rfl
    have hval : (R (ClassFieldTheory.rayClassOfFinitePrime m v hvM) : ℂ) =
        χ.character v.asIdeal := by
      rw [hid]
      exact RayClassBridge.rayCharacter_integral F hc χ.conductor
        χ.conductor_ne_zero χ.character v.asIdeal v.ne_bot hcop
    apply Units.ext
    change ((R (P (ClassFieldTheory.rayClassOfFinitePrime M v hv))) : ℂ) ^ 6 = 1
    rw [ClassFieldTheory.rayClassIdealModulusProjection_prime F hmM v hv, hval]
    obtain ⟨_, j, _, hj⟩ := hχ v hvS hvu
    rw [hj, ← map_pow]
    have hroot : (ζ12 ^ (2 : ℕ)) ^ (6 : ℕ) = 1 := by
      rw [← pow_mul]
      exact hζ12.pow_eq_one
    rw [← pow_mul, Nat.mul_comm j.val 6, pow_mul, hroot, one_pow, map_one]

  intro n hn hcop
  let c := RayClassBridge.integralRayClass F χ.conductor χ.conductor_ne_zero n hn hcop
  obtain ⟨d, hd⟩ := ClassFieldTheory.rayClassIdealModulusProjection_surjective F hmM c
  have hx := DFunLike.congr_fun hR d
  apply_fun (fun z : ℂˣ => (z : ℂ)) at hx
  change (R (P d) : ℂ) ^ 6 = 1 at hx
  rw [hd] at hx
  simpa [c, R, RayClassBridge.rayCharacter_integral] using hx
end DedekindZetaZeroFree.Detector.Conductor

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.PrincipalSexticCharacter
section






open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.FrequencyPrincipal

variable {F : Type} [Field F] [NumberField F]

noncomputable def principalRay : RayClassCharacter F ⊤ where
  toFun n := if n = ⊥ then 0 else 1
  map_mul' I J := by
    classical
    by_cases hI : I = ⊥ <;> by_cases hJ : J = ⊥ <;> simp [hI, hJ]
  map_top' := by simp
  eq_zero_iff' n := by
    classical
    by_cases hn : n = ⊥ <;> simp [hn]
  map_span' a ha hc hp := by
    have hn : Ideal.span {a} ≠ (⊥ : Ideal (𝓞 F)) := by
      intro h
      have hh : a ∈ (⊥ : Ideal (𝓞 F)) := h ▸ Ideal.subset_span (by simp)
      exact ha (by simpa using hh)
    simp [hn]

noncomputable def principalPrimitive : PrimitiveFrequencyCharacter F where
  conductor := ⊤
  conductor_ne_zero := top_ne_bot
  character := principalRay
  primitive := by intro 𝔣 hf; exact (not_lt_of_ge le_top hf).elim

theorem principalPrimitive_principal :
    (principalPrimitive (F := F)).character.IsPrincipal := by
  intro n hn hc
  simp [principalPrimitive, principalRay, hn]

end DedekindZetaZeroFree.Detector.FrequencyPrincipal

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveCharacterCofiniteRigidity
section






section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.CofinitePrimitiveRigidity
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]

 def quotientRay (ν ψ : Detector.PrimitiveFrequencyCharacter F) :
    RayClassCharacter F (ν.conductor * ψ.conductor) where
  toFun I := ν.character I / ψ.character I
  map_mul' I J := by rw [ν.character.map_mul', ψ.character.map_mul', mul_div_mul_comm]
  map_top' := by simp [ν.character.map_top', ψ.character.map_top']
  eq_zero_iff' I := by
    have hc : I ⊔ (ν.conductor * ψ.conductor) = ⊤ ↔
        I ⊔ ν.conductor = ⊤ ∧ I ⊔ ψ.conductor = ⊤ := by
      constructor
      · intro h
        exact ⟨top_unique (h ▸ sup_le_sup_left Ideal.mul_le_left I),
          top_unique (h ▸ sup_le_sup_left Ideal.mul_le_right I)⟩
      · rintro ⟨hν, hψ⟩
        rw [Ideal.sup_mul_eq_of_coprime_left hν, hψ]
    simp only [div_eq_zero_iff, ν.character.eq_zero_iff', ψ.character.eq_zero_iff']
    tauto
  map_span' a ha hmod hpos := by
    rw [ν.character.map_span' a ha (Ideal.mul_le_left hmod) hpos,
      ψ.character.map_span' a ha (Ideal.mul_le_right hmod) hpos, div_self one_ne_zero]

theorem prime_character_ne_zero_cofinite (ψ : Detector.PrimitiveFrequencyCharacter F) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ψ.character v.asIdeal ≠ 0 := by
  let m := RayClassBridge.narrowIdealModulus F ψ.conductor ψ.conductor_ne_zero
  filter_upwards [m.finitePart.support.finite_toSet.compl_mem_cofinite] with v hv
  have hn : ¬ ψ.conductor ≤ v.asIdeal := by
    change v ∉ (RayClassBridge.narrowIdealModulus F ψ.conductor
      ψ.conductor_ne_zero).finitePart.support at hv
    simpa only [← Finset.mem_coe, RayClassBridge.narrowIdealModulus_support,
      Set.mem_setOf_eq] using hv
  intro hz
  rcases (ψ.character.eq_zero_iff' _).mp hz with hz | hz
  · exact v.ne_bot hz
  · apply hz
    exact v.isMaximal.out.2 _ (lt_of_le_of_ne le_sup_left
      (fun he => hn (he ▸ le_sup_right)))

theorem ideal_values_eq_on_common_domain [NumberField.IsTotallyComplex F]
    (ν ψ : Detector.PrimitiveFrequencyCharacter F)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ν.character v.asIdeal = ψ.character v.asIdeal)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (hν : I ⊔ ν.conductor = ⊤) (hψ : I ⊔ ψ.conductor = ⊤) :
    ν.character I = ψ.character I := by
  have hq : (quotientRay ν ψ).IsPrincipal := by
    apply Detector.FrequencyCharacterRigidity.principal_of_cofinite_prime_values
    filter_upwards [h, prime_character_ne_zero_cofinite ψ] with v hv hn
    change ν.character v.asIdeal / ψ.character v.asIdeal = 1
    rw [hv, div_self hn]
  have hc : I ⊔ (ν.conductor * ψ.conductor) = ⊤ := by
    rw [Ideal.sup_mul_eq_of_coprime_left hν, hψ]
  have hn : ψ.character I ≠ 0 := by
    intro hz
    rcases (ψ.character.eq_zero_iff' I).mp hz with hz | hz
    · exact hI hz
    · exact hz hψ
  exact (div_eq_one_iff_eq hn).mp (hq I hI hc)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.CofinitePrimitiveRigidity

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.CofinitePrimitiveRigidity
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

private theorem totallyPositive [NumberField.IsTotallyComplex F] (a : 𝓞 F) :
    ∀ φ : F →+* ℝ, 0 < φ (a : F) := by
  intro φ
  exfalso
  apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ)
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext z
  simp [NumberField.ComplexEmbedding.conjugate]

private theorem coprime_congr {R : Type*} [CommRing R] (m : Ideal R) (a b : R)
    (ha : Ideal.span {a} ⊔ m = ⊤) (hba : b - a ∈ m) : Ideal.span {b} ⊔ m = ⊤ := by
  apply top_unique
  rw [← ha]
  apply sup_le _ le_sup_right
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  have hb : b ∈ Ideal.span {b} ⊔ m :=
    (show Ideal.span {b} ≤ Ideal.span {b} ⊔ m from le_sup_left) (Ideal.mem_span_singleton_self b)
  have hd : b - a ∈ Ideal.span {b} ⊔ m :=
    (show m ≤ Ideal.span {b} ⊔ m from le_sup_right) hba
  simpa only [sub_sub_cancel] using (Ideal.span {b} ⊔ m).sub_mem hb hd

private theorem principal_value_congr [NumberField.IsTotallyComplex F]
    (m : Ideal (𝓞 F)) (χ : RayClassCharacter F m) (hm : m ≠ ⊤)
    (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hac : Ideal.span {a} ⊔ m = ⊤) (hab : a - b ∈ m) :
    χ (Ideal.span {a}) = χ (Ideal.span {b}) := by
  have hu : IsUnit (Ideal.Quotient.mk m a) := by
    have he := congrArg (Ideal.map (Ideal.Quotient.mk m)) hac
    have he' : Ideal.map (Ideal.Quotient.mk m) (Ideal.span {a}) = ⊤ := by
      simpa only [Ideal.map_sup, Ideal.map_top, Ideal.map_quotient_self, sup_bot_eq] using he
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at he'
    exact he'
  obtain ⟨u, hu⟩ := hu
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (𝓞 F ⧸ m)ˣ).val
  have he : Ideal.Quotient.mk m (a * c) = 1 := by
    rw [map_mul, ← hu, hc]
    exact u.val_inv
  have hac' : a * c - 1 ∈ m := Ideal.Quotient.eq.mp (by simpa using he)
  have hc0 : c ≠ 0 := by
    intro hz
    subst c
    have h1 : (1 : 𝓞 F) ∈ m := by simpa using m.neg_mem hac'
    exact hm (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  have hbe : Ideal.Quotient.mk m b = Ideal.Quotient.mk m a :=
    (Ideal.Quotient.eq.mpr hab).symm
  have hbc : b * c - 1 ∈ m := by
    apply Ideal.Quotient.eq.mp
    simpa only [map_mul, map_one, hbe] using he
  have hva := χ.map_span' (a * c) (mul_ne_zero ha hc0) hac' (totallyPositive _)
  have hvb := χ.map_span' (b * c) (mul_ne_zero hb hc0) hbc (totallyPositive _)
  rw [← Ideal.span_singleton_mul_span_singleton, χ.map_mul'] at hva hvb
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hva) (hva.trans hvb.symm)

private theorem conductor_le [NumberField.IsTotallyComplex F]
    (ν ψ : Detector.PrimitiveFrequencyCharacter F)
    (h : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ ν.conductor = ⊤ →
      I ⊔ ψ.conductor = ⊤ → ν.character I = ψ.character I) :
    ψ.conductor ≤ ν.conductor := by
  by_contra hn
  have hlt : ν.conductor < ν.conductor ⊔ ψ.conductor :=
    lt_of_le_of_ne le_sup_left (fun he => hn (he ▸ le_sup_right))
  have hmt : ν.conductor ≠ ⊤ := by intro he; simp [he] at hn
  obtain ⟨a, ha, ham, _, hac, hne⟩ := ν.primitive _ hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ham
  let b := a - x
  have hba : b - a ∈ ν.conductor := by
    convert ν.conductor.neg_mem hx using 1 <;> dsimp [b] <;> ring
  have hb1 : b - 1 ∈ ψ.conductor := by
    have he : b - 1 = y := by dsimp [b]; linear_combination -hxy
    rw [he]
    exact hy
  have hbc : Ideal.span {b} ⊔ ν.conductor = ⊤ := coprime_congr _ _ _ hac hba
  have hb : b ≠ 0 := by
    intro hz
    have : ν.conductor = ⊤ := by simpa [hz] using hbc
    exact hmt this
  have hbψ : Ideal.span {b} ⊔ ψ.conductor = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hbm : b ∈ Ideal.span {b} ⊔ ψ.conductor :=
      (show Ideal.span {b} ≤ Ideal.span {b} ⊔ ψ.conductor from le_sup_left)
        (Ideal.mem_span_singleton_self b)
    have hbd : b - 1 ∈ Ideal.span {b} ⊔ ψ.conductor :=
      (show ψ.conductor ≤ Ideal.span {b} ⊔ ψ.conductor from le_sup_right) hb1
    simpa only [sub_sub_cancel] using (Ideal.span {b} ⊔ ψ.conductor).sub_mem hbm hbd
  apply hne
  calc
    ν.character (Ideal.span {a}) = ν.character (Ideal.span {b}) :=
      principal_value_congr _ _ hmt a b ha hb hac (by simpa using ν.conductor.neg_mem hba)
    _ = ψ.character (Ideal.span {b}) := h _ (by simpa using hb) hbc hbψ
    _ = 1 := ψ.character.map_span' b hb hb1 (totallyPositive _)

theorem primitive_conductors_eq [NumberField.IsTotallyComplex F]
    (ν ψ : Detector.PrimitiveFrequencyCharacter F)
    (h : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ ν.conductor = ⊤ →
      I ⊔ ψ.conductor = ⊤ → ν.character I = ψ.character I) :
    ν.conductor = ψ.conductor := by
  exact le_antisymm (conductor_le ψ ν (fun I hI hψ hν => (h I hI hν hψ).symm))
    (conductor_le ν ψ h)

theorem primitive_eq_of_common_domain [NumberField.IsTotallyComplex F]
    (ν ψ : Detector.PrimitiveFrequencyCharacter F)
    (h : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ ν.conductor = ⊤ →
      I ⊔ ψ.conductor = ⊤ → ν.character I = ψ.character I) : ν = ψ := by
  have hc := primitive_conductors_eq ν ψ h
  have hv : ∀ I : Ideal (𝓞 F), ν.character I = ψ.character I := by
    intro I
    by_cases hbad : I = ⊥ ∨ I ⊔ ν.conductor ≠ ⊤
    · exact ((ν.character.eq_zero_iff' I).mpr hbad).trans
        ((ψ.character.eq_zero_iff' I).mpr (by simpa only [← hc] using hbad)).symm
    · push Not at hbad
      exact h I hbad.1 hbad.2 (by simpa only [← hc] using hbad.2)
  cases ν with
  | mk m hm χ hχ =>
    cases ψ with
    | mk n hn η hη =>
      dsimp at hc hv
      subst n
      have he : χ = η := by
        cases χ
        cases η
        congr
        exact funext hv
      subst η
      rfl
end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.CofinitePrimitiveRigidity

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

theorem primitive_inducers_eq_of_cofinite_prime_values
    [NumberField.IsTotallyComplex F]
    (ν ψ : Detector.PrimitiveFrequencyCharacter F)
    (h : ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ν.character v.asIdeal = ψ.character v.asIdeal) :
    ν = ψ := by
  apply CofinitePrimitiveRigidity.primitive_eq_of_common_domain ν ψ
  exact CofinitePrimitiveRigidity.ideal_values_eq_on_common_domain ν ψ h

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic

end

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.FrequencyLocalComponents
section






open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.Detector.Conductor.Raw
noncomputable section

def frequencySInteger (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (u : U.carrier) : S.integer F :=
  ⟨(u.val : F), (U.power_free u.val u.property).1⟩

def frequencyRadicalSNorm (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (u : U.carrier) : ℕ :=
  Nat.card ((S.integer F) ⧸ (Ideal.span {frequencySInteger F S U u}).radical)

def idealAwayPrimePart (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  ((normalizedFactors I).filter (fun p => p ≠ v.asIdeal)).prod

def integralElementLocalUnit (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (ha : a ≠ 0) : (v.adicCompletion F)ˣ :=
  Units.mk0 (NumberField.FinitePlace.embedding v (a : F))
    ((NumberField.FinitePlace.embedding v).injective.ne
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha))

def IsFrequencyLocalComponent (F : Type) [Field F] [NumberField F]
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (δ : (v.adicCompletion F)ˣ →ₜ* ℂˣ) : Prop :=
  ∀ (a : 𝓞 F) (ha : a ≠ 0), a - 1 ∈ idealAwayPrimePart F v χ.conductor →
    (δ (integralElementLocalUnit F v a ha) : ℂ) =
      (χ.character (idealAwayPrimePart F v (Ideal.span {a})))⁻¹

end
end DedekindZetaZeroFree.Detector.Conductor.Raw

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.ExteriorRamificationNormBound
section






open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.Detector.Conductor.NormFactorization

theorem norm_le_exterior_prime_product
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (b : HeightOneSpectrum (𝓞 F) → ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
        (T : Finset (HeightOneSpectrum (𝓞 F))),
        (∀ v ∈ S, (normalizedFactors I).count v.asIdeal ≤ b v) →
        (∀ v ∉ S, (normalizedFactors I).count v.asIdeal ≤ 1) →
        (∀ v, v ∉ S → I ≤ v.asIdeal → v ∈ T) →
        (Ideal.absNorm I : ℝ) ≤
          C * (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ)) := by
  classical
  let U := hS.toFinset
  let M : Multiset (Ideal (𝓞 F)) :=
    U.val.bind (fun v => Multiset.replicate (b v) v.asIdeal)
  have hM : M.prod ≠ ⊥ := by
    apply Multiset.prod_ne_zero
    intro hJ
    obtain ⟨v, hv, hvJ⟩ := Multiset.mem_bind.mp hJ
    have heq := Multiset.eq_of_mem_replicate hvJ
    exact v.ne_bot heq.symm
  have hnormM : 0 < Ideal.absNorm M.prod := by
    exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hM)
  refine ⟨(Ideal.absNorm M.prod : ℝ), by exact_mod_cast hnormM, ?_⟩
  intro I hI T hin hout hT
  let N : Multiset (Ideal (𝓞 F)) := T.val.map HeightOneSpectrum.asIdeal
  have hsub : normalizedFactors I ≤ M + N := by
    apply Multiset.le_iff_count.mpr
    intro J
    by_cases hJ : J ∈ normalizedFactors I
    · have hprime := prime_of_normalized_factor J hJ
      let v : HeightOneSpectrum (𝓞 F) := HeightOneSpectrum.ofPrime hprime
      have hvJ : v.asIdeal = J := rfl
      by_cases hvS : v ∈ S
      · have hvU : v ∈ U.val := by simpa [U] using hvS
        have hrepl : Multiset.replicate (b v) J ≤ M := by
          simpa [M, hvJ] using (Multiset.le_bind U.val hvU :
            Multiset.replicate (b v) v.asIdeal ≤ M)
        have hcount := Multiset.le_iff_count.mp hrepl J
        have hbound := hin v hvS
        simp only [Multiset.count_replicate_self] at hcount
        exact le_trans hbound (le_trans hcount (by simp [Multiset.count_add]))
      · have hvT : v ∈ T := hT v hvS ((Ideal.mem_normalizedFactors_iff hI).mp hJ).2
        have hJN : J ∈ N := Multiset.mem_map.mpr ⟨v, hvT, hvJ⟩
        have hcount : 1 ≤ N.count J := Multiset.one_le_count_iff_mem.mpr hJN
        exact le_trans (hout v hvS) (le_trans hcount (by simp [Multiset.count_add]))
    · simp [Multiset.count_eq_zero.mpr hJ]
  have hdvd : I ∣ M.prod * N.prod := by
    rw [← Ideal.prod_normalizedFactors_eq_self hI, ← Multiset.prod_add]
    exact Multiset.prod_dvd_prod_of_le hsub
  have hN : N.prod ≠ ⊥ := by
    apply Multiset.prod_ne_zero
    intro hJ
    obtain ⟨v, hv, heq⟩ := Multiset.mem_map.mp hJ
    exact v.ne_bot heq
  have hnorm : Ideal.absNorm I ≤ Ideal.absNorm M.prod * Ideal.absNorm N.prod := by
    apply Nat.le_of_dvd (Nat.mul_pos hnormM ?_) (by simpa using map_dvd Ideal.absNorm hdvd)
    exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hN)
  have heq : (Ideal.absNorm N.prod : ℝ) = ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ) := by
    simp [N, ← map_multiset_prod, Multiset.map_map, Finset.prod_map_val]
  exact_mod_cast heq ▸ (show (Ideal.absNorm I : ℝ) ≤
      (Ideal.absNorm M.prod : ℝ) * (Ideal.absNorm N.prod : ℝ) by exact_mod_cast hnorm)

end DedekindZetaZeroFree.Detector.Conductor.NormFactorization

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.SexticLocalExponentBounds
section






open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.Detector.Conductor.LocalExponent

theorem principal_value_eq_one_of_sixth_power_congr
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hmt : m ≠ ⊤) (χ : RayClassCharacter F m)
    (hχ : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ m = ⊤ → χ I ^ (6 : ℕ) = 1)
    (a b : 𝓞 F) (ha : a ≠ 0)
    (hpos : ∀ φ : F →+* ℝ, 0 < φ (a : F))
    (hcop : Ideal.span {a} ⊔ m = ⊤) (hab : a - b ^ (6 : ℕ) ∈ m) :
    χ (Ideal.span {a}) = 1 := by
  have hone : (1 : 𝓞 F) ∈ Ideal.span {a} ⊔ m := by rw [hcop]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hone
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have had : a * d - 1 ∈ m := by
    have heq : a * d - 1 = -y := by linear_combination hxy
    rw [heq]
    exact m.neg_mem hy
  let c := b ^ (5 : ℕ) * d
  have hac : a * c ^ (6 : ℕ) - 1 ∈ m := by
    apply Ideal.Quotient.eq.mp
    have hab' : Ideal.Quotient.mk m a = Ideal.Quotient.mk m b ^ (6 : ℕ) := by
      simpa only [map_pow] using (Ideal.Quotient.eq.mpr hab)
    have had' : Ideal.Quotient.mk m a * Ideal.Quotient.mk m d = 1 := by
      simpa only [map_mul, map_one] using (Ideal.Quotient.eq.mpr had)
    have hbc : Ideal.Quotient.mk m b * Ideal.Quotient.mk m c = 1 := by
      dsimp [c]
      simp only [map_mul, map_pow]
      calc
        Ideal.Quotient.mk m b * (Ideal.Quotient.mk m b ^ 5 * Ideal.Quotient.mk m d) =
            Ideal.Quotient.mk m b ^ 6 * Ideal.Quotient.mk m d := by ring
        _ = 1 := by rw [← hab']; exact had'
    simp only [map_mul, map_pow, map_one]
    rw [hab', ← mul_pow, hbc, one_pow]
  have hac0 : a * c ^ (6 : ℕ) ≠ 0 := by
    intro hz
    have h1 : (1 : 𝓞 F) ∈ m := by simpa [hz] using m.neg_mem hac
    exact hmt (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  have hc0 : c ≠ 0 := by
    intro hz
    simp [hz] at hac0
  have hccop : Ideal.span {c} ⊔ m = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hprod : a * c ^ (6 : ℕ) ∈ Ideal.span {c} ⊔ m := by
      apply Ideal.mem_sup_left
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem (Ideal.span {c}) (Ideal.mem_span_singleton_self c) 6 (by decide))
    have hsub : a * c ^ (6 : ℕ) - 1 ∈ Ideal.span {c} ⊔ m := Ideal.mem_sup_right hac
    simpa using (Ideal.span {c} ⊔ m).sub_mem hprod hsub
  have hval : χ (Ideal.span {a * c ^ (6 : ℕ)}) = 1 := by
    apply χ.map_span' _ hac0 hac
    intro φ
    change 0 < φ ((a : F) * (c : F) ^ (6 : ℕ))
    rw [map_mul, map_pow]
    apply mul_pos (hpos φ)
    have hcF : (c : F) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).mpr hc0
    have hφ : φ (c : F) ≠ 0 := by
      intro hz
      exact hcF (φ.injective (by simpa using hz))
    positivity
  rw [← Ideal.span_singleton_mul_span_singleton, χ.map_mul',
    ← Ideal.span_singleton_pow] at hval
  have hpow : χ ((Ideal.span {c}) ^ (6 : ℕ)) = χ (Ideal.span {c}) ^ (6 : ℕ) := by
    induction 6 with
    | zero => simpa using χ.map_top'
    | succ n ih => rw [pow_succ, χ.map_mul', ih, pow_succ]
  rw [hpow, hχ _ (by simpa [Ideal.span_singleton_eq_bot] using hc0) hccop, mul_one] at hval
  exact hval

theorem primitive_modulus_not_lt_of_sixth_power_lifting
    (F : Type) [Field F] [NumberField F]
    (χ : PrimitiveFrequencyCharacter F)
    (hχ : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ χ.conductor = ⊤ →
      χ.character I ^ (6 : ℕ) = 1)
    (f : Ideal (𝓞 F))
    (hlift : ∀ a : 𝓞 F, a ≠ 0 → a - 1 ∈ f →
      (∀ φ : F →+* ℝ, 0 < φ (a : F)) → Ideal.span {a} ⊔ χ.conductor = ⊤ →
      ∃ b : 𝓞 F, a - b ^ (6 : ℕ) ∈ χ.conductor) :
    ¬ χ.conductor < f := by
  intro hlt
  have hmt : χ.conductor ≠ ⊤ := by
    intro heq
    simpa [heq] using hlt
  obtain ⟨a, ha, haf, hpos, hcop, hne⟩ := χ.primitive f hlt
  obtain ⟨b, hab⟩ := hlift a ha haf hpos hcop
  exact hne (principal_value_eq_one_of_sixth_power_congr F χ.conductor hmt
    χ.character hχ a b ha hpos hcop hab)

set_option maxHeartbeats 800000 in

theorem sixth_power_lifting_at_wild_maximal
    {R : Type*} [CommRing R] (p : Ideal R) [p.IsMaximal]
    (e : ℕ) (he : p ^ e = Ideal.span {(6 : R)} ⊔ p ^ (e + 1))
    (a : R) (ha : a - 1 ∈ p ^ (2 * e + 1)) (n : ℕ) :
    ∃ b : R, b - 1 ∈ p ∧ a - b ^ (6 : ℕ) ∈ p ^ n := by
  have hpm : p.IsMaximal := inferInstance
  have hp : p.IsPrime := inferInstance
  have lift : ∀ n : ℕ, ∃ b : R, b - 1 ∈ p ∧
      a - b ^ (6 : ℕ) ∈ p ^ (2 * e + 1 + n) := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp, by simpa using ha⟩
    | succ n ih =>
      obtain ⟨b, hb, herror⟩ := ih
      let m := 2 * e + 1 + n
      let r := e + 1 + n
      have her : e + r = m := by dsimp [m, r]; omega
      have hb0 : b ∉ p := by
        intro h
        exact hpm.ne_top ((Ideal.eq_top_iff_one p).mpr (by simpa using p.sub_mem h hb))
      have hb5 : b ^ (5 : ℕ) ∉ p := fun h => hb0 (hp.mem_of_pow_mem 5 h)
      obtain ⟨c, d, hd, hcd⟩ := Ideal.IsMaximal.exists_inv_pow p hb5 (m + 1)
      have hdecomp : p ^ m = Ideal.span {(6 : R)} * p ^ r ⊔ p ^ (m + 1) := by
        calc
          p ^ m = p ^ e * p ^ r := by rw [← pow_add, her]
          _ = (Ideal.span {(6 : R)} ⊔ p ^ (e + 1)) * p ^ r := by rw [← he]
          _ = Ideal.span {(6 : R)} * p ^ r ⊔ p ^ (m + 1) := by
            rw [Ideal.sup_mul, ← pow_add]
            congr 2
            omega
      have herrc : (a - b ^ (6 : ℕ)) * c ∈ p ^ m := Ideal.mul_mem_right c _ herror
      rw [hdecomp] at herrc
      obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.mp herrc
      obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
      have ht0 : t ∈ p := Ideal.pow_le_self (show r ≠ 0 by dsimp [r]; omega) ht
      refine ⟨b + t, ?_, ?_⟩
      · convert p.add_mem hb ht0 using 1 <;> ring
      have hlin : a - b ^ (6 : ℕ) - 6 * b ^ (5 : ℕ) * t ∈ p ^ (m + 1) := by
        have hmem := (p ^ (m + 1)).add_mem
          (Ideal.mul_mem_left _ (a - b ^ (6 : ℕ)) hd)
          (Ideal.mul_mem_left _ (b ^ (5 : ℕ)) hy)
        convert hmem using 1
        linear_combination -(a - b ^ (6 : ℕ)) * hcd - b ^ (5 : ℕ) * hzy
      have ht2 : t ^ 2 ∈ p ^ (m + 1) := by
        apply Ideal.pow_le_pow_right (show m + 1 ≤ r + r by dsimp [m, r]; omega)
        simpa only [pow_add, pow_two] using Ideal.mul_mem_mul ht ht
      have hrem := Ideal.mul_mem_right
        ((15 : R) * b ^ 4 + 20 * b ^ 3 * t + 15 * b ^ 2 * t ^ 2 + 6 * b * t ^ 3 + t ^ 4)
        (p ^ (m + 1)) ht2
      convert (p ^ (m + 1)).sub_mem hlin hrem using 1
      ring
  obtain ⟨b, hb, hab⟩ := lift n
  exact ⟨b, hb, Ideal.pow_le_pow_right (by omega) hab⟩

theorem sixth_power_lift_glue
    {R : Type*} [CommRing R] (p q : Ideal R) (hpq : p ⊔ q = ⊤)
    (a c : R) (haq : a - 1 ∈ q) (n : ℕ) (hac : a - c ^ (6 : ℕ) ∈ p ^ n) :
    ∃ b : R, a - b ^ (6 : ℕ) ∈ p ^ n * q := by
  have hcop : IsCoprime (p ^ n) q := Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_eq_top hpq)
  obtain ⟨x, hx, y, hy, hxy⟩ := hcop.exists
  let b := c * y + x
  have hbc : b - c ∈ p ^ n := by
    have heq : b - c = x * (1 - c) := by dsimp [b]; linear_combination c * hxy
    rw [heq]
    exact Ideal.mul_mem_right _ _ hx
  have hb1 : b - 1 ∈ q := by
    have heq : b - 1 = y * (c - 1) := by dsimp [b]; linear_combination hxy
    rw [heq]
    exact Ideal.mul_mem_right _ _ hy
  refine ⟨b, ?_⟩
  rw [Ideal.mul_eq_inf_of_isCoprime hcop]
  constructor
  · apply Ideal.Quotient.eq.mp
    have hbc' := Ideal.Quotient.eq.mpr hbc
    have hac' := Ideal.Quotient.eq.mpr hac
    simpa only [map_pow] using hac'.trans (congrArg (fun t => t ^ (6 : ℕ)) hbc').symm
  · apply Ideal.Quotient.eq.mp
    have hb1' := Ideal.Quotient.eq.mpr hb1
    have haq' := Ideal.Quotient.eq.mpr haq
    simp only [map_one] at hb1' haq'
    simpa only [map_pow] using haq'.trans (by rw [hb1', one_pow])

set_option maxHeartbeats 800000 in

theorem sextic_exponent_le_of_local_lifting
    (F : Type) [Field F] [NumberField F]
    (χ : PrimitiveFrequencyCharacter F)
    (hχ : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ χ.conductor = ⊤ →
      χ.character I ^ (6 : ℕ) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (B : ℕ)
    (hlift : ∀ a : 𝓞 F, a - 1 ∈ v.asIdeal ^ B → ∀ n : ℕ,
      ∃ c : 𝓞 F, a - c ^ (6 : ℕ) ∈ v.asIdeal ^ n) :
    (normalizedFactors χ.conductor).count v.asIdeal ≤ B := by
  classical
  let k := (normalizedFactors χ.conductor).count v.asIdeal
  have hfin : FiniteMultiplicity v.asIdeal χ.conductor :=
    finiteMultiplicity_of_emultiplicity_eq_natCast
      (emultiplicity_eq_count_normalizedFactors v.irreducible χ.conductor_ne_zero)
  obtain ⟨q, hq, hqnot⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  rw [← v.count_normalizedFactors_eq_multiplicity χ.conductor_ne_zero] at hq
  change χ.conductor = v.asIdeal ^ k * q at hq
  have hpq : v.asIdeal ⊔ q = ⊤ := by
    by_contra h
    have hpqeq := v.isMaximal.eq_of_le h le_sup_left
    exact hqnot (Ideal.dvd_iff_le.mpr (hpqeq ▸ le_sup_right))
  by_contra hk
  have hkB : B < k := by omega
  have hle : χ.conductor ≤ v.asIdeal ^ B * q := by
    rw [hq]
    simpa only [mul_comm] using
      mul_le_mul_right (Ideal.pow_le_pow_right (I := v.asIdeal) (show B ≤ k by omega)) q
  have hlt : χ.conductor < v.asIdeal ^ B * q := by
    apply lt_of_le_of_ne hle
    intro heq
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq; exact χ.conductor_ne_zero hq
    have heq' : v.asIdeal ^ k = v.asIdeal ^ B :=
      mul_right_cancel₀ hq0 (hq.symm.trans heq)
    have heq'' := congrArg (fun I : Ideal (𝓞 F) => (normalizedFactors I).count v.asIdeal) heq'
    have hk1 : k = B := by simpa [v.irreducible.normalizedFactors_pow] using heq''
    omega
  exact primitive_modulus_not_lt_of_sixth_power_lifting F χ hχ (v.asIdeal ^ B * q)
    (fun a _ ha _ _ => by
      obtain ⟨c, hc⟩ := hlift a (Ideal.mul_le_left ha) k
      rw [hq]
      exact sixth_power_lift_glue v.asIdeal q hpq a c (Ideal.mul_le_right ha) k hc) hlt

set_option maxHeartbeats 800000 in

theorem principal_sup_next_prime_power
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) (a : R) (ha : a ≠ 0) :
    let e := (normalizedFactors (Ideal.span {a})).count v.asIdeal
    v.asIdeal ^ e = Ideal.span {a} ⊔ v.asIdeal ^ (e + 1) := by
  classical
  have hI : Ideal.span {a} ≠ 0 := by simpa [Ideal.span_singleton_eq_bot] using ha
  have hfin : FiniteMultiplicity v.asIdeal (Ideal.span {a}) :=
    finiteMultiplicity_of_emultiplicity_eq_natCast
      (emultiplicity_eq_count_normalizedFactors v.irreducible hI)
  obtain ⟨q, hq, hqnot⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  rw [← v.count_normalizedFactors_eq_multiplicity hI] at hq
  have hpq : v.asIdeal ⊔ q = ⊤ := by
    by_contra h
    have hpqeq := v.isMaximal.eq_of_le h le_sup_left
    exact hqnot (Ideal.dvd_iff_le.mpr (hpqeq ▸ le_sup_right))
  dsimp only
  conv_rhs => lhs; rw [hq]
  rw [pow_succ, ← Ideal.mul_sup, sup_comm q, hpq]
  simp

theorem six_not_mem_of_absNorm_coprime
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hv : (Ideal.absNorm v.asIdeal).Coprime 6) : (6 : 𝓞 F) ∉ v.asIdeal := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  have hcop : IsCoprime (Ideal.absNorm v.asIdeal : 𝓞 F) (6 : 𝓞 F) := by
    simpa using hv.isCoprime.map (Int.castRingHom (𝓞 F))
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop (Ideal.absNorm_mem v.asIdeal)

set_option maxHeartbeats 800000 in

theorem sextic_conductor_exponent_bounds
    (F : Type) [Field F] [NumberField F] :
    ∃ b : HeightOneSpectrum (𝓞 F) → ℕ,
      (∀ v, (Ideal.absNorm v.asIdeal).Coprime 6 → b v = 1) ∧
      ∀ (χ : PrimitiveFrequencyCharacter F),
        (∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ χ.conductor = ⊤ →
          χ.character n ^ (6 : ℕ) = 1) →
        ∀ v : HeightOneSpectrum (𝓞 F),
          (normalizedFactors χ.conductor).count v.asIdeal ≤ b v := by
  classical
  let e : HeightOneSpectrum (𝓞 F) → ℕ :=
    fun v => (normalizedFactors (Ideal.span {(6 : 𝓞 F)})).count v.asIdeal
  refine ⟨fun v => 2 * e v + 1, ?_, ?_⟩
  · intro v hv
    have h6 := six_not_mem_of_absNorm_coprime F v hv
    have he0 : e v = 0 := by
      dsimp [e]
      apply Multiset.count_eq_zero.mpr
      intro h
      have hd := dvd_of_mem_normalizedFactors h
      exact h6 ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd))
    change 2 * e v + 1 = 1
    rw [he0]
  · intro χ hχ v
    letI : v.asIdeal.IsMaximal := v.isMaximal
    apply sextic_exponent_le_of_local_lifting F χ hχ v
    intro a ha n
    obtain ⟨c, _, hc⟩ := sixth_power_lifting_at_wild_maximal v.asIdeal (e v)
      (principal_sup_next_prime_power v (6 : 𝓞 F) (by norm_num)) a ha n
    exact ⟨c, hc⟩

end DedekindZetaZeroFree.Detector.Conductor.LocalExponent

end
