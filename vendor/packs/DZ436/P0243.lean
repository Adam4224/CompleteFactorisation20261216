-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0240
public import DZ436.P0219
public import DZ436.P0242
public import DZ436.P0241

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Hilbert.SexticHilbertNormalization
section









open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace KPHilbert

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]

theorem primitive_six (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : IsPrimitiveRoot (ζ ^ 2) 6 :=
  hζ.pow (by decide) (by decide : 12 = 2 * 6)

theorem primitive_three (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : IsPrimitiveRoot (ζ ^ 4) 3 :=
  hζ.pow (by decide) (by decide : 12 = 4 * 3)

def rootsSix (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : (primitiveRoots 6 F).Nonempty :=
  ⟨ζ ^ 2, (mem_primitiveRoots (by decide : 0 < 6)).2 (primitive_six F ζ hζ)⟩

def rootsThree (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : (primitiveRoots 3 F).Nonempty :=
  ⟨ζ ^ 4, (mem_primitiveRoots (by decide : 0 < 3)).2 (primitive_three F ζ hζ)⟩

def finiteRootsSix (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (𝓞 F)) :
    rootsOfUnity 6 F ≃* rootsOfUnity 6 (v.adicCompletion F) :=
  rootsOfUnityEquivOfPrimitiveRoots (algebraMap F (v.adicCompletion F)).injective
    (rootsSix F ζ hζ)

def finiteRootsThree (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (𝓞 F)) :
    rootsOfUnity 3 F ≃* rootsOfUnity 3 (v.adicCompletion F) :=
  rootsOfUnityEquivOfPrimitiveRoots (algebraMap F (v.adicCompletion F)).injective
    (rootsThree F ζ hζ)

def finiteSixPairing (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (𝓞 F)) :
    ClassFieldTheory.PowerClassGroup (v.adicCompletion F) (6 : ℕ+) →*
      ClassFieldTheory.PowerClassGroup (v.adicCompletion F) (6 : ℕ+) →*
        rootsOfUnity 6 F :=
  NormalizedSymbolTransport.inverseTransport (finiteRootsSix F ζ hζ v)
    (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F (6 : ℕ+)
      (rootsSix F ζ hζ) v)

abbrev Place := InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)

abbrev Completion (v : Place F) : Type :=
  match v with
  | Sum.inl w => w.Completion
  | Sum.inr w => w.adicCompletion F

instance completionField (v : Place F) : Field (Completion F v) := by
  cases v <;> dsimp [Completion] <;> infer_instance

instance completionAlgebra (v : Place F) : Algebra F (Completion F v) := by
  cases v <;> dsimp [Completion] <;> infer_instance

instance completionTopology (v : Place F) : TopologicalSpace (Completion F v) := by
  cases v <;> dsimp [Completion] <;> infer_instance

def B6 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : Place F) (a b : (Completion F v)ˣ) : rootsOfUnity 6 F :=
  match v with
  | Sum.inl _ => 1
  | Sum.inr w => finiteSixPairing F ζ hζ w
      (ClassFieldTheory.powerClass (w.adicCompletion F) (6 : ℕ+) a)
      (ClassFieldTheory.powerClass (w.adicCompletion F) (6 : ℕ+) b)

def squareToThree : rootsOfUnity 6 F →* rootsOfUnity 3 F where
  toFun z := ⟨(z : Fˣ) ^ 2, by
    change ((z : Fˣ) ^ 2) ^ 3 = 1
    rw [← pow_mul]
    exact z.property⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' := by intro x y; apply Subtype.ext; simp [mul_pow]

def B3 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : Place F) (a b : (Completion F v)ˣ) : rootsOfUnity 3 F :=
  squareToThree F (B6 F ζ hζ v a b)

def finiteThreePairing (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (𝓞 F)) :
    ClassFieldTheory.PowerClassGroup (v.adicCompletion F) (3 : ℕ+) →*
      ClassFieldTheory.PowerClassGroup (v.adicCompletion F) (3 : ℕ+) →*
        rootsOfUnity 3 F :=
  NormalizedSymbolTransport.inverseTransport (finiteRootsThree F ζ hζ v)
    (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F (3 : ℕ+)
      (rootsThree F ζ hζ) v)

theorem infinite_isComplex (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (w : InfinitePlace F) :
    w.IsComplex := by
  letI := primitive12_totallyComplex F ζ hζ
  exact NumberField.IsTotallyComplex.isComplex w

theorem B6_infinite (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (w : InfinitePlace F)
    (a b : w.Completionˣ) : B6 F ζ hζ (Sum.inl w) a b = 1 := rfl

open ClassFieldTheory in
private theorem raw_three_six (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (𝓞 F))
    (a b : (v.adicCompletion F)ˣ) :
    ((finitePlaceAdicHilbertPairingFamily F 3 (rootsThree F ζ hζ) v
      (powerClass _ 3 a) (powerClass _ 3 b)) : (v.adicCompletion F)ˣ) =
    ((finitePlaceAdicHilbertPairingFamily F 6 (rootsSix F ζ hζ) v
      (powerClass _ 6 a) (powerClass _ 6 b)) : (v.adicCompletion F)ˣ) ^ 2 := by
  unfold finitePlaceAdicHilbertPairingFamily
  simp only [hilbertPairingOfRingEquiv_apply,
    powerClassGroupEquivOfRingEquiv_symm_powerClass]
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, rootsOfUnityEquivOfRingEquiv,
    val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe]
  rw [← map_pow]
  apply congrArg (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  simp only [localHilbertPairing_powerClass]
  exact congrArg Units.val (LocalClassFieldTheory.Kummer.localHilbertSymbol_exponentCompatibility
    (HeightOneSpectrum.adicAbv F v).Completion 3 6 _ _ _ _ (by decide) _ _)

theorem B3_canonical (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    B3 F ζ hζ (Sum.inr v) a b = finiteThreePairing F ζ hζ v
      (ClassFieldTheory.powerClass (v.adicCompletion F) 3 a)
      (ClassFieldTheory.powerClass (v.adicCompletion F) 3 b) := by
  apply rootsOfUnity.coe_injective
  apply (algebraMap F (v.adicCompletion F)).injective
  let r6 : rootsOfUnity 6 (v.adicCompletion F) := ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 6 (rootsSix F ζ hζ) v
    (ClassFieldTheory.powerClass _ 6 a) (ClassFieldTheory.powerClass _ 6 b)
  let r3 : rootsOfUnity 3 (v.adicCompletion F) := ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 3 (rootsThree F ζ hζ) v
    (ClassFieldTheory.powerClass _ 3 a) (ClassFieldTheory.powerClass _ 3 b)
  change algebraMap F (v.adicCompletion F)
      (((finiteRootsSix F ζ hζ v).symm (r6⁻¹) : Fˣ) ^ 2 : Fˣ) =
    algebraMap F (v.adicCompletion F) ((finiteRootsThree F ζ hζ v).symm (r3⁻¹) : Fˣ)
  rw [Units.val_pow_eq_pow_val, map_pow]
  rw [show algebraMap F (v.adicCompletion F)
      ((finiteRootsSix F ζ hζ v).symm (r6⁻¹) : Fˣ) = ((r6⁻¹ : rootsOfUnity 6 _) : (v.adicCompletion F)ˣ) from
        rootsOfUnityEquivOfPrimitiveRoots_symm_apply _ _ _,
    show algebraMap F (v.adicCompletion F)
      ((finiteRootsThree F ζ hζ v).symm (r3⁻¹) : Fˣ) = ((r3⁻¹ : rootsOfUnity 3 _) : (v.adicCompletion F)ˣ) from
        rootsOfUnityEquivOfPrimitiveRoots_symm_apply _ _ _]
  exact congrArg Units.val (by simpa only [map_inv, inv_pow] using
    (congrArg Inv.inv (raw_three_six F ζ hζ v a b)).symm)

open ClassFieldTheory in
private theorem raw_neg_self (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    finitePlaceAdicHilbertPairingFamily F n hmu v
      (powerClass _ n a) (powerClass _ n (-a)) = 1 := by
  unfold finitePlaceAdicHilbertPairingFamily
  simp only [hilbertPairingOfRingEquiv_apply,
    powerClassGroupEquivOfRingEquiv_symm_powerClass, localHilbertPairing_powerClass]
  rw [show (Units.mapEquiv (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv.toMulEquiv).symm (-a) =
    -((Units.mapEquiv (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv.toMulEquiv).symm a) by
      apply Units.ext
      simp]
  unfold ClassFieldTheory.localHilbertSymbol
  rw [LocalClassFieldTheory.Kummer.localHilbertSymbol_neg_self]
  simp

open ClassFieldTheory in
private theorem transported_laws {K : Type} [Field K] {M : Type} [CommGroup M] (n : ℕ+) (B : HilbertPairing K n) (e : M ≃* rootsOfUnity (n : ℕ) K)
    (hB : B.IsLocalHilbertPairing)
    (hn : ∀ a : Kˣ, B (powerClass K n a) (powerClass K n (-a)) = 1)
    (hm : powerClass K n (-1) = 1) :
    let H := fun a b : Kˣ => DedekindZetaZeroFree.NormalizedSymbolTransport.inverseTransport e B
      (powerClass K n a) (powerClass K n b)
    (∀ a b c : Kˣ, H (a*b) c = H a c * H b c) ∧
    (∀ a b c : Kˣ, H a (b*c) = H a b * H a c) ∧
    (∀ a b : Kˣ, H a b = (H b a)⁻¹) ∧
    (∀ a b : Kˣ, (a : K) + b = 1 → H a b = 1) ∧
    (∀ a b : Kˣ, H (a ^ (n : ℕ)) b = 1 ∧ H a (b ^ (n : ℕ)) = 1) ∧
    ∀ a : Kˣ, H a a = 1 ∧ H a (-1) = 1 ∧ H a (-a) = 1 := by
  dsimp only
  let T := DedekindZetaZeroFree.NormalizedSymbolTransport.inverseTransport e B
  have hpow (a : Kˣ) : powerClass K n (a ^ (n : ℕ)) = 1 :=
    (powerClass_eq_one_iff _ _ _).2 ⟨a, rfl⟩
  have hneg (a : Kˣ) : T (powerClass K n a) (powerClass K n (-a)) = 1 := by
    simp only [T, DedekindZetaZeroFree.NormalizedSymbolTransport.inverseTransport_apply,
      hn, inv_one, map_one]
  have hminus (a : Kˣ) : T (powerClass K n a) (powerClass K n (-1)) = 1 := by
    rw [hm, map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    rw [map_mul, map_mul, MonoidHom.mul_apply]
  · intro a b c
    rw [map_mul, map_mul]
  · intro a b
    exact DedekindZetaZeroFree.NormalizedSymbolTransport.inverseTransport_skew e B hB.2.1 _ _
  · intro a b hab
    have hval : (b : K) = 1 - a := by linear_combination hab
    have hb : b = Units.mk0 (1 - (a : K)) (hval ▸ b.ne_zero) := by
      apply Units.ext
      exact hval
    rw [hb]
    simp only [DedekindZetaZeroFree.NormalizedSymbolTransport.inverseTransport_apply]
    rw [show B (powerClass K n a) (powerClass K n (Units.mk0 _ _)) = 1 from hB.1 a _]
    simp
  · intro a b
    constructor
    · rw [hpow, map_one, MonoidHom.one_apply]
    · rw [hpow, map_one]
  · intro a
    refine ⟨?_, hminus a, hneg a⟩
    have hh := hneg a
    rw [show -a = (-1 : Kˣ) * a by simp, map_mul, map_mul, hminus, one_mul] at hh
    exact hh

theorem B6_laws (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : Place F) :
    (∀ a b c : (Completion F v)ˣ,
      B6 F ζ hζ v (a * b) c = B6 F ζ hζ v a c * B6 F ζ hζ v b c) ∧
    (∀ a b c : (Completion F v)ˣ,
      B6 F ζ hζ v a (b * c) = B6 F ζ hζ v a b * B6 F ζ hζ v a c) ∧
    (∀ a b : (Completion F v)ˣ, B6 F ζ hζ v a b = (B6 F ζ hζ v b a)⁻¹) ∧
    (∀ a b : (Completion F v)ˣ, (a : Completion F v) + b = 1 →
      B6 F ζ hζ v a b = 1) ∧
    (∀ a b : (Completion F v)ˣ, B6 F ζ hζ v (a ^ 6) b = 1 ∧
      B6 F ζ hζ v a (b ^ 6) = 1) ∧
    ∀ a : (Completion F v)ˣ,
      B6 F ζ hζ v a a = 1 ∧ B6 F ζ hζ v a (-1) = 1 ∧
      B6 F ζ hζ v a (-a) = 1 := by
  cases v with
  | inl w => simp [B6]
  | inr w =>
    apply transported_laws 6
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 6 (rootsSix F ζ hζ) w)
      (finiteRootsSix F ζ hζ w)
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 6
        (rootsSix F ζ hζ) w) (raw_neg_self F 6 (rootsSix F ζ hζ) w)
    apply (ClassFieldTheory.powerClass_eq_one_iff _ _ _).2
    let z : (w.adicCompletion F)ˣ := Units.mk0
      (algebraMap F (w.adicCompletion F) ζ)
      ((algebraMap F (w.adicCompletion F)).injective.ne
        (hζ.ne_zero (by decide)))
    refine ⟨z, ?_⟩
    apply Units.ext
    change (algebraMap F (w.adicCompletion F) ζ) ^ 6 = -1
    rw [← map_pow,
      (hζ.pow (by decide) (by decide : 12 = 6 * 2)).eq_neg_one_of_two_right,
      map_neg, map_one]

theorem B3_laws (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : Place F) :
    (∀ a b c : (Completion F v)ˣ,
      B3 F ζ hζ v (a * b) c = B3 F ζ hζ v a c * B3 F ζ hζ v b c) ∧
    (∀ a b c : (Completion F v)ˣ,
      B3 F ζ hζ v a (b * c) = B3 F ζ hζ v a b * B3 F ζ hζ v a c) ∧
    (∀ a b : (Completion F v)ˣ, B3 F ζ hζ v a b = (B3 F ζ hζ v b a)⁻¹) ∧
    (∀ a b : (Completion F v)ˣ, (a : Completion F v) + b = 1 →
      B3 F ζ hζ v a b = 1) ∧
    (∀ a b : (Completion F v)ˣ, B3 F ζ hζ v (a ^ 3) b = 1 ∧
      B3 F ζ hζ v a (b ^ 3) = 1) ∧
    ∀ a : (Completion F v)ˣ,
      B3 F ζ hζ v a a = 1 ∧ B3 F ζ hζ v a (-1) = 1 ∧
      B3 F ζ hζ v a (-a) = 1 := by
  cases v with
  | inl w => simp [B3, B6]
  | inr w =>
    simp only [B3_canonical]
    apply transported_laws 3
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 3 (rootsThree F ζ hζ) w)
      (finiteRootsThree F ζ hζ w)
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 3
        (rootsThree F ζ hζ) w) (raw_neg_self F 3 (rootsThree F ζ hζ) w)
    apply (ClassFieldTheory.powerClass_eq_one_iff _ _ _).2
    refine ⟨-1, ?_⟩
    apply Units.ext
    norm_num [Units.val_pow_eq_pow_val]

open ClassFieldTheory in
private theorem continuous_powerClass_pair (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    {M : Type} [TopologicalSpace M] (B : PowerClassGroup K n → PowerClassGroup K n → M) :
    Continuous (fun ab : Kˣ × Kˣ => B (powerClass K n ab.1) (powerClass K n ab.2)) := by
  obtain ⟨E, hE⟩ := LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range K n hn
  letI : FiniteDimensional K (E : IntermediateField K (SeparableClosure K)) := E.finiteDimensional
  letI : IsGalois K (E : IntermediateField K (SeparableClosure K)) := E.isGalois
  have hopen : IsOpen ((powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range : Set Kˣ) :=
    Subgroup.isOpen_mono hE
      (LocalClassFieldTheory.localNormSubgroup_isOpen K (E : IntermediateField K (SeparableClosure K)))
  letI : TopologicalSpace (PowerClassGroup K n) :=
    inferInstanceAs (TopologicalSpace (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range))
  haveI : DiscreteTopology (PowerClassGroup K n) :=
    QuotientGroup.discreteTopology hopen
  have hc : Continuous (powerClass K n) := QuotientGroup.continuous_mk
  exact (continuous_of_discreteTopology : Continuous (fun xy : PowerClassGroup K n × PowerClassGroup K n => B xy.1 xy.2)).comp
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

theorem B6_continuous (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : Place F) :
    letI : TopologicalSpace (rootsOfUnity 6 F) := ⊥
    Continuous (fun ab : (Completion F v)ˣ × (Completion F v)ˣ =>
      B6 F ζ hζ v ab.1 ab.2) := by
  letI : TopologicalSpace (rootsOfUnity 6 F) := ⊥
  cases v with
  | inl w => exact continuous_const
  | inr w =>
    letI : ValuativeRel (w.adicCompletion F) :=
      ClassFieldTheory.finitePlaceCompletionValuativeRel F w
    letI : IsNonarchimedeanLocalField (w.adicCompletion F) :=
      ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F w
    exact continuous_powerClass_pair (w.adicCompletion F) 6
      (Nat.cast_ne_zero.mpr (by decide))
      (fun a b => finiteSixPairing F ζ hζ w a b)

theorem B3_continuous (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : Place F) :
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    Continuous (fun ab : (Completion F v)ˣ × (Completion F v)ˣ =>
      B3 F ζ hζ v ab.1 ab.2) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : TopologicalSpace (rootsOfUnity 6 F) := ⊥
  haveI : DiscreteTopology (rootsOfUnity 6 F) := ⟨rfl⟩
  exact (continuous_of_discreteTopology : Continuous (squareToThree F)).comp
    (B6_continuous F ζ hζ v)

def diagonal (v : Place F) : Fˣ →* (Completion F v)ˣ :=
  Units.map (algebraMap F (Completion F v)).toMonoidHom

theorem B6_productFormula (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (a b : Fˣ) :
    Function.HasFiniteMulSupport (fun v : Place F =>
      B6 F ζ hζ v (diagonal F v a) (diagonal F v b)) ∧
    (∏ᶠ v : Place F, B6 F ζ hζ v (diagonal F v a) (diagonal F v b)) = 1 := by
  let f := fun v : Place F => B6 F ζ hζ v (diagonal F v a) (diagonal F v b)
  let g : HeightOneSpectrum (𝓞 F) → rootsOfUnity 6 F := fun v =>
    ClassFieldTheory.GlobalHilbertPairingFamily.finiteFactor F
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 6 (rootsSix F ζ hζ))
      (rootsSix F ζ hζ) v a b
  have hg := (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_productFormula
    F 6 (rootsSix F ζ hζ)).2.1 a b
  have hfg (v : HeightOneSpectrum (𝓞 F)) : f (Sum.inr v) = (g v)⁻¹ := by
    change (finiteRootsSix F ζ hζ v).symm (_⁻¹) = _
    rw [map_inv]
    rfl
  have hsub : Function.mulSupport f ⊆ Sum.inr '' Function.mulSupport g := by
    intro v hv
    cases v with
    | inl w => exact (hv rfl).elim
    | inr w =>
      refine ⟨w, ?_, rfl⟩
      intro hw
      exact hv (by rw [hfg, hw, inv_one])
  have hf : Function.HasFiniteMulSupport f := (hg.image Sum.inr).subset hsub
  have hp : (∏ᶠ v, g v) = 1 := by
    have h := (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_productFormula
        F 6 (rootsSix F ζ hζ)).2.2 a b
    simp only [ClassFieldTheory.globalInfinitePlaceHilbertSymbol,
      show ((6 : ℕ+) : ℕ) ≠ 2 by decide, dite_false,
      Finset.prod_const_one, one_mul] at h
    convert h using 1 <;> rfl
  refine ⟨hf, ?_⟩
  change (∏ᶠ v, f v) = 1
  calc
    (∏ᶠ v, f v) = ∏ᶠ v ∈ Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → Place F), f v := by
      rw [← finprod_mem_mulSupport f,
        ← finprod_mem_inter_mulSupport f (Set.range Sum.inr)]
      rw [Set.inter_eq_right.mpr (hsub.trans (Set.image_subset_range _ _))]
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 F), f (Sum.inr v) :=
      finprod_mem_range Sum.inr_injective
    _ = ∏ᶠ v, (g v)⁻¹ := finprod_congr hfg
    _ = 1 := by rw [finprod_inv_distrib, hp, inv_one]

theorem B3_productFormula (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (a b : Fˣ) :
    Function.HasFiniteMulSupport (fun v : Place F =>
      B3 F ζ hζ v (diagonal F v a) (diagonal F v b)) ∧
    (∏ᶠ v : Place F, B3 F ζ hζ v (diagonal F v a) (diagonal F v b)) = 1 := by
  obtain ⟨hf, hp⟩ := B6_productFormula F ζ hζ a b
  have hfs : Function.HasFiniteMulSupport (fun v : Place F =>
      squareToThree F (B6 F ζ hζ v (diagonal F v a) (diagonal F v b))) :=
    hf.fun_comp (squareToThree F).map_one
  refine ⟨hfs, ?_⟩
  change (∏ᶠ v : Place F, squareToThree F
    (B6 F ζ hζ v (diagonal F v a) (diagonal F v b))) = 1
  rw [← MonoidHom.map_finprod (squareToThree F) hf, hp, map_one]

section FiniteNormalization

variable (v : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F v
local instance : IsNonarchimedeanLocalField (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v

def localRootsSix (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    (primitiveRoots 6 (v.adicCompletion F)).Nonempty :=
  ⟨algebraMap F (v.adicCompletion F) (ζ ^ 2),
    (mem_primitiveRoots (by decide : 0 < 6)).2
      ((primitive_six F ζ hζ).map_of_injective
        (algebraMap F (v.adicCompletion F)).injective)⟩

theorem B6_localCanonical (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (a b : (v.adicCompletion F)ˣ) :
    finiteRootsSix F ζ hζ v (B6 F ζ hζ (Sum.inr v) a b) =
      ClassFieldTheory.localHilbertPairing (v.adicCompletion F) 6
        (by exact Nat.cast_ne_zero.mpr (by decide : (6 : ℕ) ≠ 0))
        (localRootsSix F v ζ hζ)
        (ClassFieldTheory.powerClass (v.adicCompletion F) 6 b)
        (ClassFieldTheory.powerClass (v.adicCompletion F) 6 a) := by
  change finiteRootsSix F ζ hζ v
    (NormalizedSymbolTransport.inverseTransport (finiteRootsSix F ζ hζ v)
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 6
        (rootsSix F ζ hζ) v)
      (ClassFieldTheory.powerClass _ 6 a) (ClassFieldTheory.powerClass _ 6 b)) = _
  change (finiteRootsSix F ζ hζ v) ((finiteRootsSix F ζ hζ v).symm
    ((ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 6
      (rootsSix F ζ hζ) v (ClassFieldTheory.powerClass _ 6 a)
        (ClassFieldTheory.powerClass _ 6 b))⁻¹)) = _
  rw [MulEquiv.apply_symm_apply]
  have hswap := (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert
    F 6 (rootsSix F ζ hζ) v).2.1
    (ClassFieldTheory.powerClass _ 6 b) (ClassFieldTheory.powerClass _ 6 a)
  exact hswap.symm.trans
    (RepresentationTheory.KPHilbertNormalization.LocalComparison.finite_family_eq_local F v 6
      (rootsSix F ζ hζ) (localRootsSix F v ζ hζ) b a)

abbrev LocalIntegerUnits := (ValuativeRel.valuation (v.adicCompletion F)).integerˣ

def ordinaryValuation (a : (v.adicCompletion F)ˣ) : ℤ :=
  -LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
    (v.adicCompletion F) (Additive.ofMul a)

def integerUnitInclusion : LocalIntegerUnits F v →* (v.adicCompletion F)ˣ :=
  LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits (v.adicCompletion F)

def residueSixCharacter (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hgood : ValuativeRel.valuation (v.adicCompletion F) (6 : v.adicCompletion F) = 1)
    (u : LocalIntegerUnits F v) : rootsOfUnity 6 F :=
  (finiteRootsSix F ζ hζ v).symm
    (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (v.adicCompletion F) 6
      (LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol
        (v.adicCompletion F) 6 hgood (localRootsSix F v ζ hζ) u))

theorem tame_place_iff :
    ValuativeRel.valuation (v.adicCompletion F) (6 : v.adicCompletion F) = 1 ↔
      (6 : 𝓞 F) ∉ v.asIdeal := by
  letI : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  rw [← (ValuativeRel.isEquiv (Valued.v : Valuation (v.adicCompletion F)
    (WithZero (Multiplicative ℤ))) (ValuativeRel.valuation (v.adicCompletion F))).eq_one_iff_eq_one]
  have h := v.valuedAdicCompletion_eq_valuation (K := F) (6 : 𝓞 F)
  have hp : v.valuation F (algebraMap (𝓞 F) F 6) = 1 ↔ (6 : 𝓞 F) ∉ v.asIdeal :=
    v.valuation_eq_one_iff_notMem (K := F)
  rw [← h] at hp
  simpa only [map_ofNat] using hp

theorem B6_tame_ordinaryValuation (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hgood : ValuativeRel.valuation (v.adicCompletion F) (6 : v.adicCompletion F) = 1)
    (x : (v.adicCompletion F)ˣ) (u u' : LocalIntegerUnits F v) :
    B6 F ζ hζ (Sum.inr v) x (integerUnitInclusion F v u) =
      residueSixCharacter F v ζ hζ hgood u ^ ordinaryValuation F v x ∧
    B6 F ζ hζ (Sum.inr v) (integerUnitInclusion F v u)
      (integerUnitInclusion F v u') = 1 := by
  obtain ⟨hx, hu⟩ := RepresentationTheory.KPHilbertNormalization.TamePairing.arithmetic_tame_pairing
    (v.adicCompletion F) 6 hgood (localRootsSix F v ζ hζ) x u u'
  constructor
  · apply (finiteRootsSix F ζ hζ v).injective
    rw [B6_localCanonical]
    change _ = (finiteRootsSix F ζ hζ v)
      ((finiteRootsSix F ζ hζ v).symm _ ^ ordinaryValuation F v x)
    rw [map_zpow, MulEquiv.apply_symm_apply]
    have hx' := hx.trans (map_zpow (KummerTheory.nthRootsSubgroupEquivRootsOfUnity
      (v.adicCompletion F) 6) _ _)
    exact hx'
  · apply (finiteRootsSix F ζ hζ v).injective
    rw [B6_localCanonical, map_one]
    exact hu

theorem B6_tame (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hgood : ValuativeRel.valuation (v.adicCompletion F) (6 : v.adicCompletion F) = 1)
    (π : (v.adicCompletion F)ˣ) (hπ : ordinaryValuation F v π = 1)
    (u u' : LocalIntegerUnits F v) :
    B6 F ζ hζ (Sum.inr v) π (integerUnitInclusion F v u) =
      residueSixCharacter F v ζ hζ hgood u ∧
    B6 F ζ hζ (Sum.inr v) (integerUnitInclusion F v u)
      (integerUnitInclusion F v u') = 1 := by
  simpa only [hπ, zpow_one] using
    B6_tame_ordinaryValuation F v ζ hζ hgood π u u'

end FiniteNormalization

theorem B6_S_product (A : SArithmeticData F) (x y : A.G) :
    (∏ v : {v // v ∈ A.Sf},
      B6 F A.zeta12 A.primitive_zeta12 (Sum.inr v.val) (x.2 v) (y.2 v)) =
        A.H_S x y := by
  rfl

end
end KPHilbert
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CubeNeighborhoodsAndMatrixCongruences
section






open scoped NumberField ValuativeRel
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPLocalCube

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))

abbrev LocalField := v.adicCompletion F

local instance : ValuativeRel (LocalField F v) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F v
local instance : IsNonarchimedeanLocalField (LocalField F v) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v

abbrev LocalIntegers := (ValuativeRel.valuation (LocalField F v)).integer

def maximalIdeal : Ideal (LocalIntegers F v) :=
  IsLocalRing.maximalIdeal (LocalIntegers F v)

def principalUnitSet (r : ℕ) : Set (LocalField F v) :=
  {a | ∃ x : LocalIntegers F v,
    x ∈ maximalIdeal F v ^ r ∧ a = 1 + (x : LocalField F v)}

def cubes : Subgroup (LocalField F v)ˣ :=
  (powMonoidHom 3 : (LocalField F v)ˣ →* (LocalField F v)ˣ).range

abbrev IntegerGL2 := Matrix.GeneralLinearGroup (Fin 2) (LocalIntegers F v)
abbrev LocalGL2 := Matrix.GeneralLinearGroup (Fin 2) (LocalField F v)

def integerCongruence (r : ℕ) : Subgroup (IntegerGL2 F v) :=
  (Matrix.GeneralLinearGroup.map
    (Ideal.Quotient.mk (maximalIdeal F v ^ r))).ker

def integerInclusion : IntegerGL2 F v →* LocalGL2 F v :=
  Matrix.GeneralLinearGroup.map (LocalIntegers F v).subtype

def Gamma (r : ℕ) : Subgroup (LocalGL2 F v) :=
  (integerCongruence F v r).map (integerInclusion F v)

theorem mem_integerCongruence_iff (r : ℕ) (g : IntegerGL2 F v) :
    g ∈ integerCongruence F v r ↔
      ∀ i j : Fin 2,
        g i j - (1 : Matrix (Fin 2) (Fin 2) (LocalIntegers F v)) i j ∈
          maximalIdeal F v ^ r := by
  change Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal F v ^ r)) g = 1 ↔ _
  rw [Matrix.GeneralLinearGroup.ext_iff]
  simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one]
  constructor
  · intro h i j
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    simpa [Matrix.one_apply] using h i j
  · intro h i j
    have hi := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (h i j)
    simpa [Matrix.one_apply] using hi

open Polynomial in
private theorem cube_of_nine_times_maximalIdeal (c : LocalIntegers F v) (hc : c ∈ maximalIdeal F v) :
    ∃ t : (LocalField F v)ˣ, (t ^ 3 : (LocalField F v)ˣ).val = 1 + 9 * (c : LocalField F v) := by
  letI : HenselianRing (LocalIntegers F v) (maximalIdeal F v) :=
    (LocalFieldTheory.localCompleteDVF (LocalField F v)).henselianRing
  let P : (LocalIntegers F v)[X] := X^3 - X^2 - C (3*c)*X - C (3*c^2)
  have hm : P.Monic := by
    have hP : P = X^3 - (X^2 + C (3*c)*X + C (3*c^2)) := by dsimp [P]; ring
    rw [hP]
    apply monic_X_pow_sub
    compute_degree
    norm_num
  have he : P.eval 1 ∈ maximalIdeal F v := by
    simp only [P, eval_sub, eval_pow, eval_X, eval_C, eval_mul, one_pow, mul_one, sub_self]
    exact (maximalIdeal F v).sub_mem ((maximalIdeal F v).sub_mem (Ideal.zero_mem _) ((maximalIdeal F v).mul_mem_left 3 hc))
      ((maximalIdeal F v).mul_mem_left 3 (by simpa [pow_two] using (maximalIdeal F v).mul_mem_left c hc))
  have hd : IsUnit ((Ideal.Quotient.mk (maximalIdeal F v)) (P.derivative.eval 1)) := by
    have h : (Ideal.Quotient.mk (maximalIdeal F v)) (P.derivative.eval 1) = 1 := by
      simp [P, derivative_sub, derivative_pow, derivative_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hc]
      norm_num [map_ofNat]
    rw [h]
    exact isUnit_one
  obtain ⟨w, hw, hwp⟩ := HenselianRing.is_henselian P hm 1 he hd
  have hwn : (w : LocalField F v) ≠ 0 := by
    intro h
    have hw0 : w = 0 := Subtype.val_injective h
    have h1 : (1 : LocalIntegers F v) ∈ maximalIdeal F v := by
      simpa [hw0] using (maximalIdeal F v).neg_mem hwp
    exact (IsLocalRing.maximalIdeal.isMaximal (LocalIntegers F v)).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hwf : (w : LocalField F v)^3 - (w : LocalField F v)^2 - 3*(c : LocalField F v)*(w : LocalField F v) - 3*(c : LocalField F v)^2 = 0 := by
    have heq : w^3 - w^2 - 3*c*w - 3*c^2 = 0 := by
      simpa [Polynomial.IsRoot, P] using hw
    exact congrArg (fun x : LocalIntegers F v => (x : LocalField F v)) heq
  let t : LocalField F v := 1 + 3*(c : LocalField F v)/(w : LocalField F v)
  have ht : t^3 = 1 + 9*(c : LocalField F v) := by
    dsimp [t]
    field_simp [hwn]
    linear_combination -9*(c : LocalField F v)*hwf
  have htn : t ≠ 0 := by
    intro ht0
    have ha : (1 : LocalIntegers F v) + 9*c = 0 := by
      apply Subtype.val_injective
      have hn : ((9 : LocalIntegers F v) : LocalField F v) = 9 := by norm_cast
      simpa only [Subring.coe_add, Subring.coe_one, Subring.coe_mul, Subring.coe_zero, hn, ht0, zero_pow (by decide : (3 : ℕ) ≠ 0)] using ht.symm
    have h1 : (1 : LocalIntegers F v) ∈ maximalIdeal F v := by
      have h9 := (maximalIdeal F v).mul_mem_left 9 hc
      have heq : -(9*c) = (1 : LocalIntegers F v) := by linear_combination -ha
      rw [← heq]
      exact (maximalIdeal F v).neg_mem h9
    exact (IsLocalRing.maximalIdeal.isMaximal (LocalIntegers F v)).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact ⟨Units.mk0 t htn, ht⟩

theorem principal_units_eventually_cubes :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ r : ℕ, m ≤ r →
      ∀ a ∈ principalUnitSet F v r, ∃ t : (LocalField F v)ˣ,
        ((t ^ 3 : (LocalField F v)ˣ) : LocalField F v) = a := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalIntegers F v)
  have h9 : Ideal.span ({(9 : LocalIntegers F v)} : Set (LocalIntegers F v)) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact by norm_num
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h9 hπ
  have hp : maximalIdeal F v ^ n = Ideal.span {(9 : LocalIntegers F v)} := by
    rw [maximalIdeal, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]
  refine ⟨n+1, Nat.le_add_left 1 n, ?_⟩
  intro r hr a ha
  obtain ⟨x, hx, rfl⟩ := ha
  have hx' : x ∈ Ideal.span {(9 : LocalIntegers F v)} * maximalIdeal F v := by
    rw [← hp, ← pow_succ]
    exact Ideal.pow_le_pow_right hr hx
  obtain ⟨c, hc, hcx⟩ := Ideal.mem_span_singleton_mul.mp hx'
  obtain ⟨t, ht⟩ := cube_of_nine_times_maximalIdeal F v c hc
  refine ⟨t, ?_⟩
  rw [ht, ← hcx]
  norm_cast

theorem Gamma_compact_open (r : ℕ) (hr : 1 ≤ r) :
    IsCompact (Gamma F v r : Set (LocalGL2 F v)) ∧
      IsOpen (Gamma F v r : Set (LocalGL2 F v)) := by
  letI : CompactSpace (LocalIntegers F v) := inferInstance
  letI : CompactSpace (Matrix (Fin 2) (Fin 2) (LocalIntegers F v)) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → LocalIntegers F v))
  letI : CompactSpace (IntegerGL2 F v) := inferInstance
  have hh : (integerCongruence F v r : Set (IntegerGL2 F v)) =
      {g | ∀ i j : Fin 2, g i j -
        (1 : Matrix (Fin 2) (Fin 2) (LocalIntegers F v)) i j ∈ maximalIdeal F v ^ r} := by
    ext g
    exact mem_integerCongruence_iff F v r g
  have hclosed : IsClosed (integerCongruence F v r : Set (IntegerGL2 F v)) := by
    rw [hh]
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply (Ideal.isCompact_of_fg (IsNoetherian.noetherian (maximalIdeal F v ^ r))).isClosed.preimage
    fun_prop
  have hopen : IsOpen (integerCongruence F v r : Set (IntegerGL2 F v)) := by
    rw [hh]
    simp only [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply (IsLocalRing.isOpen_maximalIdeal_pow (LocalIntegers F v) r).preimage
    fun_prop
  have hi : Topology.IsOpenEmbedding (LocalIntegers F v).subtype :=
    (ValuativeRel.valuation (LocalField F v)).isOpen_integer.isOpenEmbedding_subtypeVal
  have hc : Continuous (integerInclusion F v) := hi.continuous.generalLinearGroup_map
  have ho : IsOpenMap (integerInclusion F v) :=
    Units.isOpenMap_map hi.matrix_map.injective hi.matrix_map.isOpenMap
  exact ⟨hclosed.isCompact.image hc, ho _ hopen⟩

private theorem cube_inclusion_injective : Function.Injective (integerInclusion F v) := by
  intro g h he
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Subtype.val_injective
  exact congrArg (fun A : LocalGL2 F v => A i j) he
private theorem cube_Gamma_antitone {r s : ℕ} (hrs : r ≤ s) : Gamma F v s ≤ Gamma F v r := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g, ?_, rfl⟩
  apply (mem_integerCongruence_iff F v r g).mpr
  intro i j
  exact Ideal.pow_le_pow_right hrs ((mem_integerCongruence_iff F v s g).mp hg i j)

theorem Gamma_nhds_basis (m : ℕ) (hm : 1 ≤ m) :
    (nhds (1 : LocalGL2 F v)).HasBasis (fun r : ℕ => m ≤ r)
      (fun r => (Gamma F v r : Set (LocalGL2 F v))) := by
  have hinter : (⋂ n : ℕ, (Gamma F v (m + n) : Set (LocalGL2 F v))) = {1} := by
    apply Set.Subset.antisymm
    · intro g hg
      have hall : ∀ n, g ∈ Gamma F v (m + n) := Set.mem_iInter.mp hg
      obtain ⟨g₀, _, h₀⟩ := hall 0
      have hc : ∀ n, g₀ ∈ integerCongruence F v (m + n) := by
        intro n
        obtain ⟨g₁, hg₁, h₁⟩ := hall n
        have he : g₁ = g₀ := cube_inclusion_injective F v (h₁.trans h₀.symm)
        simpa [he] using hg₁
      have he : g₀ = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        have hz : g₀ i j - (1 : Matrix (Fin 2) (Fin 2) (LocalIntegers F v)) i j ∈
            (⨅ n : ℕ, maximalIdeal F v ^ n) := by
          rw [Ideal.mem_iInf]
          intro n
          exact Ideal.pow_le_pow_right (Nat.le_add_left n m)
            ((mem_integerCongruence_iff F v (m+n) g₀).mp (hc n) i j)
        rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal F v)
          (IsLocalRing.maximalIdeal.isMaximal (LocalIntegers F v)).ne_top] at hz
        exact sub_eq_zero.mp (Ideal.mem_bot.mp hz)
      simp [← h₀, he]
    · intro g hg
      have : g = 1 := Set.mem_singleton_iff.mp hg
      simp [this]
  apply Filter.hasBasis_iff.mpr
  intro U
  constructor
  · intro hU
    have hdir : Directed (fun x y : Set (LocalGL2 F v) => x ⊇ y)
        (fun n : ℕ => (Gamma F v (m+n) : Set (LocalGL2 F v))) := by
      intro a b
      refine ⟨max a b, ?_, ?_⟩
      · exact cube_Gamma_antitone F v (Nat.add_le_add_left (le_max_left _ _) _)
      · exact cube_Gamma_antitone F v (Nat.add_le_add_left (le_max_right _ _) _)
    have hU' : U ∈ nhdsSet (⋂ n : ℕ, (Gamma F v (m+n) : Set (LocalGL2 F v))) := by
      simpa [hinter] using hU
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hdir
      (fun n => (Gamma_compact_open F v (m+n) (hm.trans (Nat.le_add_right _ _))).1) hU'
    exact ⟨m+n, Nat.le_add_right _ _, hn⟩
  · rintro ⟨r, hr, hsub⟩
    exact Filter.mem_of_superset ((Gamma_compact_open F v r (hm.trans hr)).2.mem_nhds
      (Subgroup.one_mem _)) hsub

theorem deep_principal_units_and_matrix_charts :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ a ∈ principalUnitSet F v m, ∃ t : (LocalField F v)ˣ,
        ((t ^ 3 : (LocalField F v)ˣ) : LocalField F v) = a) ∧
      (nhds (1 : LocalGL2 F v)).HasBasis (fun r : ℕ => m ≤ r)
        (fun r => (Gamma F v r : Set (LocalGL2 F v))) ∧
      ∀ r : ℕ, m ≤ r →
        IsCompact (Gamma F v r : Set (LocalGL2 F v)) ∧
        IsOpen (Gamma F v r : Set (LocalGL2 F v)) ∧
        ∀ g ∈ Gamma F v r,
          (∀ i : Fin 2, ∃ t : (LocalField F v)ˣ,
            ((t ^ 3 : (LocalField F v)ˣ) : LocalField F v) = g i i) ∧
          Matrix.GeneralLinearGroup.det g ∈ cubes F v := by
  obtain ⟨m, hm, hc⟩ := principal_units_eventually_cubes F v
  refine ⟨m, hm, hc m le_rfl, Gamma_nhds_basis F v m hm, ?_⟩
  intro r hr
  obtain ⟨hcompact, hopen⟩ := Gamma_compact_open F v r (hm.trans hr)
  refine ⟨hcompact, hopen, ?_⟩
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have he := (mem_integerCongruence_iff F v r g₀).mp hg₀
  constructor
  · intro i
    apply hc r hr
    refine ⟨g₀ i i - 1, ?_, ?_⟩
    · simpa using he i i
    · simp [integerInclusion, Matrix.GeneralLinearGroup.map_apply]
  · have hd : (Matrix.GeneralLinearGroup.det g₀ : LocalIntegers F v) - 1 ∈
        maximalIdeal F v ^ r := by
      apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp
      have hk : Matrix.GeneralLinearGroup.map
          (Ideal.Quotient.mk (maximalIdeal F v ^ r)) g₀ = 1 := hg₀
      have hdet := congrArg Matrix.GeneralLinearGroup.det hk
      simpa [Matrix.GeneralLinearGroup.map_det] using
        congrArg (fun u : (LocalIntegers F v ⧸ maximalIdeal F v ^ r)ˣ =>
          (u : LocalIntegers F v ⧸ maximalIdeal F v ^ r)) hdet
    obtain ⟨t, ht⟩ := hc r hr (Matrix.GeneralLinearGroup.det
        (integerInclusion F v g₀) : LocalField F v) ⟨
      (Matrix.GeneralLinearGroup.det g₀ : LocalIntegers F v) - 1, hd, by
        simp [integerInclusion, Matrix.GeneralLinearGroup.map_det]⟩
    exact ⟨t, Units.ext ht⟩

end
end DedekindZetaZeroFree.KPLocalCube

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.CubicSexticArtinNormalization
section






open scoped NumberField Classical
open NumberField IsDedekindDomain ClassFieldTheory

namespace DedekindZetaZeroFree
namespace KPHilbert
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable (F : Type) [Field F] [NumberField F]

abbrev CFTSource (v : HeightOneSpectrum (𝓞 F)) := (HeightOneSpectrum.adicAbv F v).Completion

variable (v : HeightOneSpectrum (𝓞 F))

local instance : ValuativeRel (CFTSource F v) :=
  GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
local instance : IsNonarchimedeanLocalField (CFTSource F v) :=
  GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
local instance : CharZero (CFTSource F v) :=
  charZero_of_injective_algebraMap (algebraMap F (CFTSource F v)).injective

def cftSourceUnit (a : (v.adicCompletion F)ˣ) : (CFTSource F v)ˣ :=
  (Units.mapEquiv (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv.toMulEquiv).symm a

def cftSourceRoots (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty) :
    (primitiveRoots (n : ℕ) (CFTSource F v)).Nonempty := by
  obtain ⟨z, hz⟩ := hmu
  exact ⟨algebraMap F (CFTSource F v) z, (mem_primitiveRoots n.pos).2
    (((mem_primitiveRoots n.pos).1 hz).map_of_injective
      (algebraMap F (CFTSource F v)).injective)⟩

def cftSourceCoefficients (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty) :
    rootsOfUnity (n : ℕ) (CFTSource F v) ≃* rootsOfUnity (n : ℕ) (v.adicCompletion F) :=
  rootsOfUnityEquivOfRingEquiv (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv n
    (cftSourceRoots F v n hmu)

theorem B3_localSameCFT (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (a b : (v.adicCompletion F)ˣ) :
    finiteRootsThree F ζ hζ v (B3 F ζ hζ (Sum.inr v) a b) =
      finitePlaceAdicHilbertPairingFamily F 3 (rootsThree F ζ hζ) v
        (powerClass _ 3 b) (powerClass _ 3 a) := by
  rw [B3_canonical]
  change (finiteRootsThree F ζ hζ v)
    (NormalizedSymbolTransport.inverseTransport (finiteRootsThree F ζ hζ v)
      (finitePlaceAdicHilbertPairingFamily F 3 (rootsThree F ζ hζ) v) _ _) = _
  erw [NormalizedSymbolTransport.map_inverseTransport]
  have hs := (finitePlaceAdicHilbertPairingFamily_isLocallyHilbert
    F 3 (rootsThree F ζ hζ) v).2.1
  rw [hs]
  simp
  rfl

theorem finiteFamily_source (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (a b : (v.adicCompletion F)ˣ) :
    (cftSourceCoefficients F v n hmu).symm
      (finitePlaceAdicHilbertPairingFamily F n hmu v (powerClass _ n a) (powerClass _ n b)) =
    localHilbertPairing (CFTSource F v) n (Nat.cast_ne_zero.mpr n.ne_zero)
      (cftSourceRoots F v n hmu)
      (powerClass _ n (cftSourceUnit F v a)) (powerClass _ n (cftSourceUnit F v b)) := by
  unfold finitePlaceAdicHilbertPairingFamily
  rw [hilbertPairingOfRingEquiv_apply,
    powerClassGroupEquivOfRingEquiv_symm_powerClass,
    powerClassGroupEquivOfRingEquiv_symm_powerClass]
  exact (cftSourceCoefficients F v n hmu).symm_apply_apply _

end
end KPHilbert
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.DeterminantTwistedCocycle
section







namespace DedekindZetaZeroFree
namespace KubotaCocycleAlgebra

open KubotaRankTwo KubotaElementaryLastArgument

noncomputable def sigmaTwo
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M) (g h : GL2 K) : M :=
  tau K M B g h * B (det K g) (det K h) ^ 2

theorem determinantTwist_cocycle
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (g h k : GL2 K) :
    B (det K g) (det K h) ^ 2 * B (det K (g * h)) (det K k) ^ 2 =
      B (det K h) (det K k) ^ 2 * B (det K g) (det K (h * k)) ^ 2 := by
  simp only [map_mul, hL, hR, mul_pow]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem sigmaTwo_cocycle
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (hSt : ∀ (a : Kˣ) (ha : (a : K) ≠ 1),
      B a (Units.mk0 (1 - (a : K)) (sub_ne_zero.mpr (Ne.symm ha))) = 1)
    (g h k : GL2 K) :
    sigmaTwo K M B g h * sigmaTwo K M B (g * h) k =
      sigmaTwo K M B h k * sigmaTwo K M B g (h * k) := by
  have ht := KubotaThirdArgumentPropagation.tau_cocycle K M B hL hR hAlt hCub hSt g h k
  have hd := determinantTwist_cocycle K M B hL hR g h k
  unfold sigmaTwo
  calc
    (tau K M B g h * B (det K g) (det K h) ^ 2) *
        (tau K M B (g * h) k * B (det K (g * h)) (det K k) ^ 2) =
        (tau K M B g h * tau K M B (g * h) k) *
          (B (det K g) (det K h) ^ 2 * B (det K (g * h)) (det K k) ^ 2) := by ac_rfl
    _ = (tau K M B h k * tau K M B g (h * k)) *
          (B (det K h) (det K k) ^ 2 * B (det K g) (det K (h * k)) ^ 2) := by rw [ht, hd]
    _ = (tau K M B h k * B (det K h) (det K k) ^ 2) *
          (tau K M B g (h * k) * B (det K g) (det K (h * k)) ^ 2) := by ac_rfl

theorem sigmaTwo_one_left
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (g : GL2 K) : sigmaTwo K M B 1 g = 1 := by
  simp only [sigmaTwo, tau, one_mul, X_one, map_one, mul_one]
  rw [show X K g / X K g = 1 by exact div_self' _,
    KubotaDefectSymbolAlgebra.one_right K M B hR,
    KubotaDefectSymbolAlgebra.one_left K M B hL]
  simp

theorem sigmaTwo_one_right
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (g : GL2 K) : sigmaTwo K M B g 1 = 1 := by
  simp only [sigmaTwo, tau_one_right K M B hL g, map_one,
    KubotaDefectSymbolAlgebra.one_right K M B hR, one_pow, mul_one]

theorem sigmaTwo_n_mul_mul_n
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M) (g h : GL2 K) (t t' : K) :
    sigmaTwo K M B (n K t * g) (h * n K t') = sigmaTwo K M B g h := by
  simp only [sigmaTwo, tau_n_mul_mul_n, map_mul, det_n, one_mul, mul_one]

end KubotaCocycleAlgebra

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CubicLocalCoverAlgebra
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree
namespace KPLocalCover

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev LocalGL2 (v : KPHilbert.Place F) := KubotaRankTwo.GL2 (KPHilbert.Completion F v)

def sigmaTwo (v : KPHilbert.Place F) (g h : LocalGL2 F v) : rootsOfUnity 3 F :=
  KubotaElementaryLastArgument.tau (KPHilbert.Completion F v) (rootsOfUnity 3 F)
      (KPHilbert.B3 F ζ hζ v) g h *
    KPHilbert.B3 F ζ hζ v
      (KubotaRankTwo.det (KPHilbert.Completion F v) g)
      (KubotaRankTwo.det (KPHilbert.Completion F v) h) ^ 2

theorem sigmaTwo_cocycle (v : KPHilbert.Place F) (g h k : LocalGL2 F v) :
    sigmaTwo F ζ hζ v g h * sigmaTwo F ζ hζ v (g * h) k =
      sigmaTwo F ζ hζ v h k * sigmaTwo F ζ hζ v g (h * k) := by
  obtain ⟨hL, hR, _, hSt, _, hAlt⟩ := KPHilbert.B3_laws F ζ hζ v
  exact KubotaCocycleAlgebra.sigmaTwo_cocycle _ _ _ hL hR
    (fun a => (hAlt a).1)
    (fun a b => by
      apply Subtype.ext
      exact (KPHilbert.B3 F ζ hζ v a b).property)
    (fun a ha => hSt a _ (by simp)) g h k

@[simp] theorem sigmaTwo_one_left (v : KPHilbert.Place F) (g : LocalGL2 F v) :
    sigmaTwo F ζ hζ v 1 g = 1 := by
  exact KubotaCocycleAlgebra.sigmaTwo_one_left _ _ _
    (KPHilbert.B3_laws F ζ hζ v).1 (KPHilbert.B3_laws F ζ hζ v).2.1 g

@[simp] theorem sigmaTwo_one_right (v : KPHilbert.Place F) (g : LocalGL2 F v) :
    sigmaTwo F ζ hζ v g 1 = 1 := by
  exact KubotaCocycleAlgebra.sigmaTwo_one_right _ _ _
    (KPHilbert.B3_laws F ζ hζ v).1 (KPHilbert.B3_laws F ζ hζ v).2.1 g

structure CubicGL2Raw (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (v : KPHilbert.Place F) where
  g : LocalGL2 F v
  epsilon : rootsOfUnity 3 F

variable (v : KPHilbert.Place F)

def rawMul (x y : CubicGL2Raw F ζ hζ v) : CubicGL2Raw F ζ hζ v :=
  ⟨x.g * y.g, x.epsilon * y.epsilon * sigmaTwo F ζ hζ v x.g y.g⟩

def rawOne : CubicGL2Raw F ζ hζ v := ⟨1, 1⟩

def rawInv (x : CubicGL2Raw F ζ hζ v) : CubicGL2Raw F ζ hζ v :=
  ⟨x.g⁻¹, x.epsilon⁻¹ * (sigmaTwo F ζ hζ v x.g x.g⁻¹)⁻¹⟩

theorem rawMul_assoc (x y z : CubicGL2Raw F ζ hζ v) :
    rawMul F ζ hζ v (rawMul F ζ hζ v x y) z =
      rawMul F ζ hζ v x (rawMul F ζ hζ v y z) := by
  cases x with | mk gx ex =>
    cases y with | mk gy ey =>
      cases z with | mk gz ez =>
        unfold rawMul
        congr 1
        · exact mul_assoc _ _ _
        · simp only
          calc
            (ex * ey * sigmaTwo F ζ hζ v gx gy) * ez * sigmaTwo F ζ hζ v (gx * gy) gz =
                (ex * ey * ez) * (sigmaTwo F ζ hζ v gx gy * sigmaTwo F ζ hζ v (gx * gy) gz) := by ac_rfl
            _ = (ex * ey * ez) * (sigmaTwo F ζ hζ v gy gz * sigmaTwo F ζ hζ v gx (gy * gz)) := by rw [sigmaTwo_cocycle]
            _ = ex * (ey * ez * sigmaTwo F ζ hζ v gy gz) * sigmaTwo F ζ hζ v gx (gy * gz) := by ac_rfl

theorem rawOne_mul (x : CubicGL2Raw F ζ hζ v) :
    rawMul F ζ hζ v (rawOne F ζ hζ v) x = x := by
  cases x
  simp [rawMul, rawOne]

theorem rawMul_one (x : CubicGL2Raw F ζ hζ v) :
    rawMul F ζ hζ v x (rawOne F ζ hζ v) = x := by
  cases x
  simp [rawMul, rawOne]

theorem rawInv_mul_cancel (x : CubicGL2Raw F ζ hζ v) :
    rawMul F ζ hζ v (rawInv F ζ hζ v x) x = rawOne F ζ hζ v := by
  have hi : sigmaTwo F ζ hζ v x.g⁻¹ x.g = sigmaTwo F ζ hζ v x.g x.g⁻¹ := by
    have hc := sigmaTwo_cocycle F ζ hζ v x.g x.g⁻¹ x.g
    simpa using hc.symm
  cases x
  simp [rawMul, rawInv, rawOne, hi, mul_assoc, mul_left_comm, mul_comm]

instance rawGroup : Group (CubicGL2Raw F ζ hζ v) where
  mul := rawMul F ζ hζ v
  one := rawOne F ζ hζ v
  inv := rawInv F ζ hζ v
  mul_assoc := rawMul_assoc F ζ hζ v
  one_mul := rawOne_mul F ζ hζ v
  mul_one := rawMul_one F ζ hζ v
  inv_mul_cancel := rawInv_mul_cancel F ζ hζ v

@[simp] theorem mul_g (x y : CubicGL2Raw F ζ hζ v) :
    (x * y).g = x.g * y.g := rfl

@[simp] theorem mul_epsilon (x y : CubicGL2Raw F ζ hζ v) :
    (x * y).epsilon = x.epsilon * y.epsilon * sigmaTwo F ζ hζ v x.g y.g := rfl

@[simp] theorem one_g : (1 : CubicGL2Raw F ζ hζ v).g = 1 := rfl
@[simp] theorem one_epsilon : (1 : CubicGL2Raw F ζ hζ v).epsilon = 1 := rfl

@[simp] theorem inv_g (x : CubicGL2Raw F ζ hζ v) : (x⁻¹).g = x.g⁻¹ := rfl
@[simp] theorem inv_epsilon (x : CubicGL2Raw F ζ hζ v) :
    (x⁻¹).epsilon = x.epsilon⁻¹ * (sigmaTwo F ζ hζ v x.g x.g⁻¹)⁻¹ := rfl

def centralInjection : rootsOfUnity 3 F →* CubicGL2Raw F ζ hζ v where
  toFun epsilon := ⟨1, epsilon⟩
  map_one' := rfl
  map_mul' := by
    intro x y
    change CubicGL2Raw.mk 1 (x * y) = CubicGL2Raw.mk (1 * 1)
      (x * y * sigmaTwo F ζ hζ v 1 1)
    simp

def projection : CubicGL2Raw F ζ hζ v →* LocalGL2 F v where
  toFun x := x.g
  map_one' := rfl
  map_mul' := by intros; rfl

def sectionMap (g : LocalGL2 F v) : CubicGL2Raw F ζ hζ v := ⟨g, 1⟩

@[simp] theorem centralInjection_g (epsilon : rootsOfUnity 3 F) :
    (centralInjection F ζ hζ v epsilon).g = 1 := rfl
@[simp] theorem centralInjection_epsilon (epsilon : rootsOfUnity 3 F) :
    (centralInjection F ζ hζ v epsilon).epsilon = epsilon := rfl
@[simp] theorem projection_apply (x : CubicGL2Raw F ζ hζ v) :
    projection F ζ hζ v x = x.g := rfl
@[simp] theorem sectionMap_g (g : LocalGL2 F v) :
    (sectionMap F ζ hζ v g).g = g := rfl
@[simp] theorem sectionMap_epsilon (g : LocalGL2 F v) :
    (sectionMap F ζ hζ v g).epsilon = 1 := rfl

theorem centralInjection_injective : Function.Injective (centralInjection F ζ hζ v) := by
  intro a b h
  exact congrArg CubicGL2Raw.epsilon h

theorem projection_surjective : Function.Surjective (projection F ζ hζ v) := by
  intro g
  exact ⟨sectionMap F ζ hζ v g, rfl⟩

theorem centralInjection_range_le_center :
    (centralInjection F ζ hζ v).range ≤ Subgroup.center (CubicGL2Raw F ζ hζ v) := by
  rintro x ⟨z, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  change CubicGL2Raw.mk (y.g * 1) (y.epsilon * z * sigmaTwo F ζ hζ v y.g 1) =
    CubicGL2Raw.mk (1 * y.g) (z * y.epsilon * sigmaTwo F ζ hζ v 1 y.g)
  simp [mul_comm]

theorem sectionMap_mul (g h : LocalGL2 F v) :
    sectionMap F ζ hζ v g * sectionMap F ζ hζ v h =
      centralInjection F ζ hζ v (sigmaTwo F ζ hζ v g h) *
        sectionMap F ζ hζ v (g * h) := by
  change CubicGL2Raw.mk (g * h) (1 * 1 * sigmaTwo F ζ hζ v g h) =
    CubicGL2Raw.mk (1 * (g * h))
      (sigmaTwo F ζ hζ v g h * 1 * sigmaTwo F ζ hζ v 1 (g * h))
  simp

def complexSixthGenerator : ℂˣ :=
  Units.mk0 (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 6)) (Complex.exp_ne_zero _)

theorem exists_sixthExponent (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (z : rootsOfUnity 6 F) :
    ∃ i : ℕ, i < 6 ∧ (ζ ^ 2) ^ i = ((z : Fˣ) : F) := by
  apply (KPHilbert.primitive_six F ζ hζ).eq_pow_of_pow_eq_one
  exact congrArg (fun a : Fˣ => (a : F)) z.property

def sixthExponent (z : rootsOfUnity 6 F) : ℕ :=
  Classical.choose (exists_sixthExponent F ζ hζ z)

def coefficientValue (z : rootsOfUnity 6 F) : ℂˣ :=
  complexSixthGenerator ^ sixthExponent F ζ hζ z

private theorem sixthExponent_lt (z : rootsOfUnity 6 F) :
    sixthExponent F ζ hζ z < 6 :=
  (Classical.choose_spec (exists_sixthExponent F ζ hζ z)).1

private theorem sixthExponent_spec (z : rootsOfUnity 6 F) :
    (ζ ^ 2) ^ sixthExponent F ζ hζ z = ((z : Fˣ) : F) :=
  (Classical.choose_spec (exists_sixthExponent F ζ hζ z)).2

private theorem complexSixthGenerator_primitive :
    IsPrimitiveRoot (complexSixthGenerator : ℂˣ) 6 :=
  IsPrimitiveRoot.coe_units_iff.mp (by
    exact Complex.isPrimitiveRoot_exp 6 (by decide))

theorem coefficientValue_one : coefficientValue F ζ hζ 1 = 1 := by
  have he : sixthExponent F ζ hζ 1 = 0 :=
    (KPHilbert.primitive_six F ζ hζ).pow_inj
      (sixthExponent_lt F ζ hζ 1) (by decide)
      (by simpa using sixthExponent_spec F ζ hζ 1)
  simp [coefficientValue, he]

theorem coefficientValue_mul (x y : rootsOfUnity 6 F) :
    coefficientValue F ζ hζ (x * y) =
      coefficientValue F ζ hζ x * coefficientValue F ζ hζ y := by
  let i := sixthExponent F ζ hζ x
  let j := sixthExponent F ζ hζ y
  have hxy : sixthExponent F ζ hζ (x * y) = (i + j) % 6 := by
    apply (KPHilbert.primitive_six F ζ hζ).pow_inj
      (sixthExponent_lt F ζ hζ (x * y)) (Nat.mod_lt _ (by decide))
    rw [← pow_eq_pow_mod (i + j) (KPHilbert.primitive_six F ζ hζ).pow_eq_one]
    rw [pow_add, sixthExponent_spec F ζ hζ (x * y)]
    simp only [i, j, sixthExponent_spec F ζ hζ]
    rfl
  unfold coefficientValue
  rw [hxy, ← pow_eq_pow_mod (i + j) complexSixthGenerator_primitive.pow_eq_one, pow_add]

def coefficientEmbedding : rootsOfUnity 6 F →* ℂˣ where
  toFun := coefficientValue F ζ hζ
  map_one' := coefficientValue_one F ζ hζ
  map_mul' := coefficientValue_mul F ζ hζ

theorem coefficientEmbedding_injective : Function.Injective (coefficientEmbedding F ζ hζ) := by
  intro x y h
  have hi : sixthExponent F ζ hζ x = sixthExponent F ζ hζ y :=
    complexSixthGenerator_primitive.pow_inj
      (sixthExponent_lt F ζ hζ x) (sixthExponent_lt F ζ hζ y) h
  apply rootsOfUnity.coe_injective
  change ((x : Fˣ) : F) = ((y : Fˣ) : F)
  rw [← sixthExponent_spec F ζ hζ x, ← sixthExponent_spec F ζ hζ y, hi]

def threeToSix : rootsOfUnity 3 F →* rootsOfUnity 6 F where
  toFun z := ⟨(z : Fˣ), by
    change (z : Fˣ) ^ 6 = 1
    calc
      (z : Fˣ) ^ 6 = ((z : Fˣ) ^ 3) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [z.property, one_pow]⟩
  map_one' := rfl
  map_mul' := by intros; rfl

def genuineCharacter : rootsOfUnity 3 F →* ℂˣ :=
  (Units.map (starRingEnd ℂ).toMonoidHom).comp
    ((coefficientEmbedding F ζ hζ).comp (threeToSix F))

@[simp] theorem genuineCharacter_apply (z : rootsOfUnity 3 F) :
    (genuineCharacter F ζ hζ z : ℂ) =
      star (coefficientEmbedding F ζ hζ (threeToSix F z) : ℂ) := rfl

end
end KPLocalCover
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.DeepCongruenceSplitting
section







open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPDeepRawSplitting

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))

private lemma tau_chart (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c, B a (b * c) = B a b * B a c)
    (hS : ∀ a b : Kˣ, (a : K) + b = 1 → B a b = 1)
    (hC : ∀ a b : Kˣ, B (a ^ 3) b = 1 ∧ B a (b ^ 3) = 1)
    (hN : ∀ a : Kˣ, B a (-a) = 1)
    (g h : KubotaRankTwo.GL2 K)
    (hdiag : ∀ q ∈ ({g, h, g * h} : Set (KubotaRankTwo.GL2 K)),
      ∀ i : Fin 2, ∃ t : Kˣ, ((t ^ 3 : Kˣ) : K) = q i i)
    (hdet : ∃ t : Kˣ, t ^ 3 = KubotaRankTwo.det K g) :
    KubotaElementaryLastArgument.tau K M B g h = 1 := by
  classical
  let L (b : Kˣ) : Kˣ →* M := {
    toFun := fun a => B a b
    map_one' := by
      apply mul_left_cancel (a := B 1 b)
      simpa using (hL 1 1 b).symm
    map_mul' := fun a c => hL a c b }
  let R (a : Kˣ) : Kˣ →* M := {
    toFun := B a
    map_one' := by
      apply mul_left_cancel (a := B a 1)
      simpa using (hR a 1 1).symm
    map_mul' := hR a }
  have hDL (a b c : Kˣ) : B (a / b) c = B a c / B b c := map_div (L c) a b
  have hDR (a b c : Kˣ) : B a (b / c) = B a b / B a c := map_div (R a) b c
  have hIL (a b : Kˣ) : B a⁻¹ b = (B a b)⁻¹ := map_inv (L b) a
  have hIR (a b : Kˣ) : B a b⁻¹ = (B a b)⁻¹ := map_inv (R a) b
  have h1L (b : Kˣ) : B 1 b = 1 := (L b).map_one
  have h1R (a : Kˣ) : B a 1 = 1 := (R a).map_one
  obtain ⟨ta, hta⟩ := hdiag h (by simp) 0
  obtain ⟨td, htd⟩ := hdiag g (by simp) 1
  let A : Kˣ := ta ^ 3
  let D : Kˣ := td ^ 3
  have hA : (A : K) = h 0 0 := hta
  have hD : (D : K) = g 1 1 := htd
  have hAL (b : Kˣ) : B A b = 1 := (hC ta b).1
  have hAR (a : Kˣ) : B a A = 1 := (hC a ta).2
  have hDL' (b : Kˣ) : B D b = 1 := (hC td b).1
  have hDR' (a : Kˣ) : B a D = 1 := (hC a td).2
  obtain ⟨te, hte⟩ := hdet
  have hER (a : Kˣ) : B a (KubotaRankTwo.det K g) = 1 := by
    rw [← hte]; exact (hC a te).2
  have hentry : (g * h : KubotaRankTwo.GL2 K) 1 0 = g 1 0 * h 0 0 + g 1 1 * h 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hXval (q : KubotaRankTwo.GL2 K) :
      ((KubotaRankTwo.X K q : Kˣ) : K) =
        if q 1 0 = 0 then q 1 1 else q 1 0 := by
    rfl
  have hXcube (q : KubotaRankTwo.GL2 K)
      (hq : q ∈ ({g, h, g * h} : Set (KubotaRankTwo.GL2 K))) (hz : q 1 0 = 0) :
      ∃ t : Kˣ, t ^ 3 = KubotaRankTwo.X K q := by
    obtain ⟨t, ht⟩ := hdiag q hq 1
    refine ⟨t, Units.ext ?_⟩
    rw [hXval, if_pos hz]
    exact ht
  unfold KubotaElementaryLastArgument.tau
  have htwist (a b c : Kˣ) : B a (b / (c * KubotaRankTwo.det K g)) = B a (b / c) := by
    rw [hDR a b, hR, hER, mul_one, ← hDR]
  rw [htwist]
  by_cases hc : g 1 0 = 0
  · obtain ⟨t, ht⟩ := hXcube g (by simp) hc
    by_cases hf : h 1 0 = 0
    · have hz : (g * h : KubotaRankTwo.GL2 K) 1 0 = 0 := by rw [hentry, hc, hf]; ring
      obtain ⟨s, hs⟩ := hXcube (g * h) (by simp) hz
      rw [hDL, ← hs, ← ht, (hC s _).1, (hC t _).1, one_div, inv_one]
    · have hz : (g * h : KubotaRankTwo.GL2 K) 1 0 ≠ 0 := by
        rw [hentry, hc, zero_mul, zero_add, ← hD]
        exact mul_ne_zero D.ne_zero hf
      have hX : KubotaRankTwo.X K (g * h) = D * KubotaRankTwo.X K h := by
        apply Units.ext
        rw [Units.val_mul, hXval, hXval, if_neg hf, if_neg hz]
        rw [hentry, hc, zero_mul, zero_add, hD]
      rw [hX, mul_div_cancel_right, hDR']
  · by_cases hf : h 1 0 = 0
    · have hz : (g * h : KubotaRankTwo.GL2 K) 1 0 ≠ 0 := by
        rw [hentry, hf, mul_zero, add_zero, ← hA]
        exact mul_ne_zero hc A.ne_zero
      have hX : KubotaRankTwo.X K (g * h) = KubotaRankTwo.X K g * A := by
        apply Units.ext
        rw [Units.val_mul, hXval, hXval, if_neg hc, if_neg hz]
        rw [hentry, hf, mul_zero, add_zero, hA]
      rw [hX, mul_div_cancel_left, hAL]
    · by_cases hz : (g * h : KubotaRankTwo.GL2 K) 1 0 = 0
      · obtain ⟨s, hs⟩ := hXcube (g * h) (by simp) hz
        have hrel : KubotaRankTwo.X K h = -(KubotaRankTwo.X K g) * A / D := by
          apply Units.ext
          simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_neg,
            hXval, if_neg hc, if_neg hf, hA, hD]
          apply (eq_div_iff (show g 1 1 ≠ 0 from hD ▸ D.ne_zero)).2
          have he := hentry.symm.trans hz
          rw [hD] at *
          linear_combination he
        rw [hDL, ← hs, (hC s _).1, one_div, hDR, (hC _ s).2, one_div]
        rw [hrel, hDR, hR, hDR', hAR, hN]
        simp
      · let U : Kˣ := KubotaRankTwo.X K g * A
        let V : Kˣ := D * KubotaRankTwo.X K h
        let S : Kˣ := KubotaRankTwo.X K (g * h)
        have hsum : (U : K) + (V : K) = (S : K) := by
          change ((KubotaRankTwo.X K g : Kˣ) : K) * (A : K) + (D : K) * ((KubotaRankTwo.X K h : Kˣ) : K) = ((KubotaRankTwo.X K (g * h) : Kˣ) : K)
          rw [hXval, hXval, hXval, if_neg hc, if_neg hf, if_neg hz, hA, hD]
          exact hentry.symm
        have hst : B (U / S) (V / S) = 1 := by
          apply hS
          simp only [Units.val_div_eq_div_val, ← add_div, hsum]
          exact div_self S.ne_zero
        have hsti : B (S / U) (S / V) = 1 := by
          have he : B (U / S)⁻¹ (V / S)⁻¹ = 1 := by rw [hIL, hIR, hst]; simp
          simpa only [inv_div] using he
        have he : B (S / U) (S / V) =
            B (S / KubotaRankTwo.X K g) (S / KubotaRankTwo.X K h) := by
          simp only [U, V, hDL, hDR, hL, hR, hAL, hAR, hDL', hDR', mul_one, one_mul, div_one]
        exact he ▸ hsti

theorem sigmaTwo_eq_one_on_Gamma (r : ℕ)
    (hcharts : ∀ g ∈ KPLocalCube.Gamma F v r,
      (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
        ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
          KPLocalCube.LocalField F v) = g i i) ∧
      Matrix.GeneralLinearGroup.det g ∈ KPLocalCube.cubes F v)
    (g h : KPLocalCube.LocalGL2 F v)
    (hg : g ∈ KPLocalCube.Gamma F v r)
    (hh : h ∈ KPLocalCube.Gamma F v r) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g h = 1 := by
  classical
  let K := KPLocalCube.LocalField F v
  let B := KPHilbert.B3 F ζ hζ (Sum.inr v)
  obtain ⟨hL, hR, _hSkew, hStein, hC, hNeg⟩ :=
    KPHilbert.B3_laws F ζ hζ (Sum.inr v)
  have hdiag : ∀ q ∈ ({g, h, g * h} : Set (KubotaRankTwo.GL2 K)),
      ∀ i : Fin 2, ∃ t : Kˣ, ((t ^ 3 : Kˣ) : K) = q i i := by
    intro q hq i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with hq | hq | hq
    · subst q; exact (hcharts g hg).1 i
    · subst q; exact (hcharts h hh).1 i
    · subst q; exact (hcharts (g * h) (mul_mem hg hh)).1 i
  obtain ⟨t, ht⟩ := (hcharts g hg).2
  have hdet : ∃ t : Kˣ, t ^ 3 = KubotaRankTwo.det K g := ⟨t, ht⟩
  dsimp only [KPLocalCover.sigmaTwo]
  rw [tau_chart K (rootsOfUnity 3 F) B hL hR hStein hC
    (fun a => (hNeg a).2.2) g h hdiag hdet]
  have ht' : t ^ 3 = KubotaRankTwo.det K g := ht
  have he := (hC t (KubotaRankTwo.det K h)).1
  rw [ht'] at he
  rw [he, one_pow, one_mul]

theorem raw_section_splitting (r : ℕ)
    (hsigma : ∀ g ∈ KPLocalCube.Gamma F v r,
      ∀ h ∈ KPLocalCube.Gamma F v r,
        KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g h = 1) :
    ∃ s : KPLocalCube.Gamma F v r →*
        KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v),
      (∀ g, s g = KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g.val) ∧
      Function.Injective s ∧
      (KPLocalCover.projection F ζ hζ (Sum.inr v)).comp s =
        (KPLocalCube.Gamma F v r).subtype := by
  let s : KPLocalCube.Gamma F v r →*
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) := {
    toFun := fun g => KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g.val
    map_one' := by rfl
    map_mul' := by
      intro g h
      change (⟨g.val * h.val, (1 : rootsOfUnity 3 F)⟩ :
          KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) =
        ⟨g.val * h.val,
          1 * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g.val h.val⟩
      rw [hsigma g g.property h h.property, one_mul, one_mul]
  }
  refine ⟨s, (fun _ => rfl), ?_, ?_⟩
  · intro g h heq
    apply Subtype.ext
    exact congrArg (fun x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) => x.g) heq
  · ext g
    rfl

theorem deep_raw_splitting :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ a ∈ KPLocalCube.principalUnitSet F v m,
        ∃ t : (KPLocalCube.LocalField F v)ˣ,
          ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
            KPLocalCube.LocalField F v) = a) ∧
      ∀ r : ℕ, m ≤ r →
        (∀ g ∈ KPLocalCube.Gamma F v r,
          (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
            ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
              KPLocalCube.LocalField F v) = g i i) ∧
          Matrix.GeneralLinearGroup.det g ∈ KPLocalCube.cubes F v) ∧
        (∀ g ∈ KPLocalCube.Gamma F v r,
          ∀ h ∈ KPLocalCube.Gamma F v r,
            KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g h = 1) ∧
        ∃ s : KPLocalCube.Gamma F v r →*
            KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v),
          (∀ g, s g = KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g.val) ∧
          Function.Injective s ∧
          (KPLocalCover.projection F ζ hζ (Sum.inr v)).comp s =
            (KPLocalCube.Gamma F v r).subtype := by
  obtain ⟨m, hm, hcubes, _hbasis, hdeep⟩ :=
    KPLocalCube.deep_principal_units_and_matrix_charts F v
  refine ⟨m, hm, hcubes, ?_⟩
  intro r hr
  obtain ⟨_hcompact, _hopen, hcharts⟩ := hdeep r hr
  have hsigma : ∀ g ∈ KPLocalCube.Gamma F v r,
      ∀ h ∈ KPLocalCube.Gamma F v r,
        KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g h = 1 := by
    intro g hg h hh
    exact sigmaTwo_eq_one_on_Gamma F ζ hζ v r hcharts g h hg hh
  exact ⟨hcharts, hsigma, raw_section_splitting F ζ hζ v r hsigma⟩

end
end DedekindZetaZeroFree.KPDeepRawSplitting

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.TameCompact.CorrectionAndDeterminantTwist
section








open scoped NumberField ValuativeRel Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPTameCompact

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))

abbrev K := KPLocalCube.LocalField F v

abbrev O := KPLocalCube.LocalIntegers F v

abbrev p := KPLocalCube.maximalIdeal F v

abbrev K0 := KPLocalCube.IntegerGL2 F v

abbrev inclusion : K0 F v →* Matrix.GeneralLinearGroup (Fin 2) (K F v) :=
  KPLocalCube.integerInclusion F v

theorem inclusion_injective : Function.Injective (inclusion F v) := by
  intro x y h
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (K F v) => g i j) h

abbrev a (g : K0 F v) : K F v := (g 0 0 : K F v)
abbrev b (g : K0 F v) : K F v := (g 0 1 : K F v)
abbrev c (g : K0 F v) : K F v := (g 1 0 : K F v)
abbrev d (g : K0 F v) : K F v := (g 1 1 : K F v)

abbrev Δ (g : K0 F v) : K F v :=
  (Matrix.GeneralLinearGroup.det (inclusion F v g) : K F v)

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hv : ringChar (O F v ⧸ p F v) ≠ 3)

abbrev unitInclusion : (O F v)ˣ →* (K F v)ˣ :=
  KPHilbert.integerUnitInclusion F v

omit hv

def active (g : K0 F v) : Prop :=
  c F v g ≠ 0 ∧ d F v g ≠ 0 ∧ ‖c F v g‖ < 1

def kappa (g : K0 F v) : rootsOfUnity 3 F :=
  if hc : c F v g ≠ 0 then
    if hd : d F v g ≠ 0 then
      if _hn : ‖c F v g‖ < 1 then
        KPHilbert.B3 F ζ hζ (Sum.inr v)
          (Units.mk0 (c F v g) hc)
          (Units.mk0 (d F v g / Δ F v g)
            (div_ne_zero hd (Matrix.GeneralLinearGroup.det_ne_zero (inclusion F v g))))
      else 1
    else 1
  else 1

local instance preludeValuativeRel : ValuativeRel (K F v) := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
local instance preludeLocalField : IsNonarchimedeanLocalField (K F v) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v

section TameSymbolCalculus

 local instance tamePreludeKValuativeRel : ValuativeRel (K F v) := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
 local instance tamePreludeKLocalField : IsNonarchimedeanLocalField (K F v) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
 local instance tamePreludeSourceValuativeRel : ValuativeRel (KPHilbert.CFTSource F v) := GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
 local instance tamePreludeSourceLocalField : IsNonarchimedeanLocalField (KPHilbert.CFTSource F v) := GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
private lemma three_unit (hv : ringChar (O F v ⧸ p F v) ≠ 3) : IsUnit (3 : O F v) := by
  letI : Nontrivial (O F v ⧸ p F v) := Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal (O F v)).ne_top
  letI : (p F v).IsMaximal := IsLocalRing.maximalIdeal.isMaximal (O F v)
  let q := Ideal.Quotient.mk (p F v)
  letI : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  apply isUnit_of_map_unit q
  letI : Field (O F v ⧸ p F v) := Ideal.Quotient.field (p F v)
  apply isUnit_iff_ne_zero.mpr
  simpa only [q, map_ofNat, Nat.cast_ofNat] using CharP.cast_ne_zero_of_ne_of_prime (O F v ⧸ p F v) Nat.prime_three hv

 lemma source_order (x y : KPHilbert.CFTSource F v) :
    ValuativeRel.valuation (KPHilbert.CFTSource F v) x ≤ ValuativeRel.valuation (KPHilbert.CFTSource F v) y ↔ ‖x‖ ≤ ‖y‖ := by
  change ValuativeRel.ValueGroupWithZero.mk x 1 ≤ ValuativeRel.ValueGroupWithZero.mk y 1 ↔ _
  rw [ValuativeRel.ValueGroupWithZero.mk_le_mk]
  simp only [Submonoid.coe_one, mul_one]
  change NormedField.valuation x ≤ NormedField.valuation y ↔ _
  simp only [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm]

 def sourceIntegerMap : O F v →+* (ValuativeRel.valuation (KPHilbert.CFTSource F v)).integer :=
  ((relativeFinitePlaceCompletionAlgEquiv v).symm.toRingHom.comp (O F v).subtype).codRestrict _ (by
    intro x
    rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation (KPHilbert.CFTSource F v)), source_order, norm_one]
    change ‖(relativeFinitePlaceCompletionAlgEquiv v).symm (x : K F v)‖ ≤ 1
    rw [relativeFinitePlaceCompletionAlgEquiv_symm_norm]
    letI : (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
    have hn : ‖(x : K F v)‖ ≤ ‖(1 : K F v)‖ := by
      rw [Valued.toNormedField.norm_le_iff]
      rw [← Valuation.Compatible.vle_iff_le, Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation (K F v))]
      simpa only [map_one, Valuation.mem_integer_iff] using x.property
    simpa only [norm_one] using hn)

private lemma source_three (hv : ringChar (O F v ⧸ p F v) ≠ 3) :
    ValuativeRel.valuation (KPHilbert.CFTSource F v) (3 : KPHilbert.CFTSource F v) = 1 := by
  have hu := (three_unit F v hv).map (sourceIntegerMap F v)
  have h := (Valuation.integer.integers (ValuativeRel.valuation (KPHilbert.CFTSource F v))).isUnit_iff_valuation_eq_one.mp hu
  change ValuativeRel.valuation (KPHilbert.CFTSource F v) (((sourceIntegerMap F v) 3 : (ValuativeRel.valuation (KPHilbert.CFTSource F v)).integer) : KPHilbert.CFTSource F v) = 1 at h
  norm_num only [map_ofNat, Nat.cast_ofNat, Subring.coe_natCast] at h
  exact h

private lemma source_unit (u : (O F v)ˣ) :
  KPHilbert.cftSourceUnit F v (unitInclusion F v u) =
    LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits (KPHilbert.CFTSource F v) (Units.map (sourceIntegerMap F v).toMonoidHom u) := by
  apply Units.ext
  rfl

open Polynomial in
private lemma congruent_cube (hv : ringChar (O F v ⧸ p F v) ≠ 3)
    (u u' : (O F v)ˣ)
    (heq : Ideal.Quotient.mk (p F v) (u : O F v) = Ideal.Quotient.mk (p F v) (u' : O F v)) :
    ∃ t : (K F v)ˣ, t ^ 3 = unitInclusion F v u / unitInclusion F v u' := by
  letI : HenselianRing (O F v) (p F v) := (LocalFieldTheory.localCompleteDVF (K F v)).henselianRing
  let q := Ideal.Quotient.mk (p F v)
  let z := u / u'
  have hr : q (z : O F v) = 1 := by
    have hu : Units.map q.toMonoidHom u = Units.map q.toMonoidHom u' := Units.ext heq
    have hz : Units.map q.toMonoidHom z = 1 := by rw [show z = u / u' from rfl, _root_.map_div, hu, div_self']
    exact congrArg Units.val hz
  let P : (O F v)[X] := X ^ 3 - C (z : O F v)
  have hm : P.Monic := by
    apply monic_X_pow_sub
    simp
  have he : P.eval 1 ∈ p F v := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (P.eval 1) = 0
    simp only [P, eval_sub, eval_pow, eval_X, one_pow, eval_C, map_sub, map_one, hr, sub_self]
  have hd : IsUnit (q (P.derivative.eval 1)) := by
    have h : P.derivative.eval 1 = (3 : O F v) := by simp [P, derivative_sub, derivative_pow]
    rw [h]
    exact (three_unit F v hv).map q
  obtain ⟨w, hw, hwp⟩ := HenselianRing.is_henselian P hm 1 he hd
  have hw3 : w ^ 3 = (z : O F v) := by simpa only [IsRoot, P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hw
  have hwn : (w : K F v) ≠ 0 := by
    intro hw0
    have wz : w = 0 := Subtype.val_injective hw0
    have hz : (z : O F v) = 0 := by simpa only [wz, zero_pow (by decide : (3 : ℕ) ≠ 0)] using hw3.symm
    exact z.ne_zero hz
  refine ⟨Units.mk0 (w : K F v) hwn, ?_⟩
  apply Units.ext
  change (w : K F v) ^ 3 = _
  have hf := congrArg (fun x : O F v => (x : K F v)) hw3
  rw [← _root_.map_div]
  exact hf

include hv

theorem B3_units (u u' : (O F v)ˣ) :
    KPHilbert.B3 F ζ hζ (Sum.inr v)
      (unitInclusion F v u) (unitInclusion F v u') = 1 := by
  apply (KPHilbert.finiteRootsThree F ζ hζ v).injective
  rw [KPHilbert.B3_localSameCFT, map_one]
  apply (KPHilbert.cftSourceCoefficients F v 3 (KPHilbert.rootsThree F ζ hζ)).symm.injective
  erw [KPHilbert.finiteFamily_source]
  erw [map_one, ClassFieldTheory.localHilbertPairing_powerClass]
  unfold ClassFieldTheory.localHilbertSymbol
  erw [source_unit, source_unit]
  have h := LocalClassFieldTheory.Kummer.localHilbertSymbol_integerUnit_integerUnit_eq_one
    (KPHilbert.CFTSource F v) 3 (source_three F v hv) (KPHilbert.cftSourceRoots F v 3 (KPHilbert.rootsThree F ζ hζ))
    (Units.map (sourceIntegerMap F v).toMonoidHom u') (Units.map (sourceIntegerMap F v).toMonoidHom u)
  erw [h]
  exact map_one _

theorem B3_congruent_right (x : (K F v)ˣ) (u u' : (O F v)ˣ)
    (heq : (Ideal.Quotient.mk (p F v)) (u : O F v) =
      (Ideal.Quotient.mk (p F v)) (u' : O F v)) :
    KPHilbert.B3 F ζ hζ (Sum.inr v) x (unitInclusion F v u) =
      KPHilbert.B3 F ζ hζ (Sum.inr v) x (unitInclusion F v u') := by
  obtain ⟨t, ht⟩ := congruent_cube F v hv u u' heq
  have hu : unitInclusion F v u = t ^ 3 * unitInclusion F v u' := by rw [ht]; simp
  rw [hu, (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1,
    ((KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.1 x t).2, one_mul]

end TameSymbolCalculus

private lemma val_norm_le (x y : K F v) :
    ValuativeRel.valuation (K F v) x ≤ ValuativeRel.valuation (K F v) y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.Compatible.vle_iff_le]
  change Valued.v x ≤ Valued.v y ↔ _
  exact (Valued.toNormedField.norm_le_iff).symm
private lemma unit_norm (u : (O F v)ˣ) : ‖((u : O F v) : K F v)‖ = 1 := by
  have h := (Valuation.integer.integers (ValuativeRel.valuation (K F v))).valuation_unit u
  change ValuativeRel.valuation (K F v) ((u : O F v) : K F v) = 1 at h
  apply le_antisymm
  · simpa only [norm_one] using (val_norm_le F v _ 1).mp (by simpa only [map_one] using h.le)
  · simpa only [norm_one] using (val_norm_le F v 1 _).mp (by simpa only [map_one] using h.ge)
private lemma unit_iff_norm (x : O F v) : IsUnit x ↔ ‖(x : K F v)‖ = 1 := by
  have heq := (Valuation.integer.integers (ValuativeRel.valuation (K F v))).isUnit_iff_valuation_eq_one (x := x)
  change IsUnit x ↔ ValuativeRel.valuation (K F v) (x : K F v) = 1 at heq
  rw [heq, le_antisymm_iff]
  simp only [← map_one (ValuativeRel.valuation (K F v)), val_norm_le, norm_one]
  exact le_antisymm_iff.symm
private lemma small_mem (x : O F v) (h : ‖(x : K F v)‖ < 1) : x ∈ p F v := by
  change x ∈ IsLocalRing.maximalIdeal (O F v)
  rw [IsLocalRing.mem_maximalIdeal]
  change ¬IsUnit x
  rw [unit_iff_norm]
  exact ne_of_lt h

theorem det_norm_and_entries (g : K0 F v) :
    ‖Δ F v g‖ = 1 ∧ ∀ i j : Fin 2, ‖(g i j : K F v)‖ ≤ 1 := by
  constructor
  · change ‖(Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (O F v).subtype g) : K F v)‖ = 1
    rw [Matrix.GeneralLinearGroup.map_det]
    exact unit_norm F v _
  · intro i j
    simpa only [norm_one] using (val_norm_le F v (g i j : K F v) 1).mp (by simpa only [map_one, Valuation.mem_integer_iff] using (g i j).property)

theorem diagonal_units (g : K0 F v) (hc : ‖c F v g‖ < 1) :
    IsUnit (g 0 0 : O F v) ∧ IsUnit (g 1 1 : O F v) ∧
      a F v g ≠ 0 ∧ d F v g ≠ 0 := by
  let q := Ideal.Quotient.mk (p F v)
  letI : Nontrivial (O F v ⧸ p F v) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal (O F v)).ne_top
  letI : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hcz : q (g 1 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    change g 1 0 ∈ IsLocalRing.maximalIdeal (O F v)
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬IsUnit (g 1 0)
    rw [unit_iff_norm]
    exact ne_of_lt hc)
  have hdet : q (g 0 0) * q (g 1 1) = q (Matrix.GeneralLinearGroup.det g : O F v) := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hcz]
  have hu : IsUnit (q (g 0 0) * q (g 1 1)) := by
    rw [hdet]
    exact (Matrix.GeneralLinearGroup.det g).isUnit.map q
  have hau := isUnit_of_map_unit q (g 0 0) (IsUnit.mul_iff.mp hu).1
  have hdu := isUnit_of_map_unit q (g 1 1) (IsUnit.mul_iff.mp hu).2
  refine ⟨hau, hdu, ?_, ?_⟩
  · exact (hau.map (O F v).subtype).ne_zero
  · exact (hdu.map (O F v).subtype).ne_zero

theorem diagonal_reduction (g : K0 F v) (hc : ‖c F v g‖ < 1) :
    ∃ u u' : (O F v)ˣ,
      (unitInclusion F v u : K F v) = d F v g / Δ F v g ∧
      (unitInclusion F v u' : K F v) = (a F v g)⁻¹ ∧
      (Ideal.Quotient.mk (p F v)) (u : O F v) =
        (Ideal.Quotient.mk (p F v)) (u' : O F v) := by
  let au := (diagonal_units F v g hc).1.unit
  let du := (diagonal_units F v g hc).2.1.unit
  let D := Matrix.GeneralLinearGroup.det g
  refine ⟨du / D, au⁻¹, ?_, ?_, ?_⟩
  · rw [map_div, Units.val_div_eq_div_val]
    change ((du : O F v) : K F v) / ((D : O F v) : K F v) = _
    have hd : ((du : O F v) : K F v) = d F v g := congrArg Subtype.val (IsUnit.unit_spec _)
    have hD : ((D : O F v) : K F v) = Δ F v g := by
      change _ = (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (O F v).subtype g) : K F v)
      rw [Matrix.GeneralLinearGroup.map_det]
      rfl
    rw [hd, hD]
  · change (((Units.map (O F v).subtype.toMonoidHom au)⁻¹ : (K F v)ˣ) : K F v) = _
    simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe]
    congr 1
  · let q := Ideal.Quotient.mk (p F v)
    have hcz : q (g 1 0) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact small_mem F v (g 1 0) hc
    have hdet : q (D : O F v) = q (au : O F v) * q (du : O F v) := by
      simp [D, au, du, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hcz]
    have he : Units.map q.toMonoidHom D = Units.map q.toMonoidHom au * Units.map q.toMonoidHom du := by
      apply Units.ext
      exact hdet
    have hu : Units.map q.toMonoidHom (du / D) = Units.map q.toMonoidHom (au⁻¹) := by
      rw [map_div, map_inv, he]
      simp [div_eq_mul_inv, mul_comm]
    exact congrArg Units.val hu

include hv

theorem kappa_active (g : K0 F v)
    (hc : c F v g ≠ 0) (hsmall : ‖c F v g‖ < 1) :
    kappa F v ζ hζ g =
      KPHilbert.B3 F ζ hζ (Sum.inr v)
        (Units.mk0 (c F v g) hc)
        (Units.mk0 (a F v g)⁻¹
          (inv_ne_zero (diagonal_units F v g hsmall).2.2.1)) := by
  have hd := (diagonal_units F v g hsmall).2.2.2
  obtain ⟨u, u', hu, hu', heq⟩ := diagonal_reduction F v g hsmall
  simp only [kappa, dif_pos hc, dif_pos hd, dif_pos hsmall]
  have huU : unitInclusion F v u = Units.mk0 (d F v g / Δ F v g)
      (div_ne_zero hd (Matrix.GeneralLinearGroup.det_ne_zero (inclusion F v g))) :=
    Units.ext hu
  have huU' : unitInclusion F v u' = Units.mk0 (a F v g)⁻¹
      (inv_ne_zero (diagonal_units F v g hsmall).2.2.1) := Units.ext hu'
  rw [← huU, ← huU']
  exact B3_congruent_right F v ζ hζ hv _ u u' heq

omit hv

theorem kappa_zero (g : K0 F v) (hc : c F v g = 0) :
    kappa F v ζ hζ g = 1 := by
  simp [kappa, hc]

theorem kappa_norm_one (g : K0 F v) (hc : ‖c F v g‖ = 1) :
    kappa F v ζ hζ g = 1 := by
  simp [kappa, hc.not_lt]

include hv

theorem det_twist_trivial (g h : K0 F v) :
    KPHilbert.B3 F ζ hζ (Sum.inr v)
      (Matrix.GeneralLinearGroup.det (inclusion F v g))
      (Matrix.GeneralLinearGroup.det (inclusion F v h)) ^ 2 = 1 := by
  have hg : Matrix.GeneralLinearGroup.det (inclusion F v g) =
      unitInclusion F v (Matrix.GeneralLinearGroup.det g) := by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (O F v).subtype g) = _
    rw [Matrix.GeneralLinearGroup.map_det]
    rfl
  have hh : Matrix.GeneralLinearGroup.det (inclusion F v h) =
      unitInclusion F v (Matrix.GeneralLinearGroup.det h) := by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (O F v).subtype h) = _
    rw [Matrix.GeneralLinearGroup.map_det]
    rfl
  rw [hg, hh, B3_units F v ζ hζ hv]
  simp

end
end DedekindZetaZeroFree.KPTameCompact

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.DeepCongruenceConjugationCompatibility
section






open scoped NumberField
open NumberField IsDedekindDomain Topology

namespace DedekindZetaZeroFree.KPDeepConjugationGerms

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))

private lemma d_inv (a b : (KPLocalCube.LocalField F v)ˣ) :
    (KubotaRankTwo.d (KPLocalCube.LocalField F v) a b)⁻¹ =
      KubotaRankTwo.d (KPLocalCube.LocalField F v) a⁻¹ b⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.coe_d, Matrix.mul_apply, Fin.sum_univ_two]

private lemma X_continuousAt_open (g : KPLocalCube.LocalGL2 F v)
    (hg : g 1 0 ≠ 0) : ContinuousAt (KubotaRankTwo.X (KPLocalCube.LocalField F v)) g := by
  have hc : Continuous (fun k : KPLocalCube.LocalGL2 F v => k 1 0) :=
    by fun_prop
  have he : ∀ᶠ k in 𝓝 g, k 1 0 ≠ 0 := hc.continuousAt.eventually_ne hg
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  have hh : (fun k => ((KubotaRankTwo.X (KPLocalCube.LocalField F v) k :
        (KPLocalCube.LocalField F v)ˣ) : KPLocalCube.LocalField F v)) =ᶠ[𝓝 g]
        (fun k => k 1 0) := by
    filter_upwards [he] with k hk
    simp [KubotaRankTwo.X, KubotaRankTwo.x, hk]
  exact hc.continuousAt.congr hh.symm

private lemma cubes_nhds (m : ℕ) (hm : 1 ≤ m)
    (hcharts : ∀ k ∈ KPLocalCube.Gamma F v m,
      (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
        ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
          KPLocalCube.LocalField F v) = k i i) ∧
      Matrix.GeneralLinearGroup.det k ∈ KPLocalCube.cubes F v) :
    (KPLocalCube.cubes F v : Set (KPLocalCube.LocalField F v)ˣ) ∈ 𝓝 1 := by
  have hc : Continuous (fun t : (KPLocalCube.LocalField F v)ˣ =>
      KubotaRankTwo.d (KPLocalCube.LocalField F v) t 1) := by
    rw [Units.continuous_iff]
    constructor
    · apply continuous_pi; intro i
      apply continuous_pi; intro j
      fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.coe_d] <;> fun_prop
    · apply continuous_pi; intro i
      apply continuous_pi; intro j
      simp_rw [d_inv F v]
      fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.coe_d] <;> try exact continuous_const
      exact Units.continuous_val.inv₀ (fun u => u.ne_zero)
  have ho := (KPLocalCube.Gamma_compact_open F v m hm).2
  have hone : KubotaRankTwo.d (KPLocalCube.LocalField F v) 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.coe_d]
  have he : ∀ᶠ t in 𝓝 (1 : (KPLocalCube.LocalField F v)ˣ),
      KubotaRankTwo.d (KPLocalCube.LocalField F v) t 1 ∈ KPLocalCube.Gamma F v m :=
    hc.continuousAt.preimage_mem_nhds (by rw [hone]; exact ho.mem_nhds (Subgroup.one_mem _))
  filter_upwards [he] with t ht
  obtain ⟨u, hu⟩ := (hcharts _ ht).1 0
  exact ⟨u, Units.ext (by simpa [KubotaRankTwo.coe_d] using hu)⟩

private lemma lift_conjugation (g k : KPLocalCube.LocalGL2 F v)
    (hs : KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g *
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k *
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g)⁻¹ =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹))
    (x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) (hx : x.g = g) :
    x * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k * x⁻¹ =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹) := by
  have hs' := (mul_inv_eq_iff_eq_mul).mp hs
  have he := congrArg KPLocalCover.CubicGL2Raw.epsilon hs'
  simp only [KPLocalCover.mul_epsilon, KPLocalCover.sectionMap_epsilon,
    KPLocalCover.sectionMap_g, one_mul] at he
  have hmul : x * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹) * x := by
    cases x with
    | mk xg xe =>
      dsimp at hx
      subst xg
      change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
      congr 1
      · simp [KPLocalCover.rawMul, mul_assoc]
      · simpa [KPLocalCover.rawMul, KPLocalCover.sectionMap, mul_comm] using
          congrArg (fun z => xe * z) he
  exact (mul_inv_eq_iff_eq_mul).mpr hmul

 def Good (g : KPLocalCube.LocalGL2 F v) : Prop :=
  ∀ᶠ k in 𝓝 (1 : KPLocalCube.LocalGL2 F v),
    ∀ x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v), x.g = g →
      x * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k * x⁻¹ =
        KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹)

private lemma symbol_cube_left (a b : (KPLocalCube.LocalField F v)ˣ)
    (ha : a ∈ KPLocalCube.cubes F v) : KPHilbert.B3 F ζ hζ (Sum.inr v) a b = 1 := by
  obtain ⟨t, rfl⟩ := ha
  exact (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.1 t b |>.1

private lemma symbol_cube_right (a b : (KPLocalCube.LocalField F v)ˣ)
    (hb : b ∈ KPLocalCube.cubes F v) : KPHilbert.B3 F ζ hζ (Sum.inr v) a b = 1 := by
  obtain ⟨t, rfl⟩ := hb
  exact (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.1 a t |>.2

private lemma Good_open (m : ℕ) (hm : 1 ≤ m)
    (hcharts : ∀ k ∈ KPLocalCube.Gamma F v m,
      (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
        ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
          KPLocalCube.LocalField F v) = k i i) ∧
      Matrix.GeneralLinearGroup.det k ∈ KPLocalCube.cubes F v)
    (g : KPLocalCube.LocalGL2 F v) (hg : g 1 0 ≠ 0) : Good F ζ hζ v g := by
  have hr : Filter.Tendsto (fun k : KPLocalCube.LocalGL2 F v =>
      KubotaRankTwo.X (KPLocalCube.LocalField F v) (g * k) /
        KubotaRankTwo.X (KPLocalCube.LocalField F v) g) (𝓝 1) (𝓝 1) := by
    have hx := (X_continuousAt_open F v g hg).tendsto
    have hmul : Filter.Tendsto (fun k : KPLocalCube.LocalGL2 F v => g * k)
        (𝓝 1) (𝓝 g) := by
      have hh : Continuous (fun k : KPLocalCube.LocalGL2 F v => g * k) := by fun_prop
      simpa using hh.tendsto 1
    simpa using (hx.comp hmul).div_const (KubotaRankTwo.X (KPLocalCube.LocalField F v) g)
  have hc := hr (cubes_nhds F v m hm hcharts)
  have htarget : ∀ᶠ k in 𝓝 (1 : KPLocalCube.LocalGL2 F v),
      g * k * g⁻¹ ∈ KPLocalCube.Gamma F v m := by
    have hconj : Continuous (fun k : KPLocalCube.LocalGL2 F v => g * k * g⁻¹) := by fun_prop
    exact hconj.continuousAt.preimage_mem_nhds (by
      simp only [mul_one, mul_inv_cancel]
      exact (KPLocalCube.Gamma_compact_open F v m hm).2.mem_nhds (Subgroup.one_mem _))
  have hsource : ∀ᶠ k in 𝓝 (1 : KPLocalCube.LocalGL2 F v), k ∈ KPLocalCube.Gamma F v m :=
    (KPLocalCube.Gamma_compact_open F v m hm).2.mem_nhds (Subgroup.one_mem _)
  filter_upwards [hc, htarget, hsource] with k hratio hq hk
  intro x hx
  apply lift_conjugation F ζ hζ v g k _ x hx
  apply (mul_inv_eq_iff_eq_mul).mpr
  have he : (g * k * g⁻¹) * g = g * k := by group
  have hs1 : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g k = 1 := by
    unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
    rw [symbol_cube_left F ζ hζ v _ _ hratio,
      symbol_cube_right F ζ hζ v _ _ (hcharts k hk).2]
    simp
  have hs2 : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (g * k * g⁻¹) g = 1 := by
    unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
    rw [he]
    have hb : KubotaRankTwo.X (KPLocalCube.LocalField F v) (g * k) /
        (KubotaRankTwo.X (KPLocalCube.LocalField F v) g *
          KubotaRankTwo.det (KPLocalCube.LocalField F v) (g * k * g⁻¹)) ∈
        KPLocalCube.cubes F v := by
      have heq : KubotaRankTwo.X (KPLocalCube.LocalField F v) (g * k) /
        (KubotaRankTwo.X (KPLocalCube.LocalField F v) g *
          KubotaRankTwo.det (KPLocalCube.LocalField F v) (g * k * g⁻¹)) =
        (KubotaRankTwo.X (KPLocalCube.LocalField F v) (g * k) /
          KubotaRankTwo.X (KPLocalCube.LocalField F v) g) /
            KubotaRankTwo.det (KPLocalCube.LocalField F v) (g * k * g⁻¹) := by
        exact div_mul_eq_div_div _ _ _
      rw [heq]
      exact (KPLocalCube.cubes F v).div_mem hratio (hcharts _ hq).2
    rw [symbol_cube_right F ζ hζ v _ _ hb,
      symbol_cube_left F ζ hζ v _ _ (hcharts _ hq).2]
    simp
  change (KPLocalCover.CubicGL2Raw.mk (g * k) (1 * 1 *
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g k) :
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) =
    KPLocalCover.CubicGL2Raw.mk ((g * k * g⁻¹) * g) (1 * 1 *
      KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (g * k * g⁻¹) g)
  rw [he, hs1, hs2]

private lemma Good_mul (g h : KPLocalCube.LocalGL2 F v)
    (hg : Good F ζ hζ v g) (hh : Good F ζ hζ v h) : Good F ζ hζ v (g * h) := by
  have hc : Filter.Tendsto (fun k : KPLocalCube.LocalGL2 F v => h * k * h⁻¹)
      (𝓝 1) (𝓝 1) := by
    have hh : Continuous (fun k : KPLocalCube.LocalGL2 F v => h * k * h⁻¹) := by fun_prop
    simpa using hh.tendsto 1
  have he := hc.eventually hg
  filter_upwards [he, hh] with k hk hk'
  intro x hx
  let y := (KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g)⁻¹ * x
  have hy : y.g = h := by simp [y, hx]
  have hx' : x = KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g * y := by simp [y]
  rw [hx']
  have hyk := hk' y hy
  have hgk := hk (KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g) rfl
  calc
    _ = KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g *
        (y * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k * y⁻¹) *
        (KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g)⁻¹ := by group
    _ = _ := by rw [hyk, hgk]; congr 1; group

private lemma Good_all (m : ℕ) (hm : 1 ≤ m)
    (hcharts : ∀ k ∈ KPLocalCube.Gamma F v m,
      (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
        ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
          KPLocalCube.LocalField F v) = k i i) ∧
      Matrix.GeneralLinearGroup.det k ∈ KPLocalCube.cubes F v)
    (g : KPLocalCube.LocalGL2 F v) : Good F ζ hζ v g := by
  by_cases hg : g 1 0 = 0
  · let w := KubotaRankTwo.w (KPLocalCube.LocalField F v)
    have hw : (g * w) 1 0 ≠ 0 := by
      simpa [w, KubotaRankTwo.coe_w, Matrix.mul_apply, Fin.sum_univ_two] using
        KubotaRankTwo.bottomRight_ne_zero (KPLocalCube.LocalField F v) g hg
    have hw' : w⁻¹ 1 0 ≠ 0 := by
      have hi : w⁻¹ = w * w * w := by
        apply inv_eq_of_mul_eq_one_right
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [w, KubotaRankTwo.coe_w, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hi]
      simp [w, KubotaRankTwo.coe_w, Matrix.mul_apply, Fin.sum_univ_two]
    have he := Good_mul F ζ hζ v (g * w) w⁻¹
      (Good_open F ζ hζ v m hm hcharts _ hw) (Good_open F ζ hζ v m hm hcharts _ hw')
    simpa using he
  · exact Good_open F ζ hζ v m hm hcharts g hg

theorem cover_eq (x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) :
    x = KPLocalCover.centralInjection F ζ hζ (Sum.inr v) x.epsilon *
        KPLocalCover.sectionMap F ζ hζ (Sum.inr v) x.g := by
  obtain ⟨g, ε⟩ := x
  change (⟨g, ε⟩ : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) =
    ⟨1 * g, ε * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) 1 g⟩
  simp

theorem central_comm (ε : rootsOfUnity 3 F)
    (y : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) :
    KPLocalCover.centralInjection F ζ hζ (Sum.inr v) ε * y =
      y * KPLocalCover.centralInjection F ζ hζ (Sum.inr v) ε := by
  obtain ⟨g, δ⟩ := y
  change (⟨1 * g, ε * δ * KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) 1 g⟩ :
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) =
    ⟨g * 1, δ * ε * KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) g 1⟩
  simp [mul_comm]

theorem conjugation_compatibility_near_identity (m : ℕ) (hm : 1 ≤ m)
    (hcharts : ∀ k ∈ KPLocalCube.Gamma F v m,
      (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
        ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
          KPLocalCube.LocalField F v) = k i i) ∧
      Matrix.GeneralLinearGroup.det k ∈ KPLocalCube.cubes F v)
    (g : KPLocalCube.LocalGL2 F v) :
    ∃ r : ℕ, m ≤ r ∧ ∀ k ∈ KPLocalCube.Gamma F v r,
      g * k * g⁻¹ ∈ KPLocalCube.Gamma F v m ∧
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g *
        KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k *
        (KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g)⁻¹ =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹) := by
  have he := Good_all F ζ hζ v m hm hcharts g
  have ht : ∀ᶠ k in 𝓝 (1 : KPLocalCube.LocalGL2 F v),
      g * k * g⁻¹ ∈ KPLocalCube.Gamma F v m := by
    have hc : Continuous (fun k : KPLocalCube.LocalGL2 F v => g * k * g⁻¹) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by
      simp only [mul_one, mul_inv_cancel]
      exact (KPLocalCube.Gamma_compact_open F v m hm).2.mem_nhds (Subgroup.one_mem _))
  have hboth : {k : KPLocalCube.LocalGL2 F v |
      g * k * g⁻¹ ∈ KPLocalCube.Gamma F v m ∧
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g *
        KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k *
        (KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g)⁻¹ =
          KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹)} ∈ 𝓝 1 := by
    filter_upwards [he, ht] with k hk hq
    exact ⟨hq, hk _ rfl⟩
  exact (KPLocalCube.Gamma_nhds_basis F v m hm).mem_iff.mp hboth

theorem raw_extension_conjugation_near_identity (m : ℕ) (hm : 1 ≤ m)
    (hcharts : ∀ k ∈ KPLocalCube.Gamma F v m,
      (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
        ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
          KPLocalCube.LocalField F v) = k i i) ∧
      Matrix.GeneralLinearGroup.det k ∈ KPLocalCube.cubes F v)
    (g : KPLocalCube.LocalGL2 F v) :
    ∃ r : ℕ, m ≤ r ∧ ∀ k ∈ KPLocalCube.Gamma F v r,
      g * k * g⁻¹ ∈ KPLocalCube.Gamma F v m ∧
      ∀ x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v), x.g = g →
        x * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k * x⁻¹ =
          KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹) := by
  obtain ⟨r, hr, h⟩ := conjugation_compatibility_near_identity F ζ hζ v m hm hcharts g
  refine ⟨r, hr, ?_⟩
  intro k hk
  obtain ⟨hq, hs⟩ := h k hk
  refine ⟨hq, ?_⟩
  intro x hx
  have hs' := (mul_inv_eq_iff_eq_mul).mp hs
  have he := congrArg KPLocalCover.CubicGL2Raw.epsilon hs'
  simp only [KPLocalCover.mul_epsilon, KPLocalCover.sectionMap_epsilon,
    KPLocalCover.sectionMap_g, one_mul] at he
  have hmul : x * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) (g * k * g⁻¹) * x := by
    cases x with
    | mk xg xe =>
      dsimp at hx
      subst xg
      change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
      congr 1
      · simp [KPLocalCover.rawMul, mul_assoc]
      · simpa [KPLocalCover.rawMul, KPLocalCover.sectionMap, mul_comm] using
          congrArg (fun z => xe * z) he
  exact (mul_inv_eq_iff_eq_mul).mpr hmul

end
end DedekindZetaZeroFree.KPDeepConjugationGerms

end
